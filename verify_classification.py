#!/usr/bin/env python3
"""Reproduce the small-order signed cubic classification in the paper.

Pure Python 3; no third-party packages.  The program enumerates all 2-connected
cubic graphs on 4, 6, 8 and 10 vertices by fixing a complementary 2-factor
and enumerating the disjoint perfect matchings.  For every graph it tests all
signatures in the unique normalization in which a fixed BFS spanning tree is
positive.  Two independent coloring tests are compared:
  (1) the parity criterion based on partitions into at most three classes;
  (2) direct backtracking over the six colors.

This is a reproducibility computation, not a proof-assistant verification.
"""
from __future__ import annotations
import argparse, itertools, json, os, gzip
from collections import deque, Counter
from pathlib import Path


def norm_edge(u, v):
    return (u, v) if u < v else (v, u)


def partitions_at_least_three(n, minimum=3):
    """Nondecreasing integer partitions of n with all parts >= 3."""
    if n == 0:
        yield ()
        return
    for k in range(minimum, n + 1):
        if k > n:
            break
        for tail in partitions_at_least_three(n-k, k):
            yield (k,) + tail


def cycle_factor(n, parts):
    edges, start = set(), 0
    for length in parts:
        vs = list(range(start, start + length))
        for i in range(length):
            edges.add(norm_edge(vs[i], vs[(i+1) % length]))
        start += length
    assert start == n
    return edges


def connected(n, edges, deleted=None):
    if n - (deleted is not None) <= 1:
        return True
    start = 0 if deleted != 0 else 1
    seen, stack = {start}, [start]
    adj = [[] for _ in range(n)]
    for u, v in edges:
        if u == deleted or v == deleted:
            continue
        adj[u].append(v); adj[v].append(u)
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v); stack.append(v)
    return len(seen) == n - (deleted is not None)


def is_2connected(n, edges):
    return connected(n, edges) and all(connected(n, edges, v) for v in range(n))


def matchings_disjoint(n, forbidden):
    """Generate every perfect matching avoiding forbidden edges exactly once."""
    adj = [set() for _ in range(n)]
    for u, v in forbidden:
        adj[u].add(v); adj[v].add(u)
    def rec(rem, chosen):
        if not rem:
            yield tuple(chosen); return
        u = min(rem)
        for v in sorted(rem - {u}):
            if v not in adj[u]:
                yield from rec(rem - {u, v}, chosen + [norm_edge(u, v)])
    yield from rec(set(range(n)), [])


def bfs_tree(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    parent, order = [-1]*n, [0]
    seen = {0}
    for u in order:
        for v in sorted(adj[u]):
            if v not in seen:
                seen.add(v); parent[v] = u; order.append(v)
    if len(order) != n:
        raise ValueError('graph is disconnected')
    tree = {norm_edge(v, parent[v]) for v in range(1, n)}
    non_tree = sorted(set(edges) - tree)
    return adj, parent, tree, non_tree


def criterion_masks(n, edges):
    """Return all colorable normalized signatures and one alpha witness each."""
    adj, parent, tree, non_tree = bfs_tree(n, edges)
    r = len(non_tree)
    # The jth fundamental cycle consists of non-tree edge j and its tree path.
    weights = {e: 0 for e in edges}
    for j, (a, b) in enumerate(non_tree):
        bit = 1 << j
        weights[(a, b)] |= bit
        x, y = a, b
        ancestors = set()
        while x != -1:
            ancestors.add(x); x = parent[x]
        while y not in ancestors:
            e = norm_edge(y, parent[y]); weights[e] |= bit; y = parent[y]
        lca = y
        x = a
        while x != lca:
            e = norm_edge(x, parent[x]); weights[e] |= bit; x = parent[x]
    edge_list = sorted(edges)
    by_vertex = [[] for _ in range(n)]
    for u, v in edge_list:
        by_vertex[v].append((u, weights[(u, v)]))
    witnesses = {}
    alpha = [0]*n
    def visit(i, maximum, mask):
        if i == n:
            witnesses.setdefault(mask, tuple(alpha))
            return len(witnesses) == (1 << r)
        for a in range(min(2, maximum+1)+1):
            new = mask
            for u, w in by_vertex[i]:
                if alpha[u] == a:
                    new ^= w
            alpha[i] = a
            if visit(i+1, max(maximum, a), new):
                return True
        return False
    visit(1, 0, 0)
    return witnesses, non_tree, tree


def colorable_backtracking(n, edges, neg_mask, non_tree):
    """Direct six-color search; tree edges are positive, bits mark negative chords."""
    adj = [[] for _ in range(n)]
    neg = set()
    for j, e in enumerate(non_tree):
        if (neg_mask >> j) & 1:
            neg.add(e)
    for u, v in edges:
        adj[u].append((v, (u, v) in neg))
        adj[v].append((u, (u, v) in neg))
    colors = [-1]*n
    colors[0] = 0
    def compatible(c, d, isneg):
        dist = min((c-d) % 6, (d-c) % 6)
        return dist <= 1 if isneg else dist >= 2
    def rec(done):
        if done == n:
            return True
        # Choose the uncolored vertex with the most already-colored neighbors.
        best, best_count = None, -1
        for v in range(n):
            if colors[v] < 0:
                count = sum(colors[u] >= 0 for u, _ in adj[v])
                if count > best_count:
                    best, best_count = v, count
        for c in range(6):
            if all(colors[u] < 0 or compatible(c, colors[u], s) for u, s in adj[best]):
                colors[best] = c
                if rec(done+1):
                    return True
                colors[best] = -1
        return False
    return rec(1)


def graph_representatives():
    reps = {}
    # K4+
    reps['K4+'] = (4, {norm_edge(i,j) for i in range(4) for j in range(i+1,4)}, set())
    # Prism: two triangles, matching; Aa and bc negative.
    edges = {norm_edge(*e) for e in [('A','B'),('B','C'),('C','A'),('a','b'),('a','c'),('b','c'),('A','a'),('B','b'),('C','c')]}
    order = ['A','B','C','a','b','c']; idx={x:i for i,x in enumerate(order)}
    reps['Prism'] = (6, {(idx[u],idx[v]) for u,v in edges}, {norm_edge(idx[u],idx[v]) for u,v in [('b','c'),('A','a')]})
    # G2
    order=['T1','L1','R1','B1','T2','L2','R2','B2']; idx={x:i for i,x in enumerate(order)}
    ee=[]
    for i in (1,2):
        ee += [(f'T{i}',f'L{i}'),(f'T{i}',f'R{i}'),(f'L{i}',f'R{i}'),(f'L{i}',f'B{i}'),(f'R{i}',f'B{i}')]
    ee += [('T1','T2'),('B1','B2')]
    reps['G2']=(8,{norm_edge(idx[u],idx[v]) for u,v in ee},{norm_edge(idx['T1'],idx['T2'])})
    # G3: cycle c1,c8,c7,c6,c5,c4,c3,c2,c1; chords c1c3,c2c6,c5c7,c8c4 (last negative)
    order=[f'c{i}' for i in range(1,9)]; idx={x:i for i,x in enumerate(order)}
    cyc=['c1','c8','c7','c6','c5','c4','c3','c2']
    ee=[(cyc[i],cyc[(i+1)%8]) for i in range(8)]+[('c1','c3'),('c2','c6'),('c5','c7'),('c8','c4')]
    reps['G3']=(8,{norm_edge(idx[u],idx[v]) for u,v in ee},{norm_edge(idx['c8'],idx['c4'])})
    # Cube: ABCDA, abcda, rungs; Aa, CD, bc negative.
    order=list('ABCDabcd'); idx={x:i for i,x in enumerate(order)}
    ee=[('A','B'),('B','C'),('C','D'),('D','A'),('a','b'),('b','c'),('c','d'),('d','a'),('A','a'),('B','b'),('C','c'),('D','d')]
    reps['Cube']=(8,{norm_edge(idx[u],idx[v]) for u,v in ee},{norm_edge(idx[u],idx[v]) for u,v in [('A','a'),('C','D'),('b','c')]})
    # Petersen: outer A-B-D-E-C-A, inner a-d-c-b-e-a, spokes Aa,Bb,Cc,Dd,Ee; inner cycle negative.
    order=list('ABCDEabcde'); idx={x:i for i,x in enumerate(order)}
    outer=['A','B','D','E','C']; inner=['a','d','c','b','e']
    ee=[(outer[i],outer[(i+1)%5]) for i in range(5)]+[(inner[i],inner[(i+1)%5]) for i in range(5)]+[(x,x.lower()) for x in 'ABCDE']
    reps['Petersen']=(10,{norm_edge(idx[u],idx[v]) for u,v in ee},{norm_edge(idx[u],idx[v]) for u,v in [(inner[i],inner[(i+1)%5]) for i in range(5)]})
    return reps


def signature_vector(n, edges, negative):
    _, _, tree, chords = bfs_tree(n, edges)
    mask=0
    for j,e in enumerate(chords):
        if e in negative: mask |= 1<<j
    # normalize by switching along BFS tree: sign on chord toggles iff cut parity along path
    # Given arbitrary signature, compute switching labels making tree edges positive.
    adj=[[] for _ in range(n)]
    for u,v in edges: adj[u].append(v); adj[v].append(u)
    h=[None]*n; h[0]=0; q=[0]
    for u in q:
        for v in adj[u]:
            if h[v] is None:
                h[v]=h[u] ^ int(norm_edge(u,v) in negative); q.append(v)
    normalized=set()
    for e in edges:
        u,v=e
        if (int(e in negative)^h[u]^h[v]): normalized.add(e)
    assert not (normalized & tree)
    mask=0
    for j,e in enumerate(chords):
        if e in normalized: mask|=1<<j
    return mask


def switching_isomorphism_certificate(n, edges1, neg1, edges2, neg2):
    """Test signed isomorphism up to switching by constrained backtracking."""
    if len(edges1)!=len(edges2): return None
    adj1=[set() for _ in range(n)]; adj2=[set() for _ in range(n)]
    for u,v in edges1: adj1[u].add(v); adj1[v].add(u)
    for u,v in edges2: adj2[u].add(v); adj2[v].add(u)
    if sorted(map(len,adj1)) != sorted(map(len,adj2)): return None
    order=sorted(range(n),key=lambda v:(-len(adj1[v]), -sum(len(adj1[u]) for u in adj1[v])))
    mapping=[-1]*n; used=set()
    # Partial adjacency consistency and signature cut equations are checked incrementally.
    def rec(k):
        if k==n:
            diff={norm_edge(mapping[u],mapping[v]): (int(norm_edge(u,v) in neg1)^int(norm_edge(mapping[u],mapping[v]) in neg2)) for u,v in edges1}
            h=[None]*n
            for root in range(n):
                if h[root] is not None: continue
                h[root]=0; stack=[root]
                while stack:
                    x=stack.pop()
                    for y in adj1[x]:
                        e=norm_edge(x,y); z=diff[norm_edge(mapping[x],mapping[y])]
                        val=h[x]^z
                        if h[y] is None: h[y]=val; stack.append(y)
                        elif h[y]!=val: return None
            return (tuple(mapping), tuple(h))
        v=order[k]
        candidates=[w for w in range(n) if w not in used and len(adj1[v])==len(adj2[w])]
        for w in candidates:
            ok=True
            for u in order[:k]:
                mu=mapping[u]
                if ((u in adj1[v]) != (mu in adj2[w])):
                    ok=False; break
            if not ok: continue
            mapping[v]=w; used.add(w)
            result=rec(k+1)
            if result is not None: return result
            used.remove(w); mapping[v]=-1
        return None
    return rec(0)


def six_color_witness(n, edges, neg_mask, chords):
    neg={e for j,e in enumerate(chords) if (neg_mask>>j)&1}
    adj=[[] for _ in range(n)]
    for u,v in edges:
        s=norm_edge(u,v) in neg
        adj[u].append((v,s)); adj[v].append((u,s))
    colors=[-1]*n; colors[0]=0
    def ok(a,b,s):
        d=min((a-b)%6,(b-a)%6)
        return d<=1 if s else d>=2
    def rec(done):
        if done==n:return tuple(colors)
        v=max((x for x in range(n) if colors[x]<0),key=lambda x:sum(colors[y]>=0 for y,_ in adj[x]))
        for c in range(6):
            if all(colors[y]<0 or ok(c,colors[y],s) for y,s in adj[v]):
                colors[v]=c; ans=rec(done+1)
                if ans is not None:return ans
                colors[v]=-1
        return None
    return rec(1)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--output',default='checked')
    args=ap.parse_args(); out=Path(args.output); out.mkdir(parents=True,exist_ok=True)
    reps=graph_representatives()
    rep_by_n={n:[] for n in (4,6,8,10)}
    for name,(n,e,s) in reps.items(): rep_by_n[n].append((name,e,s))
    report={'python':'3.x','method':'standard-library exhaustive enumeration','rows':[],'instances':0,'colorable':0,'noncolorable':0,'representative_hits':Counter()}
    cert_path=out/'classification_certificates.jsonl.gz'
    with gzip.open(cert_path,'wt',encoding='utf8') as cert:
      for n in (4,6,8,10):
        for parts in partitions_at_least_three(n):
          B=cycle_factor(n,parts); m_count=b_count=s_count=u_count=0
          type_hits=Counter()
          for M in matchings_disjoint(n,B):
            m_count+=1; E=B|set(M)
            if not is_2connected(n,E): continue
            b_count+=1
            witnesses,chords,tree=criterion_masks(n,E)
            _, parent, _, _ = bfs_tree(n,E)
            r=len(chords); s_count += 1<<r
            # independent check for every signature vector
            for mask in range(1<<r):
                report['instances']+=1
                c1=mask in witnesses
                c2=colorable_backtracking(n,E,mask,chords)
                if c1!=c2:
                    raise RuntimeError(f'coloring tests disagree: n={n}, parts={parts}, mask={mask}')
                if c1:
                    report['colorable']+=1
                    alpha=witnesses[mask]
                    # Recover epsilon on the tree and verify the resulting Z6 coloring.
                    neg={chords[j] for j in range(r) if (mask>>j)&1}
                    eps=[0]*n
                    bfs_order=[0]
                    for v in bfs_order:
                        for z in range(n):
                            if parent[z] == v:
                                eps[z]=eps[v] ^ int(alpha[z]==alpha[v])
                                bfs_order.append(z)
                    col=tuple((2*alpha[v]+3*eps[v])%6 for v in range(n))
                    for u,v in E:
                        d=min((col[u]-col[v])%6,(col[v]-col[u])%6)
                        if (norm_edge(u,v) in neg and d>1) or (norm_edge(u,v) not in neg and d<2):
                            raise RuntimeError('constructed coloring fails an edge')
                    cert.write(json.dumps({'kind':'coloring','n':n,'cycles':parts,'edges':sorted(E),'signature':mask,'colors':col})+'\n')
                else:
                    report['noncolorable']+=1; u_count+=1
                    hits=[]
                    for name,Er,Sr in rep_by_n[n]:
                        iso=switching_isomorphism_certificate(n,E,{chords[j] for j in range(r) if (mask>>j)&1},Er,Sr)
                        if iso is not None: hits.append((name,iso))
                    if len(hits)!=1:
                        raise RuntimeError(f'noncolorable instance has {len(hits)} representative matches: {n},{parts},{mask},{hits}')
                    rep_name,(mapping,h)=hits[0]
                    type_hits[rep_name]+=1; report['representative_hits'][rep_name]+=1
                    cert.write(json.dumps({'kind':'switching-isomorphism','n':n,'cycles':parts,'edges':sorted(E),'signature':mask,'representative':rep_name,'mapping':mapping,'switching':h})+'\n')
          report['rows'].append({'n':n,'cycle_lengths':parts,'matchings':m_count,'two_connected':b_count,'signatures':s_count,'noncolorable':u_count,'types':dict(type_hits)})
    report['representative_hits']=dict(report['representative_hits'])
    with gzip.open(cert_path,'rt',encoding='utf8') as cf: report['certificates']=sum(1 for _ in cf)
    (out/'classification_report.json').write_text(json.dumps(report,indent=2),encoding='utf8')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
