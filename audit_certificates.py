#!/usr/bin/env python3
"""Independent audit of classification_certificates.jsonl.gz.

This file deliberately does not import verify_classification.py.  It rebuilds
all 2-connected cubic instances using a separate bit-mask matching generator,
checks that the certificate file contains every normalized signature exactly
once, checks every displayed Z6-coloring edge by edge, and checks every signed
isomorphism/switching witness by direct substitution.
"""
from __future__ import annotations
import argparse, gzip, itertools, json
from pathlib import Path


def edge(a,b): return (a,b) if a<b else (b,a)


def integer_partitions(total, least=3):
    if total == 0:
        yield ()
    else:
        for x in range(least,total+1):
            for tail in integer_partitions(total-x,x):
                yield (x,)+tail


def base_factor(n, parts):
    E=set(); offset=0
    for k in parts:
        for j in range(k): E.add(edge(offset+j,offset+(j+1)%k))
        offset += k
    return E


def matching_masks(n, forbidden):
    forbidden_mask=[0]*n
    for a,b in forbidden:
        forbidden_mask[a] |= 1<<b; forbidden_mask[b] |= 1<<a
    full=(1<<n)-1
    def extend(remaining, selected):
        if remaining == 0:
            yield tuple(selected); return
        low=remaining & -remaining
        a=low.bit_length()-1
        choices=remaining & ~(1<<a) & ~forbidden_mask[a]
        while choices:
            bit=choices & -choices; choices ^= bit
            b=bit.bit_length()-1
            yield from extend(remaining ^ (1<<a) ^ bit, selected+[edge(a,b)])
    yield from extend(full,[])


def is_connected_vertices(vertices, E):
    if not vertices: return True
    start=next(iter(vertices)); seen={start}; todo=[start]
    incident={v:[] for v in vertices}
    for a,b in E:
        if a in vertices and b in vertices:
            incident[a].append(b); incident[b].append(a)
    while todo:
        a=todo.pop()
        for b in incident[a]:
            if b not in seen: seen.add(b); todo.append(b)
    return seen==set(vertices)


def two_vertex_connected(n,E):
    V=set(range(n))
    return is_connected_vertices(V,E) and all(is_connected_vertices(V-{v},E) for v in V)


def normalized_chords(n,E):
    # Independently build a BFS tree, using a queue and sorted adjacency.
    A=[set() for _ in range(n)]
    for a,b in E: A[a].add(b); A[b].add(a)
    parent=[None]*n; parent[0]=-1; queue=[0]
    for a in queue:
        for b in sorted(A[a]):
            if parent[b] is None: parent[b]=a; queue.append(b)
    tree={edge(v,parent[v]) for v in range(1,n)}
    return sorted(E-tree)


def representatives():
    R={}
    R['K4+']=(4,{edge(i,j) for i in range(4) for j in range(i+1,4)},set())
    names=['A','B','C','a','b','c']; ix={x:i for i,x in enumerate(names)}
    es=[('A','B'),('B','C'),('C','A'),('a','b'),('b','c'),('c','a'),('A','a'),('B','b'),('C','c')]
    R['Prism']=(6,{edge(ix[a],ix[b]) for a,b in es},{edge(ix[a],ix[b]) for a,b in [('b','c'),('A','a')]})
    names=['T1','L1','R1','B1','T2','L2','R2','B2']; ix={x:i for i,x in enumerate(names)}
    es=[]
    for i in (1,2): es.extend([(f'T{i}',f'L{i}'),(f'T{i}',f'R{i}'),(f'L{i}',f'R{i}'),(f'L{i}',f'B{i}'),(f'R{i}',f'B{i}')])
    es.extend([('T1','T2'),('B1','B2')])
    R['G2']=(8,{edge(ix[a],ix[b]) for a,b in es},{edge(ix['T1'],ix['T2'])})
    names=[f'c{i}' for i in range(1,9)]; ix={x:i for i,x in enumerate(names)}
    cyc=['c1','c8','c7','c6','c5','c4','c3','c2']
    es=[(cyc[i],cyc[(i+1)%8]) for i in range(8)]+[('c1','c3'),('c2','c6'),('c5','c7'),('c8','c4')]
    R['G3']=(8,{edge(ix[a],ix[b]) for a,b in es},{edge(ix['c8'],ix['c4'])})
    names=list('ABCDabcd'); ix={x:i for i,x in enumerate(names)}
    es=[('A','B'),('B','C'),('C','D'),('D','A'),('a','b'),('b','c'),('c','d'),('d','a'),('A','a'),('B','b'),('C','c'),('D','d')]
    R['Cube']=(8,{edge(ix[a],ix[b]) for a,b in es},{edge(ix[a],ix[b]) for a,b in [('A','a'),('C','D'),('b','c')]})
    names=list('ABCDEabcde'); ix={x:i for i,x in enumerate(names)}
    o=['A','B','D','E','C']; inn=['a','d','c','b','e']
    es=[(o[i],o[(i+1)%5]) for i in range(5)]+[(inn[i],inn[(i+1)%5]) for i in range(5)]+[(x,x.lower()) for x in 'ABCDE']
    R['Petersen']=(10,{edge(ix[a],ix[b]) for a,b in es},{edge(ix[inn[i]],ix[inn[(i+1)%5]]) for i in range(5)})
    return R


def check_coloring(n,E,neg,colors):
    if len(colors)!=n or colors[0]!=0: return False
    for a,b in E:
        d=min((colors[a]-colors[b])%6,(colors[b]-colors[a])%6)
        if (edge(a,b) in neg and d>1) or (edge(a,b) not in neg and d<2): return False
    return True


def check_switch_witness(record, reps):
    n=record['n']; E={tuple(x) for x in record['edges']}; neg=set()
    chords=normalized_chords(n,E); mask=record['signature']
    neg={chords[j] for j in range(len(chords)) if (mask>>j)&1}
    name=record['representative']; rn, RE, Rneg=reps[name]
    p=record['mapping']; h=record['switching']
    if rn!=n or len(p)!=n or sorted(p)!=list(range(n)) or len(h)!=n: return False
    mapped={edge(p[a],p[b]) for a,b in E}
    if mapped!=RE: return False
    for a,b in E:
        left=int(edge(a,b) in neg) ^ int(edge(p[a],p[b]) in Rneg)
        if left != (h[a]^h[b]): return False
    return True


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('certificates'); ap.add_argument('--report',default='audit_report.json'); args=ap.parse_args()
    reps=representatives(); certs={}; counts={'coloring':0,'switching-isomorphism':0}
    with gzip.open(args.certificates,'rt',encoding='utf8') as f:
        for line in f:
            x=json.loads(line); key=(x['n'],tuple(x['cycles']),tuple(tuple(e) for e in x['edges']),x['signature'])
            if key in certs: raise SystemExit('duplicate certificate key')
            certs[key]=x; counts[x['kind']]+=1
    expected=set(); graph_count=0; matching_count=0; sig_count=0
    for n in (4,6,8,10):
        for parts in integer_partitions(n):
            B=base_factor(n,parts)
            for M in matching_masks(n,B):
                matching_count+=1; E=B|set(M)
                if not two_vertex_connected(n,E): continue
                graph_count+=1; chords=normalized_chords(n,E)
                for mask in range(1<<len(chords)):
                    key=(n,parts,tuple(sorted(E)),mask); expected.add(key); sig_count+=1
    missing=expected-set(certs); extra=set(certs)-expected
    if missing or extra:
        raise SystemExit(f'domain mismatch: {len(missing)} missing, {len(extra)} extra')
    for i,(key,x) in enumerate(certs.items(),1):
        n,parts,edge_tuple,mask=key; E=set(edge_tuple)
        chords=normalized_chords(n,E); neg={chords[j] for j in range(len(chords)) if (mask>>j)&1}
        if x['kind']=='coloring':
            if not check_coloring(n,E,neg,x['colors']): raise SystemExit(f'invalid coloring certificate #{i}')
        elif not check_switch_witness(x,reps):
            raise SystemExit(f'invalid switching-isomorphism certificate #{i}')
    result={'status':'PASS','independently_generated_graphs':graph_count,'perfect_matchings_considered':matching_count,'signature_instances':sig_count,'certificates':len(certs),'coloring_certificates':counts['coloring'],'switching_isomorphism_certificates':counts['switching-isomorphism'],'checks':['complete domain equality','all Z6 colorings checked edge by edge','all switching-isomorphism maps and cut labels checked']}
    Path(args.report).write_text(json.dumps(result,indent=2),encoding='utf8')
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
