#!/usr/bin/env python3
"""Check the 67 one-edge and 258 prescribed-pair coloring claims.

Pure Python 3.  The search is independent of the cubic graph enumeration.
For each requested deleted edge (and, where applicable, distinguished edge),
backtracking finds a six-color assignment and then verifies every edge directly.
"""
from __future__ import annotations
import argparse, gzip, json
from pathlib import Path


def E(a,b): return tuple(sorted((a,b)))


def graphs():
    G={}
    v=['A','B','C','D']; e=[(a,b) for i,a in enumerate(v) for b in v[i+1:]]
    G['K4+']=(v,{E(*x) for x in e},set())
    # K4* (A,B,C,D,s), with Ds negative.
    v=['A','B','C','D','s']; e=[('A','B'),('A','C'),('B','C'),('A','D'),('B','D'),('C','s'),('D','s')]
    G['K4*']=(v,{E(*x) for x in e},{E('D','s')})
    # G2
    v=['T1','L1','R1','B1','T2','L2','R2','B2']; e=[]
    for i in (1,2): e += [(f'T{i}',f'L{i}'),(f'T{i}',f'R{i}'),(f'L{i}',f'R{i}'),(f'L{i}',f'B{i}'),(f'R{i}',f'B{i}')]
    e += [('T1','T2'),('B1','B2')]
    G['G2']=(v,{E(*x) for x in e},{E('T1','T2')})
    # G3
    v=[f'c{i}' for i in range(1,9)]; c=['c1','c8','c7','c6','c5','c4','c3','c2']
    e=[(c[i],c[(i+1)%8]) for i in range(8)]+[('c1','c3'),('c2','c6'),('c5','c7'),('c8','c4')]
    G['G3']=(v,{E(*x) for x in e},{E('c8','c4')})
    # Prism
    v=['A','B','C','a','b','c']; e=[('A','B'),('B','C'),('C','A'),('a','b'),('a','c'),('b','c'),('A','a'),('B','b'),('C','c')]
    G['Prism']=(v,{E(*x) for x in e},{E('b','c'),E('A','a')})
    # Cube
    v=list('ABCDabcd'); e=[('A','B'),('B','C'),('C','D'),('D','A'),('a','b'),('b','c'),('c','d'),('d','a'),('A','a'),('B','b'),('C','c'),('D','d')]
    G['Cube']=(v,{E(*x) for x in e},{E('A','a'),E('C','D'),E('b','c')})
    # Petersen
    v=list('ABCDEabcde'); o=['A','B','D','E','C']; q=['a','d','c','b','e']
    e=[(o[i],o[(i+1)%5]) for i in range(5)]+[(q[i],q[(i+1)%5]) for i in range(5)]+[(x,x.lower()) for x in 'ABCDE']
    G['Petersen']=(v,{E(*x) for x in e},{E(q[i],q[(i+1)%5]) for i in range(5)})
    return G


def distance(a,b): return min((a-b)%6,(b-a)%6)


def find_coloring(vertices, edges, negative, deleted, strong=None):
    order={v:i for i,v in enumerate(vertices)}; n=len(vertices)
    adj={v:[] for v in vertices}
    for a,b in edges:
        if E(a,b)==deleted: continue
        neg=E(a,b) in negative
        adj[a].append((b,neg)); adj[b].append((a,neg))
    colors={vertices[0]:0}
    def edge_ok(a,b,neg):
        d=distance(a,b); return d<=1 if neg else d>=2
    def rec():
        if len(colors)==n:
            a,b=deleted; d=distance(colors[a],colors[b]); isneg=deleted in negative
            weak=(d==2 if isneg else d==1)
            if not weak: return None
            if strong is not None:
                x,y=strong; ds=distance(colors[x],colors[y]); sn=E(x,y) in negative
                if ds != (0 if sn else 3): return None
            return tuple(colors[v] for v in vertices)
        # Most constrained uncolored vertex first; stable tie-break by input order.
        cand=[v for v in vertices if v not in colors]
        v=max(cand,key=lambda z:(sum(w in colors for w,_ in adj[z]),len(adj[z]),-order[z]))
        for c in range(6):
            if all(w not in colors or edge_ok(c,colors[w],neg) for w,neg in adj[v]):
                colors[v]=c; ans=rec()
                if ans is not None:return ans
                del colors[v]
        return None
    return rec()


def is_colorable(vertices, edges, negative):
    adj={v:[] for v in vertices}
    for a,b in edges:
        neg=E(a,b) in negative
        adj[a].append((b,neg)); adj[b].append((a,neg))
    colors={vertices[0]:0}
    def allowed(a,b,neg):
        d=distance(a,b); return d<=1 if neg else d>=2
    def rec():
        if len(colors)==len(vertices): return True
        uncolored=[v for v in vertices if v not in colors]
        v=max(uncolored,key=lambda z:(sum(w in colors for w,_ in adj[z]),len(adj[z])))
        for c in range(6):
            if all(w not in colors or allowed(c,colors[w],neg) for w,neg in adj[v]):
                colors[v]=c
                if rec(): return True
                del colors[v]
        return False
    return rec()

def verify_vector(vertices, edges, negative, deleted, strong, vector):
    col=dict(zip(vertices,vector))
    for a,b in edges:
        if E(a,b)==deleted: continue
        d=distance(col[a],col[b]); neg=E(a,b) in negative
        if (d<=1 if neg else d>=2) is False:return False
    a,b=deleted; d=distance(col[a],col[b]); neg=deleted in negative
    if d != (2 if neg else 1): return False
    if strong:
        a,b=strong; d=distance(col[a],col[b]); neg=E(a,b) in negative
        if d != (0 if neg else 3):return False
    return True


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--output',default='local_colorings.jsonl.gz'); args=ap.parse_args()
    gs=graphs(); one=0; pairs=0
    noncolorable=[]
    for name,(V,Es,N) in gs.items():
        if is_colorable(V,Es,N): raise SystemExit(f'forbidden graph unexpectedly colorable: {name}')
        noncolorable.append(name)
    with gzip.open(args.output,'wt',encoding='utf8') as out:
        for name,(V,Es,N) in gs.items():
            if name=='K4+': continue
            for e in sorted(Es):
                col=find_coloring(V,Es,N,e)
                if col is None or not verify_vector(V,Es,N,e,None,col): raise SystemExit(f'no valid one-edge coloring: {name} {e}')
                out.write(json.dumps({'kind':'one-edge','graph':name,'deleted':e,'colors':col})+'\n'); one+=1
        for name in ('Cube','Petersen'):
            V,Es,N=gs[name]
            for e in sorted(Es):
                for f in sorted(Es):
                    if e==f: continue
                    if name=='Cube' and not set(e)&set(f): continue
                    col=find_coloring(V,Es,N,e,f)
                    if col is None or not verify_vector(V,Es,N,e,f,col): raise SystemExit(f'no valid pair coloring: {name} {e} {f}')
                    out.write(json.dumps({'kind':'pair','graph':name,'deleted':e,'strong':f,'colors':col})+'\n'); pairs+=1
    print(json.dumps({'status':'PASS','one_edge_colorings':one,'prescribed_pair_colorings':pairs,'noncolorability_checks':len(noncolorable),'checked_graphs':noncolorable,'total':one+pairs,'file':args.output},indent=2))

if __name__=='__main__': main()
