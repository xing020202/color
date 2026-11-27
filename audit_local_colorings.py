#!/usr/bin/env python3
"""Independent edge-by-edge audit of the local coloring certificates."""
import argparse,gzip,json
from pathlib import Path

def E(a,b): return tuple(sorted((a,b)))
def d(a,b): return min((a-b)%6,(b-a)%6)

def data():
    D={}
    v=list('ABCD'); D['K4+']=(v,{E(a,b) for i,a in enumerate(v) for b in v[i+1:]},set())
    v=['A','B','C','D','s']; D['K4*']=(v,{E(*x) for x in [('A','B'),('A','C'),('B','C'),('A','D'),('B','D'),('C','s'),('D','s')]},{E('D','s')})
    v=['T1','L1','R1','B1','T2','L2','R2','B2']; z=[]
    for i in (1,2): z.extend([(f'T{i}',f'L{i}'),(f'T{i}',f'R{i}'),(f'L{i}',f'R{i}'),(f'L{i}',f'B{i}'),(f'R{i}',f'B{i}')])
    z.extend([('T1','T2'),('B1','B2')]); D['G2']=(v,{E(*x) for x in z},{E('T1','T2')})
    v=[f'c{i}' for i in range(1,9)]; q=['c1','c8','c7','c6','c5','c4','c3','c2']; z=[(q[i],q[(i+1)%8]) for i in range(8)]+[('c1','c3'),('c2','c6'),('c5','c7'),('c8','c4')]; D['G3']=(v,{E(*x) for x in z},{E('c8','c4')})
    v=['A','B','C','a','b','c']; z=[('A','B'),('B','C'),('C','A'),('a','b'),('a','c'),('b','c'),('A','a'),('B','b'),('C','c')]; D['Prism']=(v,{E(*x) for x in z},{E('b','c'),E('A','a')})
    v=list('ABCDabcd'); z=[('A','B'),('B','C'),('C','D'),('D','A'),('a','b'),('b','c'),('c','d'),('d','a'),('A','a'),('B','b'),('C','c'),('D','d')]; D['Cube']=(v,{E(*x) for x in z},{E('A','a'),E('C','D'),E('b','c')})
    v=list('ABCDEabcde'); o=['A','B','D','E','C']; q=['a','d','c','b','e']; z=[(o[i],o[(i+1)%5]) for i in range(5)]+[(q[i],q[(i+1)%5]) for i in range(5)]+[(x,x.lower()) for x in 'ABCDE']; D['Petersen']=(v,{E(*x) for x in z},{E(q[i],q[(i+1)%5]) for i in range(5)})
    return D

def main():
    p=argparse.ArgumentParser();p.add_argument('certificates');p.add_argument('--report',default='local_audit_report.json');a=p.parse_args()
    D=data(); records={}
    with gzip.open(a.certificates,'rt',encoding='utf8') as f:
        for line in f:
            x=json.loads(line); key=(x['kind'],x['graph'],tuple(x['deleted']),tuple(x.get('strong',())))
            if key in records: raise SystemExit('duplicate local certificate')
            records[key]=x
    expected=set()
    for name,(V,Es,N) in D.items():
        if name!='K4+':
            for e in Es: expected.add(('one-edge',name,e,()))
        if name in ('Cube','Petersen'):
            for e in Es:
                for f in Es:
                    if e==f: continue
                    if name=='Cube' and not(set(e)&set(f)): continue
                    expected.add(('pair',name,e,f))
    if set(records)!=expected: raise SystemExit(f'certificate domain mismatch: missing={len(expected-set(records))}, extra={len(set(records)-expected)}')
    for key,x in records.items():
        _,name,deleted,strong=key; V,Es,N=D[name]; col=dict(zip(V,x['colors']))
        if len(x['colors'])!=len(V) or col[V[0]]!=0: raise SystemExit('bad color vector length or normalization')
        for e in Es:
            if e==deleted: continue
            z=d(col[e[0]],col[e[1]]); neg=e in N
            if (z<=1 if neg else z>=2) is False: raise SystemExit(f'edge condition fails: {key} at {e}')
        z=d(col[deleted[0]],col[deleted[1]]); neg=deleted in N
        if z!=(2 if neg else 1): raise SystemExit(f'deleted edge is not weakly violated: {key}')
        if strong:
            z=d(col[strong[0]],col[strong[1]]); neg=strong in N
            if z!=(0 if neg else 3): raise SystemExit(f'strong edge condition fails: {key}')
    result={'status':'PASS','one_edge_certificates':sum(k[0]=='one-edge' for k in records),'pair_certificates':sum(k[0]=='pair' for k in records),'total':len(records),'checks':['all requested edge cases present exactly once','all retained edges satisfy their signed constraint','deleted edge weakly violated','distinguished edge strongly satisfied']}
    Path(a.report).write_text(json.dumps(result,indent=2),encoding='utf8'); print(json.dumps(result,indent=2))
if __name__=='__main__':main()
