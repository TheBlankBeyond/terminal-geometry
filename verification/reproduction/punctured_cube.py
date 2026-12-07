"""Exact realification of Gaussian-rational histories. Python 3.13, python-flint 0.9.0."""
from math import prod,comb
from flint import fmpq_mat as M,fmpq

def cols(vs):return M([list(t) for t in zip(*(v.entries() for v in vs))])
def fixture(name,ys,zero_product=False,operators_only=False):
    # The input sink vectors are tuples of (integer real, imaginary) components.
    m=len(ys);r=len(ys[0]);N=2**m;F=[i for i,y in enumerate(ys) if any(a or b for a,b in y)]
    Y=[x for x in range(N) if any(x>>j & 1 for j in F)];n=len(Y);d=n+r
    sign=lambda x,j:1-2*((x>>j)&1)
    diag=lambda x,j:sign(x,j)+int(zero_product)
    def embed(core,sink=None):
        v=M(2*d,1)
        for j,t in enumerate(core):v[j,0]=t
        for j,(a,b) in enumerate(sink or []):v[n+j,0]=a;v[d+n+j,0]=b
        return v
    def times_i(v):return M([[-v[d+i,0]] for i in range(d)]+[[v[i,0]] for i in range(d)])
    ops=[]
    metric=M(2*d,2*d)
    for j in range(2*d):metric[j,j]=fmpq(1,n) if j%d<n else 1
    for i in range(m):
        P=M(d,d);Q=M(d,d)
        for k,x in enumerate(Y):
            P[k,k]=diag(x,i)
            if i not in F or sign(x,i)!=-1:continue
            l=fmpq(prod(sign(x,j) for j in range(m) if j!=i),2**(m-1))
            for j,(a,b) in enumerate(ys[i]):
                P[n+j,k]=a*l;P[k,n+j]=n*a*l
                Q[n+j,k]=b*l;Q[k,n+j]=-n*b*l
        mat=M([x+y for x,y in zip(P.tolist(),(-Q).tolist())]+[x+y for x,y in zip(Q.tolist(),P.tolist())])
        assert mat.transpose()*metric==metric*mat
        ops.append(mat)
    if operators_only:return ops,metric,n,d
    def classical(s):return [prod(diag(x,j) for j in range(m) if s>>j&1) for x in Y]
    v={0:embed([1]*n)};actions=0
    for s in sorted(range(1,N-1),key=int.bit_count):
        j=(s&-s).bit_length()-1;v[s]=ops[j]*v[s^(1<<j)]
        assert v[s]==embed(classical(s))
    for s in range(N-1):
        for j in range(m):
            if s|(1<<j)==N-1:continue
            assert ops[j]*v[s]==embed([a*diag(x,j) for a,x in zip(classical(s),Y)]);actions+=1
    t=[ops[j]*v[(N-1)^(1<<j)] for j in range(m)]
    assert all(ti==embed(classical(N-1),yi) for ti,yi in zip(t,ys))
    def rank(vecs):return cols(vecs+[times_i(a) for a in vecs]).rank()//2
    rankE=rank([x-t[0] for x in t]); assert rankE==r
    profile=[rank([v[s] for s in v if s.bit_count()<=k]) for k in range(m)]
    profile.append(rank(list(v.values())+t));assert profile[-1]==d
    def choose(a,b):return comb(a,b) if 0<=b<=a else 0
    preds=[];used=0
    for j in range(m):
        used+=choose(m,j)-choose(m-len(F),j-len(F));preds.append(used)
    assert preds+[d]==profile
    # Direct Gram from realified matrices. <v,w>=real(v,w)+i real(iv,w).
    T=cols(t);J=cols([times_i(x) for x in t]);R=T.transpose()*metric*T;I=J.transpose()*metric*T
    D=[[R[i,i]+R[j,j]-2*R[i,j] for j in range(m)] for i in range(m)]
    assert all(D[i][j]==sum((a-c)**2+(b-e)**2 for (a,b),(c,e) in zip(ys[i],ys[j])) for i in range(m) for j in range(m))
    return dict(name=name,m=m,active=F,rank=r,dimension=d,profile=profile,proper_action_checks=actions,
        terminal_real=[[str(x) for x in row] for row in R.tolist()],terminal_imag=[[str(x) for x in row] for row in I.tolist()],
        squared_distances=[[str(x) for x in row] for row in D],full_classical_norm2=str(fmpq(sum(t*t for t in classical(N-1)), n)),
        zero_common=zero_product)

def real(ys):return [[(x,0) for x in y] for y in ys]
