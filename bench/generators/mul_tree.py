import sys
n=int(sys.argv[1]); share=len(sys.argv)>2 and sys.argv[2]=='share'
nv=0; cl=[]
def new():
    global nv; nv+=1; return nv
F=new(); cl.append([-F])
cache={}
def AND(a,b):
    if a==F or b==F: return F
    k=('a',min(a,b),max(a,b))
    if share and k in cache: return cache[k]
    o=new(); cl.extend([[-o,a],[-o,b],[o,-a,-b]]); cache[k]=o; return o
def XOR(a,b):
    if a==F: return b
    if b==F: return a
    o=new(); cl.extend([[-o,a,b],[-o,-a,-b],[o,-a,b],[o,a,-b]]); return o
def OR(a,b):
    if a==F: return b
    if b==F: return a
    o=new(); cl.extend([[o,-a],[o,-b],[-o,a,b]]); return o
def add(x,y):
    out=[]; c=F
    for a,b in zip(x,y):
        t=XOR(a,b); out.append(XOR(t,c)); c=OR(AND(a,b),AND(t,c))
    return out
a=[new() for _ in range(n)]; b=[new() for _ in range(n)]
W=2*n
def row(i): return [F]*i+[AND(a[j],b[i]) for j in range(n)]+[F]*(W-n-i)
# shift and add: a linear chain of additions
acc=[F]*W
for i in range(n): acc=add(acc,row(i))
# adder tree: balanced
rows=[row(i) for i in range(n)]
while len(rows)>1:
    nxt=[add(rows[k],rows[k+1]) for k in range(0,len(rows)-1,2)]
    if len(rows)%2: nxt.append(rows[-1])
    rows=nxt
tree=rows[0]
d=F
for p,q in zip(acc,tree): d=OR(d,XOR(p,q))
cl.append([d])
print(f"p cnf {nv} {len(cl)}")
for c in cl: print(' '.join(map(str,c)),0)
