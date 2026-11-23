import sys
n=int(sys.argv[1]); variant=sys.argv[2]
nv=0; cl=[]
def new():
    global nv; nv+=1; return nv
F=new(); cl.append([-F]); T=-F
cache={}
def AND(a,b):
    if a==F or b==F: return F
    if a==T: return b
    if b==T: return a
    k=('a',min(a,b),max(a,b))
    if k in cache: return cache[k]
    o=new(); cl.extend([[-o,a],[-o,b],[o,-a,-b]]); cache[k]=o; return o
def XOR(a,b):
    if a==F: return b
    if b==F: return a
    if a==T: return -b
    if b==T: return -a
    k=('x',min(a,b),max(a,b))
    if k in cache: return cache[k]
    o=new(); cl.extend([[-o,a,b],[-o,-a,-b],[o,-a,b],[o,a,-b]]); cache[k]=o; return o
def OR(a,b): return -AND(-a,-b)
def add(x,y):
    out=[]; c=F
    for a,b in zip(x,y):
        t=XOR(a,b); out.append(XOR(t,c)); c=OR(AND(a,b),AND(t,c))
    return out
def mul(a,b):  # shift and add over the bits of b, truncated to n bits
    acc=[F]*n
    for i in range(n): acc=add(acc,[F]*i+[AND(a[j],b[i]) for j in range(n-i)])
    return acc
x=[new() for _ in range(n)]; y=[new() for _ in range(n)]
one=[T]+[F]*(n-1)
x1=add(x,one)
if variant=='A': l=mul(x1,y); r=add(mul(x,y),y)      # increment the masked operand
else:            l=mul(y,x1); r=add(mul(y,x),y)      # increment the operand whose bits are iterated
d=F
for p,q in zip(l,r): d=OR(d,XOR(p,q))
cl.append([d])
print(f"p cnf {nv} {len(cl)}")
for c in cl: print(' '.join(map(str,c)),0)
