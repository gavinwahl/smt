import sys
n=int(sys.argv[1])
nv=0; cl=[]
def new():
    global nv; nv+=1; return nv
F=new(); cl.append([-F])
def AND(a,b):
    if a==F or b==F: return F
    o=new(); cl.extend([[-o,a],[-o,b],[o,-a,-b]]); return o
def XOR(a,b):
    if a==F: return b
    if b==F: return a
    o=new(); cl.extend([[-o,a,b],[-o,-a,-b],[o,-a,b],[o,a,-b]]); return o
def OR(a,b):
    if a==F: return b
    if b==F: return a
    o=new(); cl.extend([[o,-a],[o,-b],[-o,a,b]]); return o
a=[new() for _ in range(n)]; b=[new() for _ in range(n)]
# ripple carry
rip=[]; c=F
for x,y in zip(a,b):
    t=XOR(x,y); rip.append(XOR(t,c)); c=OR(AND(x,y),AND(t,c))
rip.append(c)
# Kogge-Stone parallel prefix
g=[AND(x,y) for x,y in zip(a,b)]; p0=[XOR(x,y) for x,y in zip(a,b)]; p=p0[:]
d=1
while d<n:
    g2=g[:]; p2=p[:]
    for i in range(d,n):
        g2[i]=OR(g[i],AND(p[i],g[i-d])); p2[i]=AND(p[i],p[i-d])
    g,p=g2,p2; d*=2
ks=[p0[0]]+[XOR(p0[i],g[i-1]) for i in range(1,n)]+[g[n-1]]
dd=F
for x,y in zip(rip,ks): dd=OR(dd,XOR(x,y))
cl.append([dd])
print(f"p cnf {nv} {len(cl)}")
for c in cl: print(' '.join(map(str,c)),0)
