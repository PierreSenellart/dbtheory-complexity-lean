import itertools, sys
# tree: (label, tuple(children)); pattern node: (kind, name, children) kind in 'n','t'
def shapes(maxn):
    # ordered tree shapes up to maxn nodes: represented as tuple of child shapes
    res=set()
    def gen(n):
        if n==1: return [()]
        out=[]
        # root + forest of n-1 nodes
        for f in forests(n-1): out.append(f)
        return out
    def forests(n):
        if n==0: return [()]
        out=[]
        for k in range(1,n+1):
            for t in gen(k):
                for rest in forests(n-k):
                    out.append((t,)+rest)
        return out
    for n in range(1,maxn+1):
        for s in gen(n): res.add(s)
    return list(res)
def count(s): return 1+sum(count(c) for c in s)
def nodes(s,path=()):
    yield path,s
    for i,c in enumerate(s): yield from nodes(c,path+(i,))
SH=shapes(3)
def labelings(shape, avail=None):
    # assign each node a var: ('n',k) or ('t',k) (t only at leaves); canonical naming
    ns=list(nodes(shape))
    out=[]
    def rec(i,assign,nn,nt):
        if i==len(ns):
            out.append(dict(assign)); return
        p,s=ns[i]
        opts=[]
        if avail is None:
            for k in range(nn+1): opts.append(('n',k))
            if s==():
                for k in range(nt+1): opts.append(('t',k))
        else:
            for v in avail:
                if v[0]=='n' or s==(): opts.append(v)
        for o in opts:
            assign[p]=o
            if avail is None:
                rec(i+1,assign,nn+(1 if o==('n',nn) else 0),nt+(1 if o==('t',nt) else 0))
            else: rec(i+1,assign,nn,nt)
            del assign[p]
    rec(0,{},0,0)
    return [(shape,a) for a in out]
def build(shape,a,path=()):
    return (a[path],tuple(build(c,a,path+(i,)) for i,c in enumerate(shape)))
def match(pat,t,b,th):
    (k,nm),pc=pat
    if k=='t':
        if nm in th: return th[nm]==t
        th[nm]=t; return True
    lab,tc=t
    if nm in b:
        if b[nm]!=lab: return False
    else: b[nm]=lab
    if len(pc)!=len(tc): return False
    return all(match(p,c,b,th) for p,c in zip(pc,tc))
def inst(pat,b,th):
    (k,nm),pc=pat
    if k=='t': return th[nm]
    return (b[nm],tuple(inst(p,b,th) for p in pc))
def positions(t,path=()):
    yield path,t
    for i,c in enumerate(t[1]): yield from positions(c,path+(i,))
def replace(t,path,new):
    if not path: return new
    l,cs=t; cs=list(cs); cs[path[0]]=replace(cs[path[0]],path[1:],new); return (l,tuple(cs))
def steps(rho,t):
    body,head=rho
    out=set()
    for p,s in positions(t):
        b={};th={}
        if match(body,s,b,th):
            out.add(replace(t,p,inst(head,b,th)))
    return out
def vars_of(pat,acc):
    (k,nm),pc=pat; acc.add((k,nm))
    for c in pc: vars_of(c,acc)
    return acc
src=('h1',(('h2',()),('h3',())))
tgt=('h1',(('h3',()),('h2',())))
good=[]
for bs in SH:
  for (s,a) in labelings(bs):
    body=build(s,a)
    bv=sorted(vars_of(body,set()))
    for hs in SH:
      for (s2,a2) in labelings(hs,bv):
        head=build(s2,a2)
        rho=(body,head)
        cur={src}; ok=False
        for k in range(3):
            nxt=set()
            for t in cur: nxt|=steps(rho,t)
            if tgt in nxt: ok=True;break
            cur=nxt
        if ok: good.append((body,head,k+1))
def show(p):
    (k,nm),pc=p
    s=('x' if k=='n' else 'X')+str(nm)
    return s+('('+','.join(show(c) for c in pc)+')' if pc else '')
for b,h,k in good: print(show(b),'=>',show(h),k)
print(len(good))
