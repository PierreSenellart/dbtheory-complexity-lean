import itertools
# trees: (label, tuple children); patterns: ('lab',l)/('n',k)/('t',k) nodes
def match(p,t,b,th):
    (k,nm),pc=p
    if k=='t':
        if nm in th: return th[nm]==t
        th[nm]=t; return True
    lab,tc=t
    if k=='lab':
        if lab!=nm: return False
    else:
        if nm in b and b[nm]!=lab: return False
        b[nm]=lab
    if len(pc)!=len(tc): return False
    return all(match(x,y,b,th) for x,y in zip(pc,tc))
def inst(p,b,th):
    (k,nm),pc=p
    if k=='t': return th[nm]
    return ((nm if k=='lab' else b[nm]),tuple(inst(x,b,th) for x in pc))
def positions(t,path=()):
    yield path,t
    for i,c in enumerate(t[1]): yield from positions(c,path+(i,))
def replace(t,path,new):
    if not path: return new
    l,cs=t; cs=list(cs); cs[path[0]]=replace(cs[path[0]],path[1:],new); return (l,tuple(cs))
def steps(rho,t):
    out=set()
    for p,s in positions(t):
        b={};th={}
        if match(rho[0],s,b,th): out.add(replace(t,p,inst(rho[1],b,th)))
    return out
def reach(G,t,k):
    cur={t}; seen={t}
    for _ in range(k):
        nxt=set()
        for u in cur:
            for r in G: nxt|=steps(r,u)
        seen|=nxt; cur=nxt
    return seen
L=lambda l,*c:(l,tuple(c))
P=lambda k,nm,*c:((k,nm),tuple(c))
def snake(vs,bottom):
    # vs: list of var subtrees 1..n ; v_k = (v_{k+1}, V_k), v_n = (bottom, V_n)
    n=len(vs); t=L('d',bottom,vs[n-1])
    for k in range(n-2,-1,-1): t=L('d',t,vs[k])
    return t
def snakestar(vs):
    n=len(vs); t=L('e',vs[n-1],vs[n-2])
    for k in range(n-3,-1,-1): t=L('e',t,vs[k])
    return t
def example(C,n,ci):
    src=[];tgt=[]
    for i in range(1,n+1):
        a=f'a{ci}_{i}'; b=f'b{ci}_{i}'
        if i in C and C[i]>0: src.append(L('d',L(a),L(b))); tgt.append(L('e',L(a),L(b)))
        elif i in C: src.append(L('d',L(b),L(a))); tgt.append(L('e',L(a),L(b)))
        else: src.append(L('d',L(a),L(a))); tgt.append(L('e',L(a),L(a)))
    return snake(src,L('z')), snakestar(tgt)
def rho_alpha(alpha,n):
    bs=[];hs=[]
    for i in range(1,n+1):
        x=P('n',2*i); y=P('n',2*i+1)
        bs.append(P('lab','d',x,y))
        hs.append(P('lab','e',y,x) if alpha[i]==0 else P('lab','e',x,y))
    b=P('lab','d',P('lab','z'),bs[n-1])
    for k in range(n-2,-1,-1): b=P('lab','d',b,bs[k])
    h=P('lab','e',hs[n-1],hs[n-2])
    for k in range(n-3,-1,-1): h=P('lab','e',h,hs[k])
    return (b,h)
swap=(P('n',0,P('n',1),P('n',2)),P('n',0,P('n',2),P('n',1)))
phi=[{1:1,2:-1,3:1},{2:1,3:1,4:1},{1:-1,3:-1,4:-1}]
n=4
ex=[example(C,n,ci) for ci,C in enumerate(phi)]
ex+= [(L('h1',L('h2'),L('h3')),L('h1',L('h3'),L('h2'))),(L('h4',L('h5'),L('h6')),L('h4',L('h6'),L('h5')))]
for alpha in itertools.product([0,1],repeat=n):
    al={i+1:alpha[i] for i in range(n)}
    sat=all(any((al[v]==1)==(s>0) for v,s in C.items()) for C in phi)
    G=[rho_alpha(al,n),swap]
    ok=all(t2 in reach(G,t1,3) for t1,t2 in ex)
    print(alpha,'sat' if sat else 'unsat','explained' if ok else 'NOT explained')
