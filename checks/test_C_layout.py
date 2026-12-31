from collections import defaultdict

def check(k):
 nodes=defaultdict(set);edges=defaultdict(set)
 def add_edge(a,b,typ):
  assert ((b[0]-a[0],b[1]-a[1]) in ((1,0),(0,1))), (a,b,typ)
  nodes[a].add(typ);nodes[b].add(typ);edges[(a,b)].add(typ)
 for i in range(1,k+1):
  d=16*i; bar=d+8;top=12*k+10
  row='R'+str(i);pr='PR'+str(i)
  add_edge((d+1,0),(d+1,1),row)
  for v in range(1,top):
   x=(d+v,v);y=(d+v+1,v+1)
   if v in {12*j+6 for j in range(1,k+1)}:
    z=(d+v,v+1)
   else:z=(d+v+1,v)
   add_edge(x,z,row);add_edge(z,y,row)
  add_edge((d+top,top),(d+top+1,top),row)
  for u in range(d+top+2,d+top+9):add_edge((u-1,top),(u,top),row)
  for x in range(d+1,d+9):add_edge((x,0),(x+1,0),pr)
  add_edge((d+9,0),(bar+1,1),pr)
  for v in range(1,top):
   x=(bar+v,v);y=(bar+v+1,v+1)
   if v in ({12*j for j in range(1,k+1)}|{12*j+6 for j in range(1,k+1)}):
    z=(bar+v,v+1)
   else:z=(bar+v+1,v)
   add_edge(x,z,pr);add_edge(z,y,pr)
 for j in range(1,k+1):
  V=12*j;top=V+6;s=V+6;t=12*j+16*k+17
  co='C'+str(j);pc='PC'+str(j)
  for u in range(s,t):
   if any(u==16*i+V for i in range(1,k+1)):continue
   add_edge((u,V),(u+1,V),co)
  for v in range(V,top):add_edge((t,v),(t,v+1),co)
  for v in range(V,top):add_edge((s,v),(s,v+1),pc)
  for u in range(s,t):add_edge((u,top),(u+1,top),pc)
 for i in range(1,k+1):
  for j in range(1,k+1):
   x=16*i+12*j;y=12*j;typ='G'+str(i)+'-'+str(j)
   add_edge((x,y-3),(x,y-2),typ);add_edge((x,y-2),(x,y-1),typ)
   add_edge((x,y-3),(x+1,y-3),typ)
   for v in range(y-3,y):add_edge((x+1,v),(x+1,v+1),typ)
 bad_edges={e:cats for e,cats in edges.items() if len(cats)>1}
 # permissible multi-family nodes
 allowed=set()
 for i in range(1,k+1):
  d=16*i;top=12*k+10
  allowed.add((d+1,0));allowed.add((d+8+top,top))
  for j in range(1,k+1):
   V=12*j;x=d+V
   allowed|={(x,V-1),(x,V),(x+1,V)} # mu, A, B
   allowed|={(d+V+6,V+6),(d+8+V,V),(d+8+V+6,V+6)}
 for j in range(1,k+1):
  V=12*j;s=V+6;t=V+16*k+17
  allowed.add((s,V));allowed.add((t,V+6))
 bad_nodes={node:cats for node,cats in nodes.items() if len(cats)>1 and node not in allowed}
 ports=defaultdict(list)
 for (a,b),cats in edges.items():
  typ='right' if a[0]+1==b[0] else 'up'
  ports[(a,typ)].append(b)
  ports[(b,'left' if typ=='right' else 'down')].append(a)
 bad_ports={p:targets for p,targets in ports.items() if len(targets)>1}
 # dangling non sources/sinks
 terminals=set()
 for i in range(1,k+1):
  terminals|={(16*i+1,0),(16*i+8+12*k+10,12*k+10)}
 for j in range(1,k+1):
  terminals|={(12*j+6,12*j),(12*j+16*k+17,12*j+6)}
 degree=defaultdict(int)
 for a,b in edges: degree[a]+=1;degree[b]+=1
 bad_dangling={x:degree[x] for x in nodes if degree[x]<2 and x not in terminals}
 countN=len(nodes);levels=defaultdict(int)
 for u,v in nodes:levels[u+v]+=1
 return {'k':k,'nodes':countN,'edges':len(edges),'bad_edges':len(bad_edges),'bad_nodes':len(bad_nodes),'bad_ports':len(bad_ports),'dangling':len(bad_dangling),'max_level':max(levels.values()),'bound_ok':countN<=85*k*k+88*k and max(levels.values())<=6*k,'details':(list(bad_edges.items())[:3],list(bad_nodes.items())[:4],list(bad_ports.items())[:3],list(bad_dangling.items())[:3])}

if __name__=='__main__':
 for k in range(1,10):print(check(k))
