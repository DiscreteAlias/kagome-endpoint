"""Generate checked batches for two diagonal energy columns."""
from pathlib import Path
from pack import header,footer,read

B=2**60
directory=Path('Kagome/Certificate/Diagonal')
directory.mkdir(parents=True,exist_ok=True)
def pair(j):
    return sum((j>>i)&(j>>((i+1)%6))&1 for i in range(6))
values=[B*pair(j) if j<64 else 1 for j in range(67)]
def terms(tag):
    for w,d in read(Path('data',tag+'.txt.gz')):
        yield 2*d*sum(values[w>>(21+13*i)&127] for i in range(8))
for tag,count,low,high in [('triangle',1,1813138664544,15508545984),('mobile',60,85947031958190840,620090189286348)]:
    names=[]
    parts=list(terms(tag))
    assert sum(parts)==low+B*high
    for i in range(count):
        d=sum(parts[i*10000:(i+1)*10000] if count>1 else parts)
        name=f'{tag}{i:02d}'
        src='import Kagome.Certificate.Diagonal\nimport Kagome.Certificate.Data.'+name.capitalize()+'\n\n'+header+f'''
theorem {name}_diag : {name}.diag = {d} := by decide +kernel

'''+footer
        (directory/(name.capitalize()+'.lean')).write_text(src)
        names.append((name,d))
    src='import Kagome.Certificate.Data.'+tag.capitalize()+'\n'
    src+=''.join(f'import Kagome.Certificate.Diagonal.{name.capitalize()}\n' for name,_ in names)
    src+='\n'+header+'\n'
    z=0
    while len(names)>1:
        level=[]
        for i in range(0,len(names)-1,2):
            (a,d),(b,e)=names[i:i+2]
            z+=1
            node=f'{tag}Node{z}'
            src+=f'theorem {node}_diag : {node}.diag = {d+e} := diag_join {a}_diag {b}_diag\n'
            level.append((node,d+e))
        names=level+([names[-1]] if len(names)%2 else [])
    src+=f'\ntheorem {tag}_diag : {tag}.diag = {low} + base * {high} := {names[0][0]}_diag\n\n'+footer
    (directory/(tag.capitalize()+'.lean')).write_text(src)
