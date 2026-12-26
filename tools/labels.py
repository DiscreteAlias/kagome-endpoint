"""Kernel check of the admissible alphabet and ring counts for all slots."""
from pathlib import Path
from pack import header,footer
directory=Path('Kagome/Certificate/Checks')
directory.mkdir(parents=True,exist_ok=True)
for tag,count in [('triangle',1),('mobile',60)]:
    names=[]
    for i in range(count):
        name=f'{tag}{i:02d}'
        src='import Kagome.Certificate.Labels\nimport Kagome.Certificate.Data.'+name.capitalize()+'\n\n'+header+f'''
theorem {name}_legal : {name}.legal = true := by decide +kernel

'''+footer
        (directory/(name.capitalize()+'.lean')).write_text(src)
        names.append(name)
    src='import Kagome.Certificate.Data.'+tag.capitalize()+'\n'
    src+=''.join(f'import Kagome.Certificate.Checks.{name.capitalize()}\n' for name in names)
    src+='\n'+header+'\n'
    z=0
    while len(names)>1:
        level=[]
        for i in range(0,len(names)-1,2):
            a,b=names[i:i+2]
            z+=1
            node=f'{tag}Node{z}'
            src+=f'theorem {node}_legal : {node}.legal = true := legal_join {a}_legal {b}_legal\n'
            level.append(node)
        names=level+([names[-1]] if len(names)%2 else [])
    src+=f'\ntheorem {tag}_legal : {tag}.legal = true := {names[0]}_legal\n\n'+footer
    (directory/(tag.capitalize()+'.lean')).write_text(src)
