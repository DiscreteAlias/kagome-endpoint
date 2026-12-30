"""Apply the dressed packet multipliers after accumulating by grade."""
import sys
from collections import defaultdict
v=[0,100000000,100016688,100128684,100485952,101818062,104988830,109963208]
table=defaultdict(int)
for line in sys.stdin:
    kind,*values=line.split()
    *key,i,j,z=map(int,values)
    assert 1<=i<=7 and 1<=j<=7
    table[(kind,*key)]+=z*v[i]*v[j]
for key,z in sorted(table.items()):
    if z:
        print(*key,z)
