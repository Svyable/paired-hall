from itertools import combinations
def hall_ok(lists):
    n=len(lists)
    for r in range(1,n+1):
        for idx in combinations(range(n),r):
            if len(set().union(*(lists[i] for i in idx))) < r:
                return False
    return True
# positive
if not hall_ok([{1,2},{2,3},{1,3}]): raise SystemExit("positive failed")
# falsifier: two lists share one element
if hall_ok([{1},{1},{1,2}]): raise SystemExit("falsifier failed")
# boundary: empty system and singleton
if not hall_ok([]): raise SystemExit("empty boundary failed")
if not hall_ok([{7}]): raise SystemExit("singleton failed")
if hall_ok([set()]): raise SystemExit("empty-list falsifier failed")
print("paired-hall check PASS")
