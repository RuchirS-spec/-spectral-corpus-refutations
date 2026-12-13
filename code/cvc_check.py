"""Re-check each exported SMT-LIB problem with cvc5's Python API (independent of z3)."""
import sys, glob, collections, multiprocessing as mp, cvc5
def run(path):
    tm = cvc5.TermManager(); s = cvc5.Solver(tm)
    s.setOption('tlimit-per', '20000'); s.setOption('produce-models', 'false')
    p = cvc5.InputParser(s); p.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6, path)
    sm = p.getSymbolManager(); res = None
    while True:
        cmd = p.nextCommand()
        if cmd.isNull(): break
        out = cmd.invoke(s, sm)
        if 'check-sat' in str(cmd): res = out.strip()
    return path.split('/')[-1][:-5], res
if __name__ == '__main__':
    files = sorted(glob.glob('smt/*.smt2'))
    with mp.get_context('fork').Pool(2) as P: res = P.map(run, files, chunksize=8)
    c = collections.Counter(r for _, r in res); print('cvc5 on', len(files), 'z3-proved problems:', dict(c))
    open('cvc5_results.txt', 'w').write('\n'.join(f'{i} {r}' for i, r in res))
    print('NOT unsat:', [i for i, r in res if r != 'unsat'][:20])
