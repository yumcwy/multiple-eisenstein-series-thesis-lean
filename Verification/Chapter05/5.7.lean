import Thesis

/-! Theorem 5.7 · partial

Manuscript proof: 06_primes.tex, lines 427–458

The exact number of index pairs, fixed-modulus equidistribution with an explicit constant and the uniform square-free bound are proved; the analytic tail estimates and passage to the limit are pending.
-/

#check Thesis.Primes.Periods.pairCard_eq
#print axioms Thesis.Primes.Periods.pairCard_eq
#check Thesis.Primes.Periods.equidistribution
#print axioms Thesis.Primes.Periods.equidistribution
#check Thesis.Primes.Congruences.count_bound
#print axioms Thesis.Primes.Congruences.count_bound

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 5.7 is partial. See docs/verification.md for the proved components."
