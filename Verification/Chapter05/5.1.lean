import Thesis

/-! Theorem 5.1 · partial

Manuscript proof: 06_primes.tex, lines 42–79

The written polynomial calculation for both Schur expressions is verified, including the multiple of the stated relation, while identification with the weighted-partition Fourier series is pending.
-/

#check Thesis.Primes.first_schur_polynomial
#print axioms Thesis.Primes.first_schur_polynomial
#check Thesis.Primes.second_schur_polynomial
#print axioms Thesis.Primes.second_schur_polynomial

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 5.1 is partial. See docs/verification.md for the proved components."
