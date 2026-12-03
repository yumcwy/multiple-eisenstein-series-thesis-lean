import Thesis

/-! Theorem 5.5 · partial

Manuscript proof: 06_primes.tex, lines 243–257

The lower-density expression is defined using a liminf and its unconditional numerical constant exceeds 0.2139. The asserted asymptotic estimates remain outstanding. The pointwise integer inequality and its summed two-moment bound are proved for every multiplicity function; the analytic density estimates remain pending.
-/

#check Thesis.Sun.UnconditionalDensityBound
#print axioms Thesis.Sun.UnconditionalDensityBound
#check Thesis.Sun.unconditional_constant
#print axioms Thesis.Sun.unconditional_constant
#check Thesis.Primes.moment_pointwise
#print axioms Thesis.Primes.moment_pointwise
#check Thesis.Primes.moment_bound
#print axioms Thesis.Primes.moment_bound

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 5.5 is partial. See docs/verification.md for the proved components."
