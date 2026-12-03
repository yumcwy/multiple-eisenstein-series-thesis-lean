import Thesis

/-! Lemma 4.24 · partial

Manuscript proof: 05_l_functions.tex, lines 712–718

For each index with entries at least two, dominated convergence gives the multiple zeta limit of its ordered Fourier series; the phase and the finite linearity step give the cusp calibration once the cited triangular expansion (1.33) is supplied for the lattice MES.
-/

#check Thesis.Analytic.Cusp.phi_positive_series
#print axioms Thesis.Analytic.Cusp.phi_positive_series
#check Thesis.Analytic.Cusp.theta_limit
#print axioms Thesis.Analytic.Cusp.theta_limit
#check Thesis.Analytic.Cusp.theta_bounded
#print axioms Thesis.Analytic.Cusp.theta_bounded
#check Thesis.Analytic.Cusp.g_cusp_limit
#print axioms Thesis.Analytic.Cusp.g_cusp_limit
#check Thesis.Analytic.Cusp.g_bound
#print axioms Thesis.Analytic.Cusp.g_bound
#check Thesis.Analytic.Cusp.g_lower_weight
#print axioms Thesis.Analytic.Cusp.g_lower_weight
#check Thesis.Analytic.Cusp.leading_fourier_limit
#print axioms Thesis.Analytic.Cusp.leading_fourier_limit
#check Thesis.Analytic.Cusp.triangular_cusp_limit
#print axioms Thesis.Analytic.Cusp.triangular_cusp_limit
#check Thesis.Analytic.Cusp.cusp_limit_linear
#print axioms Thesis.Analytic.Cusp.cusp_limit_linear

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Lemma 4.24 is partial. See docs/verification.md for the proved components."
