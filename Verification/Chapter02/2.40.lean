import Thesis

/-! Lemma 2.40 · partial

Manuscript proof: 03_multiple_schur_series.tex, lines 633–635

The word-character proof treats empty words, inputs of length at least two and pairs of letters, then extends the result bilinearly.
-/

#check Thesis.Tableaux.Words.length_bound
#print axioms Thesis.Tableaux.Words.length_bound
#check Thesis.Tableaux.Words.singleton_rho
#print axioms Thesis.Tableaux.Words.singleton_rho
#check Thesis.Tableaux.Words.single_site_words
#print axioms Thesis.Tableaux.Words.single_site_words
#check Thesis.Tableaux.Words.single_site_character
#print axioms Thesis.Tableaux.Words.single_site_character

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Lemma 2.40 is partial. See docs/verification.md for the proved components."
