import Thesis.Tableaux.FullMerge

/-! # The word character in Lemma 2.40 -/
namespace Thesis.Tableaux.Words
noncomputable section
open Classical
variable {K A S : Type*} [CommRing K] [CommRing S] [Algebra K S]

private theorem long_words_vanish (f : A → S) (p : Terms K A)
    (h : ∀ t ∈ p, 2 ≤ t.2.length) : evaluate [f] p = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht := h t (by simp)
    have hp := ih (fun u hu => h u (by simp [hu]))
    rcases t with ⟨k,w⟩
    cases w with
    | nil => simp at ht
    | cons c cs =>
      cases cs with
      | nil => simp at ht
      | cons e es => simpa [evaluate,singleton_rho] using hp

private theorem character_two_letters (d : A → A → (A →₀ K)) (f : A → S)
    (a c : A) : evaluate [f] (quasiShuffle d [a] [c]) = Finsupp.linearCombination K f (d a c) := by
  simp [quasiShuffle,evaluate,prepend,merged,expansion,List.flatMap_map,
    singleton_rho,← List.map_eq_flatMap,Finset.sum_map_toList,Finsupp.linearCombination_apply,
    Finsupp.sum,Algebra.smul_def]

/-- The proof on basis words follows the three cases of Lemma 2.40:
an empty input, an input of length at least two, or two letters. -/
theorem single_site_words (d : A → A → (A →₀ K)) (f : A → S)
    (hf : ∀ a c, Finsupp.linearCombination K f (d a c) = f a * f c)
    (u v : List A) : evaluate [f] (quasiShuffle d u v) = wordValue [f] u * wordValue [f] v := by
  cases u with
  | nil => simp [quasiShuffle,evaluate]
  | cons a u =>
    cases v with
    | nil => simp [quasiShuffle,evaluate]
    | cons c v =>
      cases u with
      | cons a' u =>
        rw [long_words_vanish _ _ (fun t ht => by
          have h := (length_bound _ _ _ t ht).1; simp only [List.length_cons] at h; omega)]
        simp [singleton_rho]
      | nil =>
        cases v with
        | nil => simp [character_two_letters,hf,singleton_rho]
        | cons c' v =>
          rw [long_words_vanish _ _ (fun t ht => by
            have h := (length_bound _ _ _ t ht).2; simp only [List.length_cons] at h; omega)]
          simp [singleton_rho]

/-- Linear extension of the lemma from basis words to arbitrary word polynomials. -/
theorem single_site_character (d : A → A → (A →₀ K)) (f : A → S)
    (hf : ∀ a c, Finsupp.linearCombination K f (d a c) = f a * f c)
    (P Q : WordPolynomial K A) :
    evaluation [f] (product d P Q) = evaluation [f] P * evaluation [f] Q := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu,hv,add_mul]
  | single u k =>
    induction Q using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [hv,hw,mul_add]
    | single v l =>
      simp only [product,Finsupp.linearCombination_single,LinearMap.smul_apply,map_smul,
        evaluation_collect,single_site_words _ _ hf]
      simp [evaluation,Algebra.smul_def,mul_assoc,mul_left_comm]

end
end Thesis.Tableaux.Words
