import Proofs.filtration_height_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
open entropy_decomposition_determinant MvPolynomial NumberField height_bound_monomial_system

namespace height_bound_algebraic_independence

variable {F : Type} [Field F] [NumberField F]

theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : 0 ≤ log_house x :=
  Real.log_nonneg (le_max_left _ _)

theorem height_zero_is_zero_height_integer_embedding : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, house]

theorem valuation_neg_one : log_house (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [log_house, h]

theorem rename_coeff_injective {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem height_bound_rename_valuation_coeff_bounds {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (left_kernel_of_one_minus_eps : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : bounded_polynomial_condition_algebraic_number_theory_minkowski_2 k Q J P) :
    bounded_polynomial_condition_algebraic_number_theory_minkowski_2 (degree_bound_sq_filtration_height_bounds k) Q' (2 * J) (rename (Sum.inl : ι → triple_sum_type ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold degree_bound_sq_filtration_height_bounds
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * log_house x ≤ J → (Q' : ℝ) * log_house x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * log_house x ≤ Q * log_house x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (height_nonneg_height_bounds_and_polynomial_evaluation x)
      linarith
    rcases rename_coeff_injective Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, height_zero_is_zero_height_integer_embedding]; linarith

theorem coeff_cX_minus_XYXZ {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w) (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_idempotent_eq : (X y * X w : MvPolynomial σ (𝓞 F)) = monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_idempotent_eq, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end height_bound_algebraic_independence

open height_bound_algebraic_independence in
theorem trivial_reflexive_eq_conclusion : auxiliary_polynomial_construction_filtration_height_bounds := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ left_kernel_of_one_minus_eps hρ hm i
  rcases i with i | j
  · refine ⟨height_bound_rename_valuation_coeff_bounds hk hQ left_kernel_of_one_minus_eps (ρ i) (hρ i).1, ?_⟩
    simp only [quadratic_aux_polynomial, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [quadratic_aux_polynomial, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold degree_bound_sq_filtration_height_bounds; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold degree_bound_sq_filtration_height_bounds; nlinarith
    · simp only [quadratic_aux_polynomial, Sum.elim_inr]
      rcases coeff_cX_minus_XYXZ (m j) (x := (Sum.inl (u j) : triple_sum_type ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, valuation_neg_one]; linarith
      · rw [h, height_zero_is_zero_height_integer_embedding]; linarith
    · simp [quadratic_aux_polynomial, triple_sum_elim, (hm j).1]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
