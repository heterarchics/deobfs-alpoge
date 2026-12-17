module
public import Proofs.wronskian_dual_height_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.derivations_and_power_series_independence

open MvPolynomial

theorem derivation_valuation_bound_derivations_and_power_series_independence {K : Type} [Field K] [CharZero K]
    (κ : IntermediateField ℚ K) {s : ℕ} (T : Fin s → K) (hT : IsTranscendenceBasis κ T)
    (q : MvPolynomial (Fin s) κ) (hq : Prime q) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (e : Finset K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (h_subalgebra_le : R ≤ B) (hBe : ∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K))
    (h_mu_prop_2 : ∀ b ∈ B, v b ≤ 1) :
    ∃ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) ∧ (∃ N, ∀ b ∈ B, v (d b) ≤ N) ∧
      v (d (aeval T q)) = 1 := by
  classical
  obtain ⟨D, mul_ineq, h_d_in_adjoin⟩ := bounded_height_framework.V.derivation_logarithmic_matrix.existence_of_dual_derivations_derivation_logarithmic_matrix K κ (Fin s) T hT
  have hinj : ∀ p : MvPolynomial (Fin s) κ, aeval T p = 0 → p = 0 := fun p h =>
    hT.1 (h.trans (map_zero _).symm)
  have kernel_nonzero : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → aeval T b ≠ 0 := fun b hb h =>
    hb (by rw [hinj b h]; exact dvd_zero q)
  have aeval_mem : ∀ p : MvPolynomial (Fin s) κ, aeval T p ∈ R := fun p =>
    (hR _).mpr ⟨p, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by rw [map_one, mul_one]⟩
  have inv_pos_r : ∀ b : MvPolynomial (Fin s) κ, ¬ q ∣ b → (aeval T b)⁻¹ ∈ R := fun b hb =>
    (hR _).mpr ⟨1, b, hb, by rw [map_one, inv_mul_cancel₀ (kernel_nonzero b hb)]⟩
  have eval_eq_value : ∀ r ∈ R, v r ≤ 1 := fun r hr => h_mu_prop_2 r (h_subalgebra_le hr)
  have h_d : ∀ i (p : MvPolynomial (Fin s) κ), D i (aeval T p) = aeval T (pderiv i p) := by
    intro i p
    induction p using MvPolynomial.induction_on
    next a =>
      rw [aeval_C, pderiv_C, map_zero]
      exact mul_ineq i _ a.2
    next p p' hp hp' =>
      rw [map_add, map_add, map_add, map_add, hp, hp']
    next p j hp =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, smul_eq_mul, hp, h_d_in_adjoin, pderiv_X]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  obtain ⟨i, hi⟩ := bounded_height_framework.V.derivation_logarithmic_matrix.prime_has_nonzero_partial_derivative_derivation_logarithmic_matrix hq
  have hdR : ∀ r ∈ R, D i r ∈ R := fun r hr => by
    obtain ⟨a, b, hb, hab⟩ := (hR r).mp hr
    have h1 := congrArg (fun x => D i x) hab
    simp only [Derivation.leibniz, smul_eq_mul] at h1
    have h2 : D i r = (D i (aeval T a) - r * D i (aeval T b)) * (aeval T b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (kernel_nonzero b hb)]
      linear_combination h1
    rw [h2, h_d, h_d]
    exact R.mul_mem (R.sub_mem (aeval_mem _) (R.mul_mem hr (aeval_mem _))) (inv_pos_r b hb)
  refine ⟨D i, fun r hr => eval_eq_value _ (hdR r hr), ?_, ?_⟩
  · refine ⟨max 1 (e.sup fun x => v (D i x)), fun b hb => ?_⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ((hBe b).mp hb)
    · intro x hx
      exact le_max_of_le_right (Finset.le_sup (f := fun x => v (D i x)) (Finset.mem_coe.mp hx))
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact v.map_add_le hx hy
    · intro r x hx ih
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine v.map_add_le ?_ ?_
      · rw [map_mul]
        calc v (algebraMap R K r) * v (D i x) ≤ 1 * max 1 (e.sup fun x => v (D i x)) :=
              mul_le_mul' (eval_eq_value _ r.2) ih
          _ = _ := one_mul _
      · rw [map_mul]
        calc v x * v (D i (algebraMap R K r)) ≤ 1 * 1 :=
              mul_le_mul' (h_mu_prop_2 x ((hBe x).mpr hx)) (eval_eq_value _ (hdR _ r.2))
          _ = 1 := one_mul _
          _ ≤ _ := le_max_left _ _
  · rw [h_d]
    have h1 : v (aeval T (pderiv i q)) ≤ 1 := eval_eq_value _ (aeval_mem _)
    have h2 : v (aeval T (pderiv i q))⁻¹ ≤ 1 := eval_eq_value _ (inv_pos_r _ hi)
    rw [map_inv₀] at h2
    have h0 : v (aeval T (pderiv i q)) ≠ 0 := v.ne_zero_iff.mpr (kernel_nonzero _ hi)
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr h0)).mp h2)

end valuation_height_bounds_3.derivations_and_power_series_independence
