module
public import Proofs.valuation_height_bound_2
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace special_inverse_set
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem ax_preliminary_lemma {γ μ k L n : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L] [Fintype n]
    [DecidableEq n] {c : γ → k} (hc : gen c = ⊤) (Z : μ → L)
    (morphism_evaluation_at_points : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range Z)) (algebraMap k L (c j)))
    {X : n → L} {B : Finset n} (hB : AlgebraicIndependent ℚ (Sum.elim Z fun t : B => X t))
    (R : n → MvPolynomial n k) (h_has_fderiv : ∀ l ∉ B, ∀ j ∉ insert l B, pderiv j (R l) = 0)
    (hR₀ : ∀ l ∉ B, aeval X (R l) = 0) (hR₁ : ∀ l ∉ B, aeval X (pderiv l (R l)) ≠ 0) (V : n → L)
    (hV : ∀ l ∉ B, ∑ j, aeval X (pderiv j (R l)) * V j = 0) (p : MvPolynomial n k) (hp : aeval X p = 0) :
    ∑ j, aeval X (pderiv j p) * V j = 0 := by
  classical
  obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (E := ℚ) (C := L) (K := L) hB
    (Sum.elim (fun _ => (0 : L)) fun t : B => V t)
  have analytic_const_impl : ∀ i, D (Z i) = 0 := fun i => by simpa using hD (Sum.inl i)
  have hDX : ∀ t ∈ B, D (X t) = V t := fun t ht => by simpa using hD (Sum.inr ⟨t, ht⟩)
  have hdc_2 : ∀ j, D (algebraMap k L (c j)) = 0 := fun j =>
    derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := Set.range Z) (by rintro _ ⟨i, rfl⟩; exact analytic_const_impl i) (morphism_evaluation_at_points j)
  have mul_ineq : ∀ f : k, D (algebraMap k L f) = 0 := by
    intro f
    have hf : f ∈ gen c := hc ▸ IntermediateField.mem_top
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D.compAlgebraMap k) (S := Set.range c)
      (by rintro _ ⟨j, rfl⟩; exact hdc_2 j) (x := f) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
  obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (E := ℚ) (C := k) (K := L) D mul_ineq
  have hv_le_x : ∀ j, v (X j) = V j := by
    intro l
    by_cases hl : l ∈ B
    · rw [boolean_component_weight, hDX l hl]
    have h1 := derivation_extension_and_kernel_structure.module_end_int_poly_commute v X (R l)
    rw [hR₀ l hl, map_zero] at h1
    have h0 : ∑ j, aeval X (pderiv j (R l)) * (v (X j) - V j) = 0 := by
      simp only [smul_eq_mul] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, hV l hl, sub_zero]
    rw [Finset.sum_eq_single l] at h0
    · exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hR₁ l hl))
    · intro j _ hjl
      by_cases hj : j ∈ B
      · rw [boolean_component_weight, hDX j hj, sub_self, mul_zero]
      · rw [h_has_fderiv l hl j (by simp [hjl, hj]), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have h := derivation_extension_and_kernel_structure.module_end_int_poly_commute v X p
  rw [hp, map_zero] at h
  simpa [hv_le_x, smul_eq_mul] using h.symm

end special_inverse_set
end valuation_height_bounds_4.derivation_height_main
