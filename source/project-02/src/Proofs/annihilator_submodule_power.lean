import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module

namespace annihilator_submodule_power

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem ideal_product_le_sum (hL : conjecture_bundle_reduced_basis_valuation) (A B : divisor_data k F) : bounded_element_submodule k A * bounded_element_submodule k B ≤ bounded_element_submodule k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  rw [hL.valuation_ring_membership k F] at hf hg ⊢
  intro P
  have h := P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (hf P) (hg P)
  exact P.val_mono_valuation_algebraic_properties_3 (by simp only [Finsupp.add_apply]; omega) h

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem submodule_npow_eq_monoid_npow (M : Submodule k F) (n : ℕ) : M ^ n = @NPow.npow (Submodule k F) Monoid.toNPow n M := by
  induction n with
  | zero => rw [Submodule.pow_zero]; exact (pow_zero M).symm
  | succ n ih => rw [Submodule.pow_succ, ih]; exact (pow_succ M n).symm

theorem ideal_power_le_smul (hL : conjecture_bundle_reduced_basis_valuation) (A : divisor_data k F) (n : ℕ) :
    @NPow.npow (Submodule k F) Monoid.toNPow n (bounded_element_submodule k A) ≤ bounded_element_submodule k (n • A) := by
  rw [← submodule_npow_eq_monoid_npow]
  induction n with
  | zero =>
    rw [Submodule.pow_zero, zero_smul, Submodule.one_le]
    simpa using algebraMap_zero_in_valuation (k := k) (F := F) hL.valuation_ring_membership hL.trivial_on_base 1
  | succ n ih =>
    rw [Submodule.pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (ideal_product_le_sum hL _ _)

theorem finite_module_of_submodule_product (hL : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (U U₁ : Submodule k F) (hU : U ≤ X.R 2 0)
    (h₁ : U₁ ≤ U) : Module.Finite k (U₁ ^ 95 * U ^ 5 : Submodule k F) := by
  have hA : U ≤ bounded_element_submodule k ((2 : ℤ) • X.K + 0) := hU
  have hle : U₁ ^ 95 * U ^ 5 ≤ bounded_element_submodule k (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0)) :=
    (mul_le_mul' ((pow_le_pow_left' (h₁.trans hA) 95).trans (ideal_power_le_smul hL _ 95))
      ((pow_le_pow_left' hA 5).trans (ideal_power_le_smul hL _ 5))).trans (ideal_product_le_sum hL _ _)
  have := hL.h_finite_dim_7 k F (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0))
  exact Submodule.finiteDimensional_of_le hle

end annihilator_submodule_power

open annihilator_submodule_power in
theorem pair_implication_main : rational_pair_aeval := by
  intro hL h_fiber_count h_intro_114 h_extra_param k F _ _ _ _ X U U₁ c E hU h₁ hdim hg h_generic h2 hlo hhi
  obtain ⟨s, hs, s', hs', Γ, hs0, place_pos, hcard, hΓ⟩ := h_fiber_count k F U₁ E X.K h_generic h2
  obtain ⟨W, h_witness_90, h_finite_subset, h_last_obtain_4, h_poly_eval_in_a⟩ := h_intro_114 k F X U c Γ hU hdim hg (by omega)
    fun P hP => (hΓ P hP).1
  have hT := h_extra_param k F s s' Γ W 95 hs0 place_pos (fun P hP => (hΓ P hP).2) h_finite_subset h_poly_eval_in_a
  have h_deformation : Submodule.span k {s, s'} ≤ U₁ := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hs
    · exact hs'
  have hle : (Submodule.span k {s, s'} ^ 95 * W : Submodule k F) ≤ U₁ ^ 95 * U ^ 5 :=
    mul_le_mul' (pow_le_pow_left' h_deformation 95) h_witness_90
  have := finite_module_of_submodule_product hL X U U₁ hU h₁
  have e := submodule_npow_eq_monoid_npow (Submodule.span k {s, s'}) 95
  replace hT := e ▸ hT
  have key : (95 + 1) * finrank k W ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) :=
    le_trans hT (Submodule.finrank_mono hle)
  generalize finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) = b at key ⊢
  generalize finrank k W = a at key h_last_obtain_4
  omega

end bounded_height_framework.reduced_basis_valuation.Pair
