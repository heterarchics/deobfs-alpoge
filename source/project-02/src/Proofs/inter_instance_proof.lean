import Proofs.integral_value_algebra

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem inter_instance : inter_implication_l := by
  intro k hF hA hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n Y
  have hC := k.def_X
  induction Y using Finset.induction_on with
  | empty => simp
  | insert y Y hy ih =>
  obtain ⟨f1, -, -, pair_four_eq_and, -, G_property_6⟩ := (hF L Ω F t ht ι s hs0).1 y
  rw [Finset.sum_insert hy, Finset.sum_insert hy, add_comm (Finsupp.single y 1), ← sub_sub]
  have hE : (n • neg_low_s Ω s - ∑ y ∈ Y, Finsupp.single y 1 : divisor_data Ω F) y = -(n * low s y) := by
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero (s := Y) fun y' h => Finsupp.single_eq_of_ne (a := y') (a' := y)
      (by rintro rfl; exact hy h)]
    simp [f1]
  have hle : bounded_element_submodule Ω (n • neg_low_s Ω s - ∑ y ∈ Y, Finsupp.single y 1 : divisor_data Ω F) ≤ bounded_element_submodule Ω (n • neg_low_s Ω s) :=
    frame_rank_monotone hC.valuation_ring_membership (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
  generalize (n • neg_low_s Ω s - ∑ y ∈ Y, Finsupp.single y 1 : divisor_data Ω F) = E at *
  have hp := zpow_ne_zero (n * low s y) (y.valuation_uniformizer_is_nonzero hC.h_val_surjective)
  have ho : ∀ j φ, y.upper_tail_sup j (φ / y.frame_K_of_other_place ^ (n * low s y)) ↔ y.upper_tail_sup (j - E y) φ := fun j φ => by
    rcases eq_or_ne φ 0 with rfl | h
    · simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    rw [y.iff_le_valuation h, y.iff_le_valuation (div_ne_zero h hp), y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio h hp,
      y.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (y.valuation_uniformizer_is_nonzero hC.h_val_surjective), y.valuation_uniformizer_val hC.h_val_surjective, hE]
    omega
  have hr : ∀ φ ∈ bounded_element_submodule Ω E, y.upper_tail_sup 0 (φ / y.frame_K_of_other_place ^ (n * low s y)) := fun φ h =>
    (ho 0 φ).2 (by simpa using (hC.valuation_ring_membership Ω F _ _).1 h y)
  let μ₀ : bounded_element_submodule Ω E →ₗ[Ω] Ω :=
    { toFun := fun φ => y.val (φ / y.frame_K_of_other_place ^ (n * low s y))
      map_add' := fun a a' => by
        rw [Submodule.coe_add, add_div, y.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hr _ a.2) (hr _ a'.2)]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, smul_div_assoc, y.smul_fst_commutes hC c (hr _ a.2)]
        rfl }
  obtain ⟨μ, hμ⟩ := μ₀.exists_extend
  have hμ' : ∀ φ ∈ bounded_element_submodule Ω E, μ φ = y.val (φ / y.frame_K_of_other_place ^ (n * low s y)) := fun φ h => LinearMap.congr_fun hμ ⟨φ, h⟩
  have hk : bounded_element_submodule Ω E ⊓ LinearMap.ker μ = bounded_element_submodule Ω (E - Finsupp.single y 1) := by
    ext φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hμ' φ h1, y.val_eq_zero_iff_nonunit hC (hr φ h1), ho] at h2
      refine (hC.valuation_ring_membership Ω F _ _).2 fun x => ?_
      rcases eq_or_ne x y with rfl | h
      · simpa using h2
      · simpa [h] using (hC.valuation_ring_membership Ω F _ _).1 h1 x
    · intro h
      have h1 := frame_rank_monotone hC.valuation_ring_membership (sub_le_self E (b := Finsupp.single y 1) (by simp)) h
      rw [hμ' φ h1, y.val_eq_zero_iff_nonunit hC (hr φ h1), ho]
      exact ⟨h1, by simpa using (hC.valuation_ring_membership Ω F _ _).1 h y⟩
  rw [← hk]
  by_cases h : ∃ v ∈ bounded_element_submodule Ω E, μ v ≠ 0
  · have hm := (integral_of_log_derivative_bound hF ht hs0 y).has_integral_value_smul (k.local_existence_main ht) (-n)
    have e : (fun b : ring_hom_data L t => neg_log (center_subring s y b.1 ^ n)⁻¹) = fun b => -n * neg_log (center_subring s y b.1) :=
      funext fun b => by rw [valuation_inv_reduced_basis_valuation, log_pow_nonneg, neg_mul]
    have := ((k.h_covering_linear_sub L Ω t ht F _ _ μ (fun b => (center_subring s y b.1 ^ n)⁻¹)
      ((k.combined_axioms.degree L Ω t ht F F F).sub _ _ _ (hN L Ω F t ht ι s hs0 n) hle) h
      fun b => inv_ne_zero (pow_ne_zero n (pair_four_eq_and b))).2 (e ▸ hm.1)).1 fun b v frame_derivative_formula => by
        rw [hμ' v frame_derivative_formula, mul_inv_le_iff₀ (pos_iff_ne_zero.2 (pow_ne_zero n (pair_four_eq_and b)))]
        exact (((hA L Ω F t ht ι s hs0 b).2 n).2 v (hle frame_derivative_formula)).2.1 y
    rw [e, hm.2] at this
    linarith
  · rw [inf_eq_left.2 fun v frame_derivative_formula => by_contra fun h' => h ⟨v, frame_derivative_formula, h'⟩]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) G_property_6
    linarith

end bounded_height_framework.scheme_height_bounds.Inter
