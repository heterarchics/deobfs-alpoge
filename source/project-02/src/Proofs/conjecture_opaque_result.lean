import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem prop_b_implication_main : prop_b_implication := by
  intro ⟨hC, hA⟩ h_intro_78 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N hP
  have hd := hL.deg N hP.1
  have hg : 2 * (genus_2 Ω F : ℤ) ≤ (E N).degree_2 := by have := hP.2; rw [hd] at this; exact_mod_cast this
  refine ⟨by rw [threshold_count, hd]; exact_mod_cast hC.finrank_degree Ω F _ (by omega), fun ν U hI => ?_⟩
  have key : ∀ (b : ring_hom_data L t), ∀ a ∈ U, a ∈ bounded_element_submodule Ω (E N) ∧
      ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, b.1 (P.val (a * P.frame_K_of_other_place ^ E N P)) ≤ l N P b * ν b a := fun b a ha => by
    by_cases h0 : a = 0
    · refine ⟨h0 ▸ zero_mem _, fun P => ?_⟩
      rw [h0, zero_mul, ← map_zero (algebraMap Ω F), P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
      simp
    obtain ⟨c, c0, hc⟩ := exists_nonzero_elem_with_given_valuation (hI.1.1 b) ha h0
    obtain ⟨h1, h2⟩ := hL.val N hP.1 b (c⁻¹ • a) fun V hV => hI.2 b V hV _ (U.smul_mem _ ha) (by
      rw [nu_is_homogeneous (hI.1.1 b) _ ha, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    refine ⟨by simpa [c0] using (bounded_element_submodule Ω (E N)).smul_mem c h1, fun P => ?_⟩
    have e : a * P.frame_K_of_other_place ^ E N P = algebraMap Ω F c * (c⁻¹ • a * P.frame_K_of_other_place ^ E N P) := by
      rw [← mul_assoc, ← Algebra.smul_def, smul_inv_smul₀ c0]
    rw [e, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.zero_algebraMap hC.trivial_on_base c) (valuation_divisibility_coeff hC h1 P),
      P.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx, map_mul, hc, mul_comm]
    exact mul_le_mul' (h2 P) le_rfl
  obtain ⟨b₀, -⟩ := h_intro_78 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨fun a ha => (key b₀ a ha).1, fun b a ha => (key b a ha).2⟩

theorem conjecture_14_secondary_result : conjecture_14 := by
  intro ⟨hC, hA⟩ h_intro_78 h_intro_assumption_9 h_integrality_bounds h_gen_result L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ Λ p N ν U hG hI
  obtain ⟨E, l, hL⟩ := h_integrality_bounds L Ω K t x ht hx B hB F y hy
  have hD := h_gen_result L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨b₀, -⟩ := h_intro_78 L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨ν', U', e1, e2, h⟩ := h_intro_assumption_9 L Ω t ht Y F ι ν U p hI.1 fun φ hφ h0 => by
    by_contra hn
    obtain ⟨c, c0, hc⟩ := exists_nonzero_elem_with_given_valuation (hI.1.1 b₀) hφ hn
    have := hI.2 b₀ ⊤ (fun _ _ => ValuationSubring.mem_top _) _ (U.smul_mem c⁻¹ hφ) (by
      rw [nu_is_homogeneous (hI.1.1 b₀) _ hφ, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    have := (hG ⊤ over_top_valuation_subring _ this).1 fun i => by rw [map_smul, h0, smul_zero]
    exact hn (by simpa [c0] using this)
  have opaque_X_property_from_group_data : ∀ i, bounded_to_subring (line_chart F (N i)) (ν' i) (U' i) := fun i => ⟨(h i).1, fun b V hV a ha hn => by
    obtain ⟨φ, m1, double_poly_map, rfl, implication_chain_7⟩ := (h i).2.2 b a ha
    exact (hG V hV.over φ (hI.2 b V hV φ m1 (implication_chain_7 ▸ hn))).2 i double_poly_map⟩
  refine ⟨ν', U', e1, e2, fun i => ⟨opaque_X_property_from_group_data i, (h i).2.1⟩, fun hP => ?_⟩
  have le : ∀ i, (finrank Ω (U' i) : ℝ) ≤ threshold_count t y B (N i) := fun i => by
    have := hC.h_finite_dim_7 Ω F (E (N i))
    rw [← (hD _ (hP i)).1]
    exact_mod_cast Submodule.finrank_mono ((hD _ (hP i)).2 _ _ (opaque_X_property_from_group_data i)).1
  rw [e1]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => le i, fun e i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp e i (Finset.mem_univ i)⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
