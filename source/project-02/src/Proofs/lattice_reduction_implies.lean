import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem lattice_reduction_implies_single_element_mapping : prop_imp_chain_g := by
  intro hC hD k F _ _ _ _ X hg Q o y d a a' A hS hB m m' s hs
  set E : divisor_data k F := .single o m + .single y m' with h_e_def_2
  set E' : divisor_data k F := .single o (m + 1) + .single y (m' + 2) with term_jrfvav
  have h_idempotent : ∀ P, E' P = E P + (if o = P then 1 else 0) + (if y = P then 2 else 0) := by
    intro P
    simp only [h_e_def_2, term_jrfvav, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  have hif : ∀ P, (0 : ℤ) ≤ if o = P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have h_nonneg_conditional : ∀ P, (0 : ℤ) ≤ if y = P then 2 else 0 := fun P => by split_ifs <;> norm_num
  have hmono : bounded_element_submodule k E ≤ bounded_element_submodule k E' := frame_rank_monotone hC.valuation_ring_membership (Finsupp.le_def.2 fun P => by
    have := h_idempotent P; have := hif P; have := h_nonneg_conditional P; omega)
  have homogeneous_poly_deriv_at_zero : ∀ u ∈ bounded_element_submodule k E, a u ∈ bounded_element_submodule k E' := by
    intro u hu
    rw [hC.valuation_ring_membership] at hu ⊢
    intro P
    have hz := P.valuation_uniformizer_val hC.h_val_surjective
    obtain ⟨h1, h2, -⟩ := (hD k F X P P.frame_K_of_other_place hz).1 d a hS.1
    have h_conjugation := h_idempotent P
    by_cases h_deriv_approx : P = y
    · have hay : P.upper_tail_sup (-1) (a P.frame_K_of_other_place) := by
        rw [h_deriv_approx]; exact Or.inr (by rw [hS.2.1])
      have hg1 := h1 (-1) (by norm_num) hay _ u (hu P)
      rw [if_pos h_deriv_approx.symm] at h_conjugation
      have := hif P
      exact P.val_mono_valuation_algebraic_properties_3 (by omega) hg1
    · have h_y_exists_8 : y ≠ P := fun h => h_deriv_approx h.symm
      have ha0 : P.upper_tail_sup 0 (a P.frame_K_of_other_place) := hS.2.2 P h_deriv_approx
      rw [if_neg h_y_exists_8] at h_conjugation
      by_cases h_proj_orth : o = P
      · have := h1 0 (by norm_num) ha0 _ u (hu P)
        rw [if_pos h_proj_orth] at h_conjugation
        exact P.val_mono_valuation_algebraic_properties_3 (by omega) this
      · have h_e_eq_zero : E P = 0 := by simp [h_e_def_2, h_proj_orth, h_y_exists_8]
        rw [if_neg h_proj_orth, h_e_eq_zero] at h_conjugation
        have hu0 := hu P
        rw [h_e_eq_zero, neg_zero] at hu0
        rw [h_conjugation, add_zero, add_zero, neg_zero]
        exact h2 ha0 u hu0
  refine box_submodule_induction (p := fun s => ∃ s' ∈ box (bounded_element_submodule k E') (bounded_element_submodule k E'), Q.ι s' = A (Q.ι s)) ?_ ?_ hs
  · intro u hu q hq
    refine ⟨a u ⊗ₜ[k] q + u ⊗ₜ[k] a q,
      Submodule.add_mem _ (pure_tensor_in_box_submodule (homogeneous_poly_deriv_at_zero u hu) (hmono hq)) (pure_tensor_in_box_submodule (hmono hu) (homogeneous_poly_deriv_at_zero q hq)), ?_⟩
    rw [map_add, extension_frame_data.iota_tmul_eq, extension_frame_data.iota_tmul_eq, extension_frame_data.iota_tmul_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hB.1, hB.2.1, hB.2.2]
    ring
  · rintro s t ⟨s', hs', e1⟩ ⟨t', ht', e2⟩
    exact ⟨s' + t', Submodule.add_mem _ hs' ht', by rw [map_add, map_add, map_add, e1, e2]⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
