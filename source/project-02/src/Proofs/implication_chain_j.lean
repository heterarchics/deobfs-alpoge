import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem implication_chain_j_holds : prop_imp_chain_j := by
  intro hC hSt hK main_implication_20 closed_under_d h_total_deg_zero adjoin_le_sup k F _ _ _ _ X hg Q h_delta_5 Δ hΔ
  have gen : ∀ (o : valuation_subring_data_reduced_basis_valuation k F) (m : ℤ) (i : ℕ), m ≤ 4 * genus_2 k F - 4 →
      ∀ s ∈ box (bounded_element_submodule k (.single o m)) (bounded_element_submodule k (.single o m)) ⊓ kernel_intersection_below_degree X.D i, s ≠ 0 → Δ.to_fin_conversion (Q.ι s) = i →
        Q.independent_pair_structure Δ 12 12 i := by
    intro o m i hm s hs hs0 add_order_eq_n P'
    rcases Q.nonempty_extension_existence_valuation_ideal_multiplicative_properties P' with ⟨P, hP⟩ | row_op_closed
    · obtain ⟨s', hs', kernel_nonzero, he⟩ :=
        h_total_deg_zero k F X hg Q (.single o m) i (by rw [witt_vector_single_valuation]; exact hm) s hs hs0 P' P hP
      obtain ⟨hKP, hnm, -⟩ := (hK k F X hg Q).1 P' P hP
      have h_delta_eq_2 : Δ ≠ P' := fun h => hnm (h ▸ hΔ.1)
      refine ⟨s', hs', kernel_nonzero, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg h_delta_eq_2,
        hKP, smul_eq_mul, neg_zero, add_zero]
      exact he
    · obtain ⟨-, h2, h3⟩ := adjoin_le_sup k F X hg Q h_delta_5 Δ hΔ o m i hm s hs hs0 P' row_op_closed
      have hK0 := ((hK k F X hg Q).2 P' row_op_closed).1
      by_cases h_delta_eq_2 : P' = Δ
      · obtain ⟨s', hs', kernel_nonzero, he⟩ := h2
        refine ⟨s', hs', kernel_nonzero, ?_⟩
        rw [h_delta_eq_2] at he hK0 ⊢
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0,
          smul_zero, zero_add, he, add_order_eq_n]
        ring
      · obtain ⟨s', hs', kernel_nonzero, he⟩ := h3 h_delta_eq_2
        refine ⟨s', hs', kernel_nonzero, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
          if_neg (Ne.symm h_delta_eq_2), hK0, smul_zero, neg_zero, add_zero, he]
  obtain ⟨o⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := by
    have := hC.infinitely_many_valuations_2 k F
    exact inferInstance
  have h_analyticity_param : Q.ι ((1 : F) ⊗ₜ[k] (1 : F)) = 1 := by
    rw [extension_frame_data.iota_tmul_eq, map_one, map_one, map_one, one_mul]
  have h1 : (1 : F) ∈ bounded_element_submodule k (.single o 0) := by
    rw [Finsupp.single_zero]
    simpa using algebraMap_zero_in_valuation hC.valuation_ring_membership hC.trivial_on_base (F := F) (1 : k)
  have hne1 : (1 : F) ⊗ₜ[k] (1 : F) ≠ 0 := fun h => by
    have := congrArg Q.ι h
    rw [h_analyticity_param, map_zero] at this
    exact one_ne_zero this
  refine ⟨gen o 0 0 (by omega) _ (Submodule.mem_inf.2 ⟨pure_tensor_in_box_submodule h1 h1, by rw [valuation_ge_zero_of_zero_poly]; trivial⟩) hne1
    (by rw [h_analyticity_param, Δ.height_one_valuation_one hC.valuation_log_index_multiplicative_height_valuation_decompositio]; rfl), fun j hj => ?_⟩
  obtain ⟨s, hs, hs0⟩ := hSt k F X j (.single o (4 * genus_2 k F - 4)) hj (by rw [witt_vector_single_valuation])
  have hinj := (main_implication_20 k F X hg Q).1
  have dual_alg_hom : Q.ι s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have h_homogeneous_in_set := ((closed_under_d k F X hg Q Δ hΔ j).1 s).1 (Submodule.mem_inf.1 hs).2
  have hj0 : (j : ℤ) ≤ Δ.to_fin_conversion (Q.ι s) := (Δ.iff_le_valuation dual_alg_hom).1 h_homogeneous_in_set
  obtain ⟨⟨h0, reduction_coordinate_height_dichotomy⟩, -, -⟩ := adjoin_le_sup k F X hg Q h_delta_5 Δ hΔ o (4 * genus_2 k F - 4) j le_rfl s hs hs0 Δ hΔ.1
  have sieve_bound : ((Δ.to_fin_conversion (Q.ι s)).toNat : ℤ) = Δ.to_fin_conversion (Q.ι s) := Int.toNat_of_nonneg h0
  refine ⟨(Δ.to_fin_conversion (Q.ι s)).toNat, by omega, by omega, gen o _ _ le_rfl s
    (Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hs).1, ((closed_under_d k F X hg Q Δ hΔ _).1 s).2 (Or.inr sieve_bound.le)⟩) hs0
    sieve_bound.symm⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
