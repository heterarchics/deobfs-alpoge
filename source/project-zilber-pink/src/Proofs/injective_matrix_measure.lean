module
public import Proofs.submodule_step_truncation
public import Proofs.height_map_lower_bound
public import Proofs.linear_factor_splits

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_coloring_bounds
open submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem injective_matrix_preserves_sub_pow_measure {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (isomorphism_data_affine_map_intertwining : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (at_4 h.ω isomorphism_data_affine_map_intertwining).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.sub_module_closure_inductive U) :
    h.normalized_degree ((matroid_structure_entropy_decomposition_determinant_4.Sub.pow κ U).map (toF isomorphism_data_affine_map_intertwining)) = h.normalized_degree (matroid_structure_entropy_decomposition_determinant_4.Sub.pow κ U) := by
  classical
  have hO : Function.Injective isomorphism_data_affine_map_intertwining.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (at_4 h.ω isomorphism_data_affine_map_intertwining).mulVec x p = h.ω.repr (isomorphism_data_affine_map_intertwining.mulVec (fun i => ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, at_4, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i => ∑ c, (fun q : κ × h.D => h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have boolean_component_weight : (at_4 h.ω isomorphism_data_affine_map_intertwining).mulVec (fun q : κ × h.D => h.ω.repr (y q.1) q.2) =
        (at_4 h.ω isomorphism_data_affine_map_intertwining).mulVec (fun q : κ × h.D => h.ω.repr (z q.1) q.2) := by
      funext p
      rw [key, key, hsum, hsum, hyz]
    have hv' := hinj boolean_component_weight
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c => ?_)
    exact congrFun hv' (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := isomorphism_data_affine_map_intertwining.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = isomorphism_data_affine_map_intertwining.mulVec (fun i => w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp)
    rw [h1, h1] at hyz
    have := hO hyz
    funext j
    simpa using congrFun this (e.symm j)
  have differentiability_of_matrix_determinant : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact cons_le_sum_pairs (hG' (by rw [boolean_component_weight, Matrix.mulVec_zero]))
  have h_matrix_prop_3 : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    rw [show toF (𝔽 := L) G' = (algebraMap (𝓞 L) L).mapMatrix G' from rfl, ← hm]
    exact fun h0 => differentiability_of_matrix_determinant (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [h0, map_zero]))
  have hunit : IsUnit (toF (𝔽 := L) G').det := isUnit_iff_ne_zero.2 h_matrix_prop_3
  have h_rk_apply : toF (𝔽 := L) isomorphism_data_affine_map_intertwining = (toF (𝔽 := L) G').submatrix id e := by
    ext p i
    simp [G', toF]
  have hright : toF (𝔽 := L) isomorphism_data_affine_map_intertwining * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    rw [h_rk_apply, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hunit, Matrix.submatrix_id_id]
  have h_zero_locus_prop : (matroid_structure_entropy_decomposition_determinant_4.Sub.pow κ U).map (toF isomorphism_data_affine_map_intertwining) = matroid_structure_entropy_decomposition_determinant_4.Sub.pow κ' U := matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_eq_pow_of_right_inverse hright U
  rw [h_zero_locus_prop, ← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow, ← matrix_step_filtration_foundations.linear_product_factorization_valuations.div_rel_sum_to_pow,
    h.toExt.height_sup_additivity_supremum_rank_additivity _ fun _ => hU, h.toExt.height_sup_additivity_supremum_rank_additivity _ fun _ => hU]
  simp [Finset.sum_const, Finset.card_univ, hc]

end submodule_step_coloring_bounds
end additive_combinatorics_sieve.Field
