module

public import Proofs.det_congruence_specialization
public import Proofs.teichmuller_lift_properties
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.asymptotic_relation_properties
public import Proofs.teichmuller_rep_linear_map
public import Proofs.weighted_sum_generators
public import Proofs.convex_cone_partial_sums
public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem matrix_entry_identity_witt_vector_fundamentals {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (α : σ) :
    witt_vector_finsupp_sum ((1 : Matrix σ σ (witt_vector_over_Zp p)) α) = finsupp_zmod_to_witt_vector_map (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : finsupp_zmod_p_pow p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold witt_vector_finsupp_sum finsupp_zmod_to_witt_vector_map
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, single_finsupp_probabilistic_independence_bounds, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem coerced_element_zeroth_component {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : finsupp_zmod_p_pow p m) 0 = 0 := by
  simp [decode_node]

private theorem coerced_element_property {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    is_initial_value (single_finsupp_probabilistic_independence_bounds (decode_node σ α) : finsupp_zmod_p_pow p m) :=
  unit_digit_implies_property (l := decode_node σ α) (by simp)

private theorem g_smul_identity {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {m : ℕ} (g : exists_renaming_subgroup) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.modular_filter_def (combined_subspace U) lam (Function.Embedding.refl ℕ) (span_scaled_element a i) =
      S.G (combined_subspace U) (m + 1) i (loc_action g (teichmuller_rep_eval (Function.Embedding.refl ℕ) a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 a i), S.constructed_object_at_coordinate_equals_G ok.pf ha hi, (S.G_satisfies_property ok.pf hi).eqv g _ (coordinate_of_element_is_polynomial ha)]

theorem main_result_2 : det_eq_specialization := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold build_multilinear_map_from_structure zeta_measure_structure.truncation_defect
  rw [probabilistic_independence_bounds.smul_finite_sum]
  refine probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions fun α _ => ?_
  rw [probabilistic_independence_bounds.smul_finite_sum]
  refine probabilistic_independence_bounds.finset_sum_congr_modular_pair_constructions fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, matrix_entry_identity_witt_vector_fundamentals m, R.Λ.int _ _ (coerced_element_zeroth_component m α) (coerced_element_property m α) hj,
    R.val _ (.inl (is_fg_module_map_teichmuller_3 _ _)), g_smul_identity S ok _ (coerced_element_property m α) hj, hC p m E hE α]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
