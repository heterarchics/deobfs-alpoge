module

public import Proofs.witt_vector_conditions
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.teichmuller_rep_linear_map
public import Proofs.matroid_filtration_valuation
public import Proofs.finitely_generated_submodule
public import Proofs.equivariant_matroid_action
public import Proofs.probabilistic_independence

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace finsupp_support_smul

theorem dependent_sum_preserves_relation {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (N : filtration_pair M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.good_matrix_predicate (u α)) : N.good_matrix_predicate (probabilistic_independence_bounds.span_of_finset_pairwise s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.good_matrix_predicate (u α)) → N.good_matrix_predicate ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.top_relation.mirror_smul_x N.top_relation.mirror_point_n 0
    | cons a l ih =>
      intro hl
      exact N.top_relation.between_add_closed (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem disjoint_support_single {p m : ℕ} (a c : ℕ) (i : ℕ) :
    diophantine_approximation_main_4 (Finsupp.single a 1) (span_scaled_element (single_finsupp_probabilistic_independence_bounds c : finsupp_zmod_p_pow p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => span_scaled_element (single_finsupp_probabilistic_independence_bounds c : finsupp_zmod_p_pow p m) i ⊓ level_set_submodule p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Dg : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
include ok

private theorem g_smul_identity {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.modular_filter_def (combined_subspace U) lam ι (span_scaled_element a i) = S.G (combined_subspace U) (m + 1) i (loc_action g (teichmuller_rep_eval ι a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 a i), S.constructed_object_at_coordinate_equals_G ok.pf ha hi, (S.G_satisfies_property ok.pf hi).eqv g _ (coordinate_of_element_is_polynomial ha)]

end finsupp_support_smul

open finsupp_support_smul in
theorem instance_witt_vector_fundamentals : finsupp_support_smul := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_aeval_eq_5 a
  refine dependent_sum_preserves_relation _ _ _ fun k _ => dependent_sum_preserves_relation _ _ _ fun j _ => (def_witt_vector_rep R h g (decode_node A l)).top_relation.mirror_smul_x ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (combined_subspace U) (m + 1) ((j : ℕ) + 1) (Z k) = finite_strict_complete_distance.lift_filter_from_submodule _ ((R.hφ.comp (W.log_bound_invariant h)) Unit)
      (R.X.act.to_module_map g (R.X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds (decode_node A k)) ((j : ℕ) + 1)))) := by
    rw [← h_aeval_eq_5 k, ← g_smul_identity S ok _ h (basis_vector_is_unit g _) hj, ← R.val _ (.inl (is_fg_module_map_teichmuller_3 _ _)),
      R.X.r_equivariance_under_sl2z g _ (.inl (is_fg_module_map_teichmuller_3 _ _)), g_fixes_shifted_a]
    rfl
  rw [e]
  refine (probabilistic_independence_bounds.preserves_relation_matroid_filtration_valuation_3 _ _).2 ((probabilistic_independence_bounds.preserves_relation_matroid_filtration_valuation_3 _ _).2 ?_)
  exact R.X.unnamed_witt_ring_over_predicate (.inl (is_fg_module_map_teichmuller_3 _ _)) (disjoint_support_single _ _ _)

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
