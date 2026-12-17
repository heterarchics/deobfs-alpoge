import Proofs.witt_vector_rep_conditions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework_2.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace finsupp_support_smul

theorem finsupp_single_mem_submodule {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (N : filtration_pair M) {σ : Type} (s : Finset σ) (u : σ → M.F)
    (hu : ∀ α ∈ s, N.good_matrix_predicate (u α)) : N.good_matrix_predicate (probabilistic_independence_bounds.box_finset_sum s u) := by
  have key : ∀ l : List σ, (∀ α ∈ l, N.good_matrix_predicate (u α)) → N.good_matrix_predicate ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => exact fun _ => by simpa using N.H_dominates_image.mirror_smul_x N.H_dominates_image.mirror_point_n 0
    | cons a l ih =>
      intro hl
      exact N.H_dominates_image.mirror_add (hl a (List.mem_cons_self ..)) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
  exact key _ fun α hα => hu α (Finset.mem_toList.1 hα)

theorem disjoint_support_single {p m : ℕ} (a c : ℕ) (i : ℕ) :
    diophantine_approximation_main_2 (Finsupp.single a 1) (linear_form_shift (single_finsupp_probabilistic_independence_bounds c : localization_at_prime_derivation_existence_localization p m) i) := by
  refine le_antisymm (le_trans (le_inf le_rfl ?_) (le_iSup (fun d => linear_form_shift (single_finsupp_probabilistic_independence_bounds c : localization_at_prime_derivation_existence_localization p m) i ⊓ level_set_submodule p m _ d)
    ((Finsupp.single a 1 : ℕ →₀ ℤ) c))) (iSup_le fun _ => inf_le_left)
  refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ ?_))
  exact Finsupp.single_mem_supported _ _ rfl

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Dg : dense_data_structure W} [W.IsDense] (S : graded_system Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : density_condition_good_points_density p (norm_tuple U) lam)
include ok

private theorem g_smul_identity {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.shifted_embedding_minus (norm_tuple U) lam ι (linear_form_shift a i) = S.G (norm_tuple U) (m + 1) i (loc_rename g (G_composition ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

end finsupp_support_smul

open finsupp_support_smul in
theorem instance_witt_vector_fundamentals : finsupp_support_smul := by
  intro p _ _ W _ D S U lam m _ _ ok R A _ _ Z h g l _ _ _ h_aeval_eq_15 a
  refine finsupp_single_mem_submodule _ _ _ fun k _ => finsupp_single_mem_submodule _ _ _ fun j _ => (complexity_bound_b R h g (decode_node A l)).H_dominates_image.mirror_smul_x ?_ _
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  have e : S.G (norm_tuple U) (m + 1) ((j : ℕ) + 1) (Z k) = finite_strict_complete_distance.cone_maps_to_cone _ ((R.hφ.comp (W.log_bound_invariant h)) Unit)
      (R.X.act.to_module_map g (R.X.ζ (linear_form_shift (single_finsupp_probabilistic_independence_bounds (decode_node A k)) ((j : ℕ) + 1)))) := by
    rw [← h_aeval_eq_15 k, ← g_smul_identity S ok _ h (unnamed_module_map_teichmuller g _) hj, ← R.val _ (.inl (component_is_fg _ _)),
      R.X.r_equivariance_under_sl2z g _ (.inl (component_is_fg _ _)), g_fixes_shifted_a]
    rfl
  rw [e]
  refine (probabilistic_independence_bounds.isometry_preserves_ternary_relation_iff _ _).2 ((probabilistic_independence_bounds.isometry_preserves_ternary_relation_iff _ _).2 ?_)
  exact R.X.single_index_compatible_with_zeta (.inl (component_is_fg _ _)) (disjoint_support_single _ _ _)

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
