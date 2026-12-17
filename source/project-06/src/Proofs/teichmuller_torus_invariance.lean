import Proofs.dense_subring_character

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem row_operation_preserves {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) : matrix_submodule_retraction (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w) := by
  let f : (A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] (A → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
    { toFun := fun v k => if k = l then (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have eval2_hom_from_base := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using eval2_hom_from_base
    · simpa [f, hk] using eval2_hom_from_base
  have row_at_label : (fun α k => (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_2, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_2, hk]
  unfold matrix_submodule_retraction
  rw [row_at_label]
  exact hw.map' f ker

private theorem torus_scalar_compat {p : ℕ} [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (h : exists_renaming_subgroup) (N : filtration_pair W.M) (D : ℕ)
    (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : witt_congruence_pair (units_to_order_iso (N.tor p D t) • x) y c) :
    witt_congruence_pair (units_to_order_iso ((filtration_pair.map (W.log_bound_invariant h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : finite_strict_complete_distance.preserves_length (W.act.hom h) := W.log_bound_invariant h
  change witt_congruence_pair (units_to_order_iso ((filtration_pair.map hk N).tor p D t) • map_field_element hk x) (map_field_element hk y) c
  rw [← filtration_pair.torus_map_commutes_with_homomorphism N hk, ← map_field_element_smul_units hk, preserved_under_map_module_map_teichmuller_2 hk]
  exact hxy

theorem character_sum_invariance_under_twist : character_sum_invariance := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨step_bound_transfer, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : finite_strict_complete_distance.preserves_length (W.act.hom h) := W.log_bound_invariant h
    show (filtration_pair.map hk N).good_matrix_predicate (ζ (fun α => loc_rename h (Z α)) a)
    rw [← hζ a]
    exact finite_strict_complete_distance.isometry_preserves_ternary_relation_iff _ (hk Unit) N.H_dominates_image (step_bound_transfer a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have indicator_weighted_sum_circuit_complexity_encoding := torus_scalar_compat W h N D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t) hD
    rw [hξ w a hw, hξ (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w) a (row_operation_preserves l t hw)] at indicator_weighted_sum_circuit_complexity_encoding
    exact indicator_weighted_sum_circuit_complexity_encoding

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
