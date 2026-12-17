import Proofs.dense_subring_character

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem row_operation_preserves {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (positive_valuation_set p)ˣ) {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_factorization_of_submodule w) : matrix_factorization_of_submodule (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w) := by
  let f : (A → positive_valuation_set p) →ₗ[positive_valuation_set p] (A → positive_valuation_set p) :=
    { toFun := fun v k => if k = l then (t : positive_valuation_set p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have eval_poly_mv_at := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using eval_poly_mv_at
    · simpa [f, hk] using eval_poly_mv_at
  have row_at_label : (fun α k => (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_2, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_2, hk]
  unfold matrix_factorization_of_submodule
  rw [row_at_label]
  exact hw.map' f ker

private theorem torus_scalar_compat {p : ℕ} [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (h : exists_renaming_subgroup) (N : filtration_pair W.M) (D : ℕ)
    (t : (positive_valuation_set p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : witt_congruence_pair (units_to_order_iso_sub (N.tor p D t) • x) y c) :
    witt_congruence_pair (units_to_order_iso_sub ((filtration_pair.map (W.log_bound_invariant h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : finite_strict_complete_distance.preserves_length (W.act.hom h) := W.log_bound_invariant h
  change witt_congruence_pair (units_to_order_iso_sub ((filtration_pair.map hk N).tor p D t) • transported_element hk x) (transported_element hk y) c
  rw [← filtration_pair.tor_map_naturality N hk, ← map_field_element_smul_units hk, transported_distance_eq hk]
  exact hxy

theorem character_sum_invariance_under_twist : character_sum_invariance := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨transitive_via, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : finite_strict_complete_distance.preserves_length (W.act.hom h) := W.log_bound_invariant h
    show (filtration_pair.map hk N).good_matrix_predicate (ζ (fun α => loc_action h (Z α)) a)
    rw [← hζ a]
    exact finite_strict_complete_distance.preserves_relation_matroid_filtration_valuation_3 _ (hk Unit) N.weight_inverse_exists (transitive_via a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have exists_structure_with_range_property := torus_scalar_compat W h N D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D t) hD
    rw [hξ w a hw, hξ (teichmuller_column_update_algebraic_number_theory_minkowski_2 l t w) a (row_operation_preserves l t hw)] at exists_structure_with_range_property
    exact exists_structure_with_range_property

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
