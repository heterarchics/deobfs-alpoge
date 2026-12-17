import Proofs.witt_vector_frobenius_7

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

def hyp_one_meet_low : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) [W.IsDense] (D : dense_data_structure W)
    (S : zeta_function_structure D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ support_interval p → valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam →
    S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) l) =
        S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) ⊞₂ lam • probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m ι l} ∧
      probabilistic_independence_bounds.renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 {combined_selection p m ι l} (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (hyp (1 : transfer_structure_congruence p m) l))

def equivariance_property_witt_vector_fundamentals : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ)
    (ζ : greedy_basis_inductive W n)
  (ξ : morphism_family_type W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (l : A)
  (N : filtration_pair W.M) (h : exists_renaming_subgroup),
    uniform_random_variable (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => loc_rename h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (witt_vector_over_Zp p)) a, matrix_submodule_retraction w →
      h • ξ Z w a = ξ (fun α => loc_rename h (Z α)) w a) →
    tor_semi_invariance_property ζ ξ Z l N → tor_semi_invariance_property ζ ξ (fun α => loc_rename h (Z α)) l (filtration_pair.map (W.log_bound_invariant h) N)

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

private theorem matrix_transform_preserves_condition {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type}
    [DecidableEq A] (l : A)
    (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_submodule_retraction w) : matrix_submodule_retraction (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w) := by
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
  have prodLift_x : (fun α k => (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_3, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, teichmuller_column_update_algebraic_number_theory_minkowski_3, hk]
  unfold matrix_submodule_retraction
  rw [prodLift_x]
  exact hw.map' f ker

private theorem torus_action_compatibility {p : ℕ} [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (h : exists_renaming_subgroup)
    (N : filtration_pair W.M) (D : ℕ)
    (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : witt_congruence_pair (units_to_order_iso (N.tor p D t) • x) y c) :
    witt_congruence_pair (units_to_order_iso ((filtration_pair.map (W.log_bound_invariant h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : finite_strict_complete_distance.preserves_length (W.act.hom h) := W.log_bound_invariant h
  change witt_congruence_pair (units_to_order_iso ((filtration_pair.map hk N).tor p D t) • map_field_element hk x) (map_field_element hk y) c
  rw [← filtration_pair.torus_map_commutes_with_homomorphism N hk, ← map_field_element_smul_units hk, preserved_under_map_module_map_teichmuller_2 hk]
  exact hxy

theorem character_sum_invariance_under_twist : equivariance_property_witt_vector_fundamentals := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨step_bound_transfer, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : finite_strict_complete_distance.preserves_length (W.act.hom h) := W.log_bound_invariant h
    show (filtration_pair.map hk N).good_matrix_predicate (ζ (fun α => loc_rename h (Z α)) a)
    rw [← hζ a]
    exact finite_strict_complete_distance.isometry_preserves_ternary_relation_iff _ (hk Unit) N.H_dominates_image (step_bound_transfer a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have indicator_weighted_sum_circuit_complexity_encoding := torus_action_compatibility W h N D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_3 D t) hD
    rw [hξ w a hw, hξ (teichmuller_column_update_algebraic_number_theory_minkowski_3 l t w) a (matrix_transform_preserves_condition l t hw)] at indicator_weighted_sum_circuit_complexity_encoding
    exact indicator_weighted_sum_circuit_complexity_encoding

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

end

end
