import Proofs.lattice_approximation_construction_2
import Proofs.zmod_gauss_sum_reduction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space sieve_projection_bounds

namespace lifted_expression_distance_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : modular_function_space W (j + 1)} {x' y' : modular_function_space W j}

omit [NeZero p] in
theorem lifted_bilinear_form_identity (θ : ℝ≥0) (y : modular_function_space W (j + 1)) (y' : modular_function_space W j) (E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))) :
    theta_weighted_combination θ y y' (span_scaled_element E₁ E₂ 6) E₂ = weighted_triple_map_definition θ fun v => y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold theta_weighted_combination
  congr 1
  funext v
  congr 2
  funext ω
  simp only [span_scaled_element]
  push_cast
  ring

theorem eqv_up_compat {z : modular_function_space W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (lift_map_is_injective (Nat.le_succ j))

theorem equivalence_of_lifted_sum (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂)) (v : ℤ) :
    stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E₁ E₂) (y (span_scaled_element E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  cond_set_closed_add ((hy.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE v)).1).mono (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) v))
    (((eqv_up_compat hy').holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1).mono (relation_right_projection _ _))

variable [W.IsDense]

theorem commutativity_of_lifted_sums (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (computable_pair_computable_function_closure_5_2 A₁ A₂)) (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (hi : Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) (computable_pair_computable_function_closure_5_2 E₁ E₂)) (v : ℤ) :
    (l • x (span_scaled_element A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (span_scaled_element E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ v) ⊞₂ y (span_scaled_element E₁ E₂ v)) := by
  obtain ⟨h_basis_ext_2, h_indep_bound, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA v)
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  refine indep_addition_commute iL (shift_preserves_independence_weighted_triple_approximation_2 hi v) ((hd.Z_equiv.1.phi_satisfies_property _ h_basis_ext_2).smul _) (cond_set_closed_smul (hd.Z_equiv.1.eqv.holds_operator_norm_indicator_properties h_basis_ext_2) _)
    ((hx'.phi_satisfies_property _ h_indep_bound).smul _) (cond_set_closed_smul (hx'.eqv.holds_operator_norm_indicator_properties h_indep_bound) _)
    ((hy.holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE v)).1).mono (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) v))
    (((eqv_up_compat hy').holds_operator_norm_indicator_properties (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1).mono (relation_right_projection _ _))

theorem scalar_mul_preserves_dist_bound (hp : 7 ≤ p) (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, uniform_random_variable (computable_pair_computable_function_closure_5_2 E E₂) → norm_from_origin (proj_onto_special_set (theta_weighted_combination θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (computable_pair_computable_function_closure_5_2 A₁ A₂)) (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (hi : Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) (computable_pair_computable_function_closure_5_2 E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ δ) :
    dist (σ • ((q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (span_scaled_element E₁ E₂ 6) E₂))
      ((q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (span_scaled_element E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  have split := hd.split A₁ A₂ (computable_pair_computable_function_closure_5_2 E₁ E₂) (fun v => y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => equivalence_of_lifted_sum hy hy' hE _
  have hπ' := hπ _ _ (combined_seq_pair_property hE 6)
  rw [lifted_bilinear_form_identity] at hπ' ⊢
  set u := (q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    weighted_triple_map_definition θ fun v => y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂
  set w := weighted_triple_map_definition θ fun v => (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂)
  have of_target : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have morphism_evaluation_at_points : Loc (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A₁ A₂) (computable_pair_computable_function_closure_5_2 E₁ E₂)) := hA.1.computable_pair_computable_function_closure_5_2 hE.1
  have fl : ∀ v : Fin 3, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A₁ A₂) (computable_pair_computable_function_closure_5_2 E₁ E₂))
      ((l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨h_basis_ext_2, h_indep_bound, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA (degree_triple v))
    refine cond_set_closed_add (cond_set_closed_add ?_ ?_) ((equivalence_of_lifted_sum hy hy' hE _).mono (relation_right_projection _ _))
    · exact ((cond_set_closed_smul (hd.Z_equiv.1.eqv.holds_operator_norm_indicator_properties h_basis_ext_2) _).mono (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) _)).mono
        (relation_left_projection _ _)
    · exact ((cond_set_closed_smul (hx'.eqv.holds_operator_norm_indicator_properties h_indep_bound) _).mono (relation_right_projection _ _)).mono (relation_left_projection _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (weighted_triple_group_displacement_bound hp morphism_evaluation_at_points fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [commutativity_of_lifted_sums hd hy hy' hA hE hi]
    exact hσ v
  have triangular_map := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at triangular_map
  linarith

theorem simplification_lifted_expression (hp : 7 ≤ p) (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : equivalence_via_theta_combination θ y y' y₄)
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (computable_pair_computable_function_closure_5_2 A₁ A₂)) (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (hi : Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) (computable_pair_computable_function_closure_5_2 E₁ E₂)) :
    proj_onto_config_range (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) ((q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (span_scaled_element E₁ E₂ 6) E₂) =
      q (span_scaled_element A₁ A₂ 6) ⊞₂ y₄ (span_scaled_element E₁ E₂ 6) := by
  obtain ⟨h_basis_ext_2, h_indep_bound, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA 6)
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  rw [hr.2 _ _ (combined_seq_pair_property hE 6)]
  refine conditional_convolution_collapse iL (shift_preserves_independence_weighted_triple_approximation_2 hi 6) (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) 6) (hd.Z_equiv.2.2.phi_satisfies_property _ h_basis_ext_2)
    (hd.Z_equiv.2.2.eqv.holds_operator_norm_indicator_properties h_basis_ext_2) ((hx'.phi_satisfies_property _ h_indep_bound).smul _) (cond_set_closed_smul (hx'.eqv.holds_operator_norm_indicator_properties h_indep_bound) _) ?_
  rw [lifted_bilinear_form_identity]
  exact weighted_triple_preserves_membership hp hE.1 (fun v => equivalence_of_lifted_sum hy hy' hE _) θ

theorem distance_bound_simplified (hp : 7 ≤ p) (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : equivalence_via_theta_combination θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, uniform_random_variable (computable_pair_computable_function_closure_5_2 E E₂) → norm_from_origin (proj_onto_special_set (theta_weighted_combination θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (computable_pair_computable_function_closure_5_2 A₁ A₂)) (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (hi : Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) (computable_pair_computable_function_closure_5_2 E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) {δ : ℝ}
    (keep : measurable_wrt (loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)))
    (h_tau_9 : measurable_wrt (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) (loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ δ) :
    dist (σ • (q (span_scaled_element A₁ A₂ 6) ⊞₂ y₄ (span_scaled_element E₁ E₂ 6))) (q (span_scaled_element A₁ A₂ 6) ⊞₂ y₄ (span_scaled_element E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← simplification_lifted_expression hp hd hy hy' hr hA hE hi]
  exact (projection_group_action_bound keep h_tau_9 _).trans (scalar_mul_preserves_dist_bound hp hd hy hy' ht hπ hA hE hi σ hσ)

end lifted_expression_distance_bounds

open lifted_expression_distance_bounds in
theorem interpolation_distance_bound_instance : lifted_expression_distance_bounds := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := exists_independent_surjective (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : product_finite_type => ())
  set E₁ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := exists_independent_surjective (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : uniform_random_variable (computable_pair_computable_function_closure_5_2 A₁ A₂) := hA
  replace hi : Indep (computable_pair_computable_function_closure_5_2 A₁ A₂) (computable_pair_computable_function_closure_5_2 E₁ E₂) := hi
  have hx := hd.Z_equiv.1
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  have hq := hd.Z_equiv.2.2
  have h_indep_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hA).2.1
  have h_indep_pair_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have h_basis_ext_2 : ∀ s, uniform_random_variable (span_scaled_element A₁ A₂ s) := fun s => (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA s)).1
  have h_proper_analytic_action : ∀ s, uniform_random_variable (span_scaled_element E₁ E₂ s) := fun s => (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE s)).1
  have fL : ∀ s, measurable_wrt (span_scaled_element A₁ A₂ s) (computable_pair_computable_function_closure_5_2 A₁ A₂) := shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _)
  have fL' : ∀ s, measurable_wrt (span_scaled_element E₁ E₂ s) (computable_pair_computable_function_closure_5_2 E₁ E₂) := shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _)
  have h_action_3 : ∀ s, uniform_random_variable (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ s) (span_scaled_element E₁ E₂ s)) := fun s => indep_pair_join_finite (h_basis_ext_2 s) (h_proper_analytic_action s) (hi.mono (fL s) (fL' s))
  have h_shifted_proper_analytic : ∀ s, uniform_random_variable (computable_pair_computable_function_closure_5_2 (span_scaled_element E₁ E₂ s) (span_scaled_element A₁ A₂ s)) := fun s =>
    indep_pair_join_finite (h_proper_analytic_action s) (h_basis_ext_2 s) (hi.symm.mono (fL' s) (fL s))
  have sum_problem_instance_parameters : uniform_random_variable (computable_pair_computable_function_closure_5_2 (lift_to_residue_field p j ∘ A₂) (lift_to_residue_field p j ∘ E₂)) := lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction (Nat.le_succ j) (Nat.le_succ j)
    (indep_pair_join_finite h_indep_bound h_indep_pair_bound (hi.mono (relation_right_projection _ _) (relation_right_projection _ _)))
  have u₂' : uniform_random_variable (computable_pair_computable_function_closure_5_2 (lift_to_residue_field p j ∘ E₂) (lift_to_residue_field p j ∘ A₂)) := lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction (Nat.le_succ j) (Nat.le_succ j)
    (indep_pair_join_finite h_indep_pair_bound h_indep_bound (hi.symm.mono (relation_right_projection _ _) (relation_right_projection _ _)))
  have val_eq_mod : ∀ z : modular_function_space W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (lift_to_residue_field p j ∘ A₂) ω + (lift_to_residue_field p j ∘ E₂) ω :=
    fun z => congrArg z (lift_reduction_interpolation.zmod_reduction_additive_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) _ _)
  have h_up_additivity : ∀ z : modular_function_space W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (lift_to_residue_field p j ∘ E₂) ω + (lift_to_residue_field p j ∘ A₂) ω :=
    fun z => congrArg z (lift_reduction_interpolation.zmod_reduction_additive_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, shift_property⟩ := exists_group_element_simultaneous_shift hA hi (relation_left_projection E₁ E₂) (relation_right_projection E₁ E₂)
    have stabilizer_fixed_points : ∀ s, loc_rename σ (span_scaled_element A₁ A₂ s) = fun ω => span_scaled_element A₁ A₂ s ω + span_scaled_element E₁ E₂ s ω := fun s => by
      rw [shift_commutes_with_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_2]
    have reindexed_span_scaled_additive : ∀ s, loc_rename σ (span_scaled_element E₁ E₂ s) = span_scaled_element E₁ E₂ s := fun s => stabilizer_preserves_dependent shift_property (fL' s)
    have stabilizer_fixes : loc_rename σ E₂ = E₂ := stabilizer_preserves_dependent shift_property (relation_right_projection _ _)
    have part : loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) =
        computable_pair_computable_function_closure_5_2 (fun ω => span_scaled_element A₁ A₂ 6 ω + span_scaled_element E₁ E₂ 6 ω) (span_scaled_element E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (stabilizer_fixed_points 6) ω) (congrFun (reindexed_span_scaled_additive 6) ω)
    have keep : measurable_wrt (loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have h_tau_9 : measurable_wrt (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) (loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ 2 * d := by
      intro v
      rw [smul_add_2, smul_add_2, smul_add_2, smul_comm σ l, smul_comm σ l, (eqv_up_compat hd.Z_equiv.2.1.eqv) σ _ h_indep_bound, hx.eqv σ _ (h_basis_ext_2 _),
        stabilizer_fixed_points, σ₂, (eqv_up_compat hy').holds_operator_norm_indicator_properties h_indep_pair_bound σ stabilizer_fixes, hy.holds_operator_norm_indicator_properties (h_proper_analytic_action _) σ (reindexed_span_scaled_additive _), val_eq_mod]
      exact (shift_isometry _ _ _ _).trans ((add_le_add (h₂ _ _ sum_problem_instance_parameters) (h₁ _ _ (h_action_3 _))).trans_eq (by ring))
    have main := distance_bound_simplified hp hd hy hy' hr ht hπ hA hE hi σ keep h_tau_9 hσ
    rw [smul_add_2, hq.eqv σ _ (h_basis_ext_2 6), stabilizer_fixed_points, hr.1.holds_operator_norm_indicator_properties (h_proper_analytic_action 6) σ (reindexed_span_scaled_additive 6)] at main
    exact approx_dist_criterion hq.eqv hr.1 (h_action_3 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_group_element_simultaneous_shift hE hi.symm (relation_left_projection A₁ A₂) (relation_right_projection A₁ A₂)
    have reindexed_span_scaled_additive : ∀ s, loc_rename σ (span_scaled_element E₁ E₂ s) = fun ω => span_scaled_element E₁ E₂ s ω + span_scaled_element A₁ A₂ s ω := fun s => by
      rw [shift_commutes_with_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_2]
    have stabilizer_fixed_points : ∀ s, loc_rename σ (span_scaled_element A₁ A₂ s) = span_scaled_element A₁ A₂ s := fun s => stabilizer_preserves_dependent σA (fL s)
    have h_reindexed_eq : loc_rename σ A₂ = A₂ := stabilizer_preserves_dependent σA (relation_right_projection _ _)
    have part : loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) =
        computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (fun ω => span_scaled_element E₁ E₂ 6 ω + span_scaled_element A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (stabilizer_fixed_points 6) ω) (congrFun (reindexed_span_scaled_additive 6) ω)
    have keep : measurable_wrt (loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have h_tau_9 : measurable_wrt (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) (loc_rename σ (computable_pair_computable_function_closure_5_2 (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [computable_pair_computable_function_closure_5_2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ 2 * d := by
      intro v
      rw [smul_add_2, smul_add_2, smul_add_2, smul_comm σ l, smul_comm σ l, (eqv_up_compat hd.Z_equiv.2.1.eqv).holds_operator_norm_indicator_properties h_indep_bound σ h_reindexed_eq,
        hx.eqv.holds_operator_norm_indicator_properties (h_basis_ext_2 _) σ (stabilizer_fixed_points _), (eqv_up_compat hy') σ _ h_indep_pair_bound, hy σ _ (h_proper_analytic_action _), σ₂, reindexed_span_scaled_additive, h_up_additivity]
      refine (shift_isometry _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [add2_comm (l • _), add2_comm (l • _)]
        exact h₂ _ _ u₂'
      · rw [add2_comm (l • _), add2_comm (l • _)]
        exact h₁ _ _ (h_shifted_proper_analytic _)
    have main := distance_bound_simplified hp hd hy hy' hr ht hπ hA hE hi σ keep h_tau_9 hσ
    rw [smul_add_2, hq.eqv.holds_operator_norm_indicator_properties (h_basis_ext_2 6) σ (stabilizer_fixed_points 6), hr.1 σ _ (h_proper_analytic_action 6), reindexed_span_scaled_additive, add2_comm (q _), add2_comm (q _)] at main
    exact approx_dist_criterion hr.1 hq.eqv (h_shifted_proper_analytic 6) (main.trans_eq (by ring))


end bounded_height_framework.E.lattice_approximation_construction
