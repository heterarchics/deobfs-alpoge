import Proofs.lattice_approximation_ladder
import Proofs.zmod_gauss_sum_reduction

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space sieve_projection_bounds

namespace distance_bound_via_extension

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

theorem eqv_up_compat {z : modular_function_space W j} (hz : Eqv z) : Eqv (z.up (j + 1)) :=
  hz.comp (lift_map_is_injective (Nat.le_succ j))

theorem equiv_addition_lift (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (v : ℤ) :
    stabilizer_of_fixed_point (shifted_pair E₁ E₂) (y (span_scaled_element E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  cond_set_closed_add ((hy.flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE v)).1).mono
      (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) v))
    (((eqv_up_compat hy').flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1).mono (relation_right_projection _ _))

variable [W.IsDense]

theorem commutativity_of_lifted_sums (hd : triple_approximation_condition l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (shifted_pair A₁ A₂)) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (hi : Indep (shifted_pair A₁ A₂) (shifted_pair E₁ E₂)) (v : ℤ) :
    (l • x (span_scaled_element A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (span_scaled_element E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (span_scaled_element A₁ A₂ v) ⊞₂ y (span_scaled_element E₁ E₂ v)) := by
  obtain ⟨h_basis_ext_2, h_indep_bound_2, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA v)
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  refine indep_addition_commute iL (shift_preserves_independence_weighted_triple_approximation_2 hi v) ((hd.Z_equiv.1.top_and_satisfy _ h_basis_ext_2).smul _) (cond_set_closed_smul (hd.Z_equiv.1.eqv.flat_implies h_basis_ext_2) _)
    ((hx'.top_and_satisfy _ h_indep_bound_2).smul _) (cond_set_closed_smul (hx'.eqv.flat_implies h_indep_bound_2) _)
    ((hy.flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE v)).1).mono (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) v))
    (((eqv_up_compat hy').flat_implies (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1).mono (relation_right_projection _ _))

theorem dist_bound_main (hp : 7 ≤ p) (hd : triple_approximation_condition l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (ht : 0 ≤ t)
    (hπ : ∀ E E₂, uniform_random_variable (shifted_pair E E₂) → norm_from_origin (proj_onto_special_set (theta_weighted_combination θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (shifted_pair A₁ A₂)) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (hi : Indep (shifted_pair A₁ A₂) (shifted_pair E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ δ) :
    dist (σ • ((q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (span_scaled_element E₁ E₂ 6) E₂))
      ((q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (span_scaled_element E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  have split := hd.split A₁ A₂ (shifted_pair E₁ E₂) (fun v => y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => equiv_addition_lift hy hy' hE _
  have hπ' := hπ _ _ (combined_seq_pair_property hE 6)
  rw [lifted_bilinear_form_identity] at hπ' ⊢
  set u := (q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    weighted_triple_map_definition θ fun v => y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂
  set w := weighted_triple_map_definition θ fun v => (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
      (y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂)
  have of_target : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have morphism_evaluation_at_points : Loc (shifted_pair (shifted_pair A₁ A₂) (shifted_pair E₁ E₂)) := hA.1.shifted_pair hE.1
  have fl : ∀ v : Fin 3, stabilizer_of_fixed_point (shifted_pair (shifted_pair A₁ A₂) (shifted_pair E₁ E₂))
      ((l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
          (y (span_scaled_element E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨h_basis_ext_2, h_indep_bound_2, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA (degree_triple v))
    refine cond_set_closed_add (cond_set_closed_add ?_ ?_) ((equiv_addition_lift hy hy' hE _).mono (relation_right_projection _ _))
    · exact ((cond_set_closed_smul (hd.Z_equiv.1.eqv.flat_implies h_basis_ext_2) _).mono
          (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) _)).mono
        (relation_left_projection _ _)
    · exact ((cond_set_closed_smul (hx'.eqv.flat_implies h_indep_bound_2) _).mono (relation_right_projection _ _)).mono (relation_left_projection _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (weighted_triple_group_displacement_bound hp morphism_evaluation_at_points fl θ σ).trans
        ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [commutativity_of_lifted_sums hd hy hy' hA hE hi]
    exact hσ v
  have triangular_map := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at triangular_map
  linarith

theorem equiv_simplification (hp : 7 ≤ p) (hd : triple_approximation_condition l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : equivalence_via_theta_combination θ y y' y₄)
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (shifted_pair A₁ A₂)) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (hi : Indep (shifted_pair A₁ A₂) (shifted_pair E₁ E₂)) :
    proj_onto_config_range (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))
                           ((q (span_scaled_element A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (span_scaled_element E₁ E₂ 6) E₂) =
      q (span_scaled_element A₁ A₂ 6) ⊞₂ y₄ (span_scaled_element E₁ E₂ 6) := by
  obtain ⟨h_basis_ext_2, h_indep_bound_2, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA 6)
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  rw [hr.2 _ _ (combined_seq_pair_property hE 6)]
  refine conditional_convolution_collapse iL (shift_preserves_independence_weighted_triple_approximation_2 hi 6) (shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) 6)
      (hd.Z_equiv.2.2.top_and_satisfy _ h_basis_ext_2)
    (hd.Z_equiv.2.2.eqv.flat_implies h_basis_ext_2) ((hx'.top_and_satisfy _ h_indep_bound_2).smul _) (cond_set_closed_smul (hx'.eqv.flat_implies h_indep_bound_2) _) ?_
  rw [lifted_bilinear_form_identity]
  exact weighted_triple_preserves_membership hp hE.1 (fun v => equiv_addition_lift hy hy' hE _) θ

theorem dist_bound_simplified_lifted_expression_distance_bounds (hp : 7 ≤ p) (hd : triple_approximation_condition l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : equivalence_via_theta_combination θ y y' y₄) (ht : 0 ≤ t)
    (hπ : ∀ E E₂, uniform_random_variable (shifted_pair E E₂) → norm_from_origin (proj_onto_special_set (theta_weighted_combination θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hA : uniform_random_variable (shifted_pair A₁ A₂)) (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (hi : Indep (shifted_pair A₁ A₂) (shifted_pair E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) {δ : ℝ}
    (keep : measurable_wrt (loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)))
    (h_tau_4 : measurable_wrt (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) (loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ δ) :
    dist (σ • (q (span_scaled_element A₁ A₂ 6) ⊞₂ y₄ (span_scaled_element E₁ E₂ 6))) (q (span_scaled_element A₁ A₂ 6) ⊞₂ y₄ (span_scaled_element E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← equiv_simplification hp hd hy hy' hr hA hE hi]
  exact (projection_group_action_bound keep h_tau_4 _).trans (dist_bound_main hp hd hy hy' ht hπ hA hE hi σ hσ)

end distance_bound_via_extension

open distance_bound_via_extension in
theorem equiv_namespace_assembly : distance_bound_via_extension := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := exists_independent_surjective (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
      (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : product_finite_type => ())
  set E₁ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : uniform_random_variable (shifted_pair E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := exists_independent_surjective (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : product_finite_type → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : uniform_random_variable (shifted_pair A₁ A₂) := hA
  replace hi : Indep (shifted_pair A₁ A₂) (shifted_pair E₁ E₂) := hi
  have hx := hd.Z_equiv.1
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) hd.Z_equiv.2.1
  have hq := hd.Z_equiv.2.2
  have h_indep_bound_2 := (indep_pair_iff_probabilistic_independence_bounds_2.1 hA).2.1
  have h_indep_pair_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have h_basis_ext_2 : ∀ s, uniform_random_variable (span_scaled_element A₁ A₂ s) := fun s => (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hA s)).1
  have h_proper_analytic_action : ∀ s, uniform_random_variable (span_scaled_element E₁ E₂ s) := fun s => (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property hE s)).1
  have fL : ∀ s, measurable_wrt (span_scaled_element A₁ A₂ s) (shifted_pair A₁ A₂) := shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _)
  have fL' : ∀ s, measurable_wrt (span_scaled_element E₁ E₂ s) (shifted_pair E₁ E₂) := shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _)
  have h_action : ∀ s, uniform_random_variable (shifted_pair (span_scaled_element A₁ A₂ s) (span_scaled_element E₁ E₂ s)) :=
      fun s => indep_pair_join_finite (h_basis_ext_2 s) (h_proper_analytic_action s) (hi.mono (fL s) (fL' s))
  have h_shifted_proper_analytic : ∀ s, uniform_random_variable (shifted_pair (span_scaled_element E₁ E₂ s) (span_scaled_element A₁ A₂ s)) := fun s =>
    indep_pair_join_finite (h_proper_analytic_action s) (h_basis_ext_2 s) (hi.symm.mono (fL' s) (fL s))
  have sum_problem_instance_parameters : uniform_random_variable (shifted_pair (subgroup_map p j ∘ A₂) (subgroup_map p j ∘ E₂)) :=
      lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction (Nat.le_succ j) (Nat.le_succ j)
    (indep_pair_join_finite h_indep_bound_2 h_indep_pair_bound (hi.mono (relation_right_projection _ _) (relation_right_projection _ _)))
  have u₂' : uniform_random_variable (shifted_pair (subgroup_map p j ∘ E₂) (subgroup_map p j ∘ A₂)) :=
      lift_reduction_interpolation.pairwise_exponential_sum_preserved_under_reduction (Nat.le_succ j) (Nat.le_succ j)
    (indep_pair_join_finite h_indep_pair_bound h_indep_bound_2 (hi.symm.mono (relation_right_projection _ _) (relation_right_projection _ _)))
  have val_eq_mod : ∀ z : modular_function_space W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω =>
      (subgroup_map p j ∘ A₂) ω + (subgroup_map p j ∘ E₂) ω :=
    fun z => congrArg z (lift_reduction_interpolation.zmod_reduction_additive_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) _ _)
  have h_up_additivity : ∀ z : modular_function_space W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω =>
      (subgroup_map p j ∘ E₂) ω + (subgroup_map p j ∘ A₂) ω :=
    fun z => congrArg z (lift_reduction_interpolation.zmod_reduction_additive_lift_interpolation_and_zmod_reduction_2 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, shift_property⟩ := exists_group_element_simultaneous_shift hA hi (relation_left_projection E₁ E₂) (relation_right_projection E₁ E₂)
    have stabilizer_fixed_points : ∀ s, loc_rename σ (span_scaled_element A₁ A₂ s) = fun ω => span_scaled_element A₁ A₂ s ω + span_scaled_element E₁ E₂ s ω := fun s => by
      rw [shift_commutes_with_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_2]
    have reindexed_span_scaled_additive : ∀ s, loc_rename σ (span_scaled_element E₁ E₂ s) = span_scaled_element E₁ E₂ s := fun s => stabilizer_preserves_dependent shift_property (fL' s)
    have stabilizer_fixes : loc_rename σ E₂ = E₂ := stabilizer_preserves_dependent shift_property (relation_right_projection _ _)
    have part : loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) =
        shifted_pair (fun ω => span_scaled_element A₁ A₂ 6 ω + span_scaled_element E₁ E₂ 6 ω) (span_scaled_element E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (stabilizer_fixed_points 6) ω) (congrFun (reindexed_span_scaled_additive 6) ω)
    have keep : measurable_wrt (loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)))
        (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have h_tau_4 : measurable_wrt (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))
        (loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ 2 * d := by
      intro v
      rw [smul_add_2, smul_add_2, smul_add_2, smul_comm σ l, smul_comm σ l, (eqv_up_compat hd.Z_equiv.2.1.eqv) σ _ h_indep_bound_2,
          hx.eqv σ _ (h_basis_ext_2 _),
        stabilizer_fixed_points, σ₂, (eqv_up_compat hy').flat_implies h_indep_pair_bound σ stabilizer_fixes, hy.flat_implies (h_proper_analytic_action _) σ (reindexed_span_scaled_additive _), val_eq_mod]
      exact (shift_isometry _ _ _ _).trans ((add_le_add (h₂ _ _ sum_problem_instance_parameters) (h₁ _ _ (h_action _))).trans_eq (by ring))
    have main := dist_bound_simplified_lifted_expression_distance_bounds hp hd hy hy' hr ht hπ hA hE hi σ keep h_tau_4 hσ
    rw [smul_add_2, hq.eqv σ _ (h_basis_ext_2 6), stabilizer_fixed_points, hr.1.flat_implies (h_proper_analytic_action 6) σ (reindexed_span_scaled_additive 6)] at main
    exact approx_dist_criterion hq.eqv hr.1 (h_action 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_group_element_simultaneous_shift hE hi.symm (relation_left_projection A₁ A₂) (relation_right_projection A₁ A₂)
    have reindexed_span_scaled_additive : ∀ s, loc_rename σ (span_scaled_element E₁ E₂ s) = fun ω => span_scaled_element E₁ E₂ s ω + span_scaled_element A₁ A₂ s ω := fun s => by
      rw [shift_commutes_with_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_2]
    have stabilizer_fixed_points : ∀ s, loc_rename σ (span_scaled_element A₁ A₂ s) = span_scaled_element A₁ A₂ s := fun s => stabilizer_preserves_dependent σA (fL s)
    have h_reindexed_eq : loc_rename σ A₂ = A₂ := stabilizer_preserves_dependent σA (relation_right_projection _ _)
    have part : loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) =
        shifted_pair (span_scaled_element A₁ A₂ 6) (fun ω => span_scaled_element E₁ E₂ 6 ω + span_scaled_element A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (stabilizer_fixed_points 6) ω) (congrFun (reindexed_span_scaled_additive 6) ω)
    have keep : measurable_wrt (loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)))
        (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have h_tau_4 : measurable_wrt (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))
        (loc_rename σ (shifted_pair (span_scaled_element A₁ A₂ 6) (span_scaled_element E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [shifted_pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (span_scaled_element A₁ A₂ (degree_triple v)) ⊞₂ y (span_scaled_element E₁ E₂ (degree_triple v)))) ≤ 2 * d := by
      intro v
      rw [smul_add_2, smul_add_2, smul_add_2, smul_comm σ l, smul_comm σ l, (eqv_up_compat hd.Z_equiv.2.1.eqv).flat_implies h_indep_bound_2 σ h_reindexed_eq,
        hx.eqv.flat_implies (h_basis_ext_2 _) σ (stabilizer_fixed_points _), (eqv_up_compat hy') σ _ h_indep_pair_bound, hy σ _ (h_proper_analytic_action _), σ₂, reindexed_span_scaled_additive, h_up_additivity]
      refine (shift_isometry _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [add2_comm (l • _), add2_comm (l • _)]
        exact h₂ _ _ u₂'
      · rw [add2_comm (l • _), add2_comm (l • _)]
        exact h₁ _ _ (h_shifted_proper_analytic _)
    have main := dist_bound_simplified_lifted_expression_distance_bounds hp hd hy hy' hr ht hπ hA hE hi σ keep h_tau_4 hσ
    rw [smul_add_2, hq.eqv.flat_implies (h_basis_ext_2 6) σ (stabilizer_fixed_points 6), hr.1 σ _ (h_proper_analytic_action 6), reindexed_span_scaled_additive, add2_comm (q _),
        add2_comm (q _)] at main
    exact approx_dist_criterion hr.1 hq.eqv (h_shifted_proper_analytic 6) (main.trans_eq (by ring))

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace dist_squared_norm_bounds

theorem dist_sq_bound_symmetric {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {u v : W.M.F} {d : ℝ}
    (h : norm_from_origin v ^ 2 - d * norm_from_origin v ≤ inner_product_form v u) : dist u v ^ 2 ≤
        norm_from_origin u ^ 2 - norm_from_origin v ^ 2 + 2 * d * norm_from_origin v := by
  rw [inner_product_form, dist_comm] at h
  linarith

end dist_squared_norm_bounds

open dist_squared_norm_bounds in
theorem dist_bound_namespace_assembly : dist_squared_norm_bounds := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo bound_monotone_exponent hν E hE
  set a := norm_from_origin (L.G j E)
  set b := norm_from_origin (L'.G j E)
  have ha : a ^ 2 = j * eval_option_pl_u η := (L.good j).rep_norm_squared h hE
  have hb : b ^ 2 = j * eval_option_pl_u η' := (L'.good j).rep_norm_squared h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have corollary_Q : 0 ≤ b := dist_nonneg
  have imaginary_part_inequality : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := equiv_entropy_bound hy (modular_pair_constructions.equiv_smul_nonneg (L.good j).Z_equiv l) bound_monotone_exponent hE
  rw [norm_smul_normed_cone_structure] at hn
  have hp0 : norm_from_origin (proj_onto_special_set (y E)) ≤ ν := hν E hE
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (y E) := dist_nonneg
  have hp1 : 0 ≤ norm_from_origin (proj_onto_special_set (y E)) := dist_nonneg
  have hip := le_variance_inequality (modular_pair_constructions.equiv_smul_nonneg (L'.good j).Z_equiv l)
      (((L'.good j).G_le_W h').smul l) hE.1
    (f := id) hE (hy.flat_implies hE) (approx_iff_eventwise.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ norm_from_origin (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, norm_smul_normed_cone_structure] using dist_sq_bound_symmetric hip
  obtain ⟨E', h_k_exists, ind⟩ := exists_independent_surjective (ZMod (p ^ j)) hE.1
  have moller_character_formula : 0 ≤ d := dist_nonneg.trans (hlo E' E (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h_k_exists, hE, ind⟩))
  have hsq : norm_from_origin (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity (by linarith) 2
  have ceiling_quotient_formula : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have degree_formula_local_embedding_approximation : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl moller_character_formula) (by linarith)
  have unit_shift_lemma : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

private theorem pairwise_independent_mod_p_j {L L' : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable (shifted_pair L L')) :
    uniform_random_variable (shifted_pair (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ∧ uniform_random_variable (shifted_pair (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L')) ∧
      Indep (shifted_pair (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) (shifted_pair (zmod_divide_by_p p j ∘ L) (zmod_divide_by_p p j ∘ L')) :=
  indep_pair_iff_probabilistic_independence_bounds_2.1 ((bijective_image_preserves_property hL ((digit_carry_pair_bijective j).prodMap (digit_carry_pair_bijective j))).comp
    (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _)))

private theorem scalar_distributivity_pair [W.IsDense] (c : ℝ≥0) {L L' : product_finite_type → ZMod (p ^ (j + 1))}
    (hL : uniform_random_variable (shifted_pair L L'))
    {x y : W.M.F} (hx : stabilizer_of_fixed_point (zmod_divide_by_p p j ∘ L) x) (hy : stabilizer_of_fixed_point (zmod_divide_by_p p j ∘ L') y) :
    (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ x) ⊞₂ (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L') ⊞₂ y) =
      c • kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := pairwise_independent_mod_p_j hL
  obtain ⟨e, e', iterated_covering_nonvanishing⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 low
  have hx := hx.mono (relation_left_projection _ (zmod_divide_by_p p j ∘ L'))
  have hy := hy.mono (relation_right_projection (zmod_divide_by_p p j ∘ L) _)
  have char_coeff_map_range : c • kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ L) (zmod_digit_extraction p 0 ∘ L')) =
      c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L') := by
    rw [(independent_gaussian_additivity iterated_covering_nonvanishing).1, smul_sup_2]
  refine ⟨?_, (isometry_and_assoc_independent ind ((loc_implies_of_map low.1).smul c) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 low.1) c) hx hy).2⟩
  rw [char_coeff_map_range]
  exact (pythagorean_independent_families ind ((loc_implies_of_map e.1).smul c) ((loc_implies_of_map e'.1).smul c) (char_coeff_map_range ▸ (loc_implies_of_map low.1).smul c)
    (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 e.1).mono (relation_left_projection _ _)) c)
        (cond_set_closed_smul ((satisfies_probabilistic_independence_bounds_2 e'.1).mono (relation_right_projection _ _)) c) hx hy).2.2

private theorem reduction_mod_p_j_bilinear_correction (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    zmod_divide_by_p p j (x + (s : ZMod (p ^ (j + 1))) * y) =
                     zmod_divide_by_p p j x + (s : ZMod (p ^ j)) * zmod_divide_by_p p j y + κ (zmod_digit_extraction p 0 x, zmod_digit_extraction p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := carry_addition_cocycle (p := p) j
  obtain ⟨κ₂, h₂⟩ := carry_multiplication_cocycle (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (zmod_digit_extraction p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, digit_zero_multiplicative_probabilistic_independence_bounds_2, cast_zmod_eq_cast_hom (Nat.le_succ j), map_intCast]
  ring

private theorem invariant_under_shift_lattice_approximation_construction (A₁ A₂ : product_finite_type → ZMod (p ^ (j + 1))) (s : ℤ) :
    kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ span_scaled_element A₁ A₂ s) (zmod_digit_extraction p 0 ∘ A₂)) =
        kernel_quotient_path_construction W (shifted_pair (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) := by
  refine invariant_under_mutual_refinement (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [shifted_pair, span_scaled_element, Prod.mk.injEq, Function.comp, digit_zero_additive_probabilistic_independence_bounds_2, digit_zero_multiplicative_probabilistic_independence_bounds_2] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem assembly_lattice_approximation_construction : pre_composition_decomposition := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := combined_seq_pair_property hA s
  obtain ⟨-, h_pairwise_indep_mod_p, -⟩ := pairwise_independent_mod_p_j hL
  obtain ⟨h_basis_ext_2, sum_problem_instance_parameters, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h_pairwise_indep_mod_p
  obtain ⟨low, high, ind⟩ := pairwise_independent_mod_p_j hA
  obtain ⟨-, h_indep_bound_2, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 high
  obtain ⟨s₁, s₂⟩ := scalar_distributivity_pair c hL (hx.eqv.flat_implies h_basis_ext_2) (hx'.eqv.flat_implies sum_problem_instance_parameters)
  obtain ⟨κ, hκ⟩ := reduction_mod_p_j_bilinear_correction (p := p) (j := j) s
  set p_adic_polynomial_bound_closure := shifted_pair (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)
  set H := span_scaled_element (zmod_divide_by_p p j ∘ A₁) (zmod_divide_by_p p j ∘ A₂) s
  have uH : uniform_random_variable H := (indep_pair_iff_probabilistic_independence_bounds_2.1 (combined_seq_pair_property high s)).1
  have vanishing_condition_set : measurable_wrt H (shifted_pair (zmod_divide_by_p p j ∘ A₁) (zmod_divide_by_p p j ∘ A₂)) :=
      shift_preserves_condition_weighted_triple_approximation (relation_left_projection _ _) (relation_right_projection _ _) s
  have d_n_times_sum_squared_plus_one : zmod_divide_by_p p j ∘ span_scaled_element A₁ A₂ s = fun ω => H ω + κ (p_adic_polynomial_bound_closure ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ x (fun ω => H ω + κ (p_adic_polynomial_bound_closure ω)) = c • kernel_quotient_path_construction W p_adic_polynomial_bound_closure ⊞₂ x H := by
    rw [add2_comm, equiv_independent_smoothing_identity hx.eqv hxF uH (ind.symm.mono vanishing_condition_set fun _ _ e => e) κ, add2_comm]
  show (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ span_scaled_element A₁ A₂ s) ⊞₂ x (zmod_divide_by_p p j ∘ span_scaled_element A₁ A₂ s)) ⊞₂
      (c • kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ A₂) ⊞₂ x' (zmod_divide_by_p p j ∘ A₂)) = _
  rw [s₁, s₂, invariant_under_shift_lattice_approximation_construction, d_n_times_sum_squared_plus_one, carry]
  exact (isometry_and_assoc_independent ind ((loc_implies_of_map low.1).smul c) (cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 low.1) c)
      ((hx.eqv.flat_implies uH).mono vanishing_condition_set)
    ((hx'.eqv.flat_implies h_indep_bound_2).mono (relation_right_projection _ _))).2.symm

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ}

private theorem add_one_x {m : ℕ} (E₁ E₂ : product_finite_type → ZMod m) : span_scaled_element E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [span_scaled_element]

private theorem zero_lattice_approximation_construction {m : ℕ} (E₁ E₂ : product_finite_type → ZMod m) : span_scaled_element E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [span_scaled_element]

private theorem digit_projections_independent {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    uniform_random_variable (zmod_digit_extraction p 0 ∘ L) ∧ uniform_random_variable (zmod_divide_by_p p j ∘ L) ∧ Indep (zmod_digit_extraction p 0 ∘ L) (zmod_divide_by_p p j ∘ L) :=
  indep_pair_iff_probabilistic_independence_bounds_2.1 (bijective_image_preserves_property hL (digit_carry_pair_bijective j))

private theorem pre_preserves_property_lattice_approximation_construction_3 {c : ℝ≥0} {x : modular_function_space W j} (hx : eqv_and_measurable_structure x) : eqv_and_measurable_structure (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := digit_projections_independent hL
  · simp only [pre]
    rw [smul_add_2, smul_comm, group_action_on g e.1, hx.eqv g _ L₁]
    rfl
  · exact (norm_and_null_independent_shift ind ((loc_implies_of_map e.1).smul c) ((config_range_nonempty_closed _).1.smul c _ (satisfies_probabilistic_independence_bounds_2 e.1))
        (hx.eqv.flat_implies L₁)).2
      (hx.top_and_satisfy _ L₁)

omit [W.IsDense] in
private theorem scalar_mul_preserves_property_lattice_approximation_construction (c : ℝ≥0) : eqv_and_measurable_structure fun E : product_finite_type → ZMod (p ^ j) => c • kernel_quotient_path_construction W E :=
  ⟨fun g E hE => by rw [smul_comm, group_action_on g hE.1], fun _ hE => (loc_implies_of_map hE.1).smul c⟩

omit [W.IsDense] in
private theorem pre_of_constant_scalar (c : ℝ≥0) {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L) :
    pre c (fun E : product_finite_type → ZMod (p ^ j) => c • kernel_quotient_path_construction W E) L = c • kernel_quotient_path_construction W L := by
  have split : kernel_quotient_path_construction W L = kernel_quotient_path_construction W (zmod_digit_extraction p 0 ∘ L) ⊞₂ kernel_quotient_path_construction W (zmod_divide_by_p p j ∘ L) :=
    (invariant_under_mutual_refinement (fun _ _ e => (digit_carry_pair_bijective j).1 e)
        (relation_composition_right (fun y => (zmod_digit_extraction p 0 y, zmod_divide_by_p p j y)) L)).trans
      (independent_gaussian_additivity (digit_projections_independent hL).2.2).1
  simp only [pre]
  rw [split, smul_sup_2]

private theorem pre_monotone_lattice_approximation_construction_3 (mid_bound : pre_composition_decomposition) {c : ℝ≥0} {x x' : modular_function_space W j} (hx : eqv_and_measurable_structure x)
    (hF : Le x fun E => c • kernel_quotient_path_construction W E)
    (hx' : eqv_and_measurable_structure x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := mid_bound hx hF hx' L L' hL 1
  have zero := mid_bound hx hF hx' L L' hL 0
  rw [add_one_x, add_one_x, h _ _ (independent_pair_map_preservation hL (carry_map_injective j) (carry_map_injective j))] at one
  rw [zero_lattice_approximation_construction, zero_lattice_approximation_construction] at zero
  rw [one, zero]

theorem pre_image_preserves_validity_and_bounds (pre_comp_identity : pre_composition_decomposition) : pre_monotonicity := by
  intro p _ _ W _ j c x hx hF
  refine ⟨pre_preserves_property_lattice_approximation_construction_3 hx, fun L L' hL => ?_, fun x' hx' h => pre_monotone_lattice_approximation_construction_3 pre_comp_identity hx hF hx' h⟩
  have := pre_monotone_lattice_approximation_construction_3 pre_comp_identity hx hF (scalar_mul_preserves_property_lattice_approximation_construction c) hF L L' hL
  rwa [pre_of_constant_scalar c (indep_pair_iff_probabilistic_independence_bounds_2.1 hL).2.1] at this

end bounded_height_framework.E.lattice_approximation_construction

end

end
