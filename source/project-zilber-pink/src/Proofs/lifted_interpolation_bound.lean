import Proofs.lattice_approximation_construction_2
import Proofs.zmod_reduction_lift

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space sieve_projection_bounds

namespace lifted_expression_distance_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : divisibility_structure W (j + 1)} {x' y' : divisibility_structure W j}

omit [NeZero p] in
theorem lifted_bilinear_form_identity (θ : ℝ≥0) (y : divisibility_structure W (j + 1)) (y' : divisibility_structure W j) (E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))) :
    theta_weighted_combination θ y y' (height_inv_real_le_two E₁ E₂ 6) E₂ = weighted_triple_map_definition θ fun v => y (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold theta_weighted_combination
  congr 1
  funext v
  congr 2
  funext ω
  simp only [height_inv_real_le_two]
  push_cast
  ring

theorem eqv_preserved_under_up {z : divisibility_structure W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (reduction_injective_probabilistic_independence_bounds (Nat.le_succ j))

theorem equivalence_of_lifted_sum (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (v : ℤ) :
    stabilizer_of_coloring (pair_height_add E₁ E₂) (y (height_inv_real_le_two E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  predicate_closed_under_addition_sieve_projection_bounds ((hy.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE v)).1).mono (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) v))
    (((eqv_preserved_under_up hy').span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1).mono (Z_satisfies_property_with_shift _ _))

variable [W.IsDense]

theorem commutativity_of_lifted_sums (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hA : proper_analytic_action_data (pair_height_add A₁ A₂)) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (hi : Indep (pair_height_add A₁ A₂) (pair_height_add E₁ E₂)) (v : ℤ) :
    (l • x (height_inv_real_le_two A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (height_inv_real_le_two E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ v) ⊞₂ y (height_inv_real_le_two E₁ E₂ v)) := by
  obtain ⟨h_basis_ext_2, h_indep_bound_6, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA v)
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_3 (Nat.le_succ j) hd.Z_is_equivalence.2.1
  refine independent_free_convolution_associativity iL (shift_preserves_independence_weighted_triple_approximation_3 hi v) ((hd.Z_is_equivalence.1.valid_implies_well_formed _ h_basis_ext_2).smul _) (measurable_smul_closed (hd.Z_is_equivalence.1.eqv.span_implies h_basis_ext_2) _)
    ((hx'.valid_implies_well_formed _ h_indep_bound_6).smul _) (measurable_smul_closed (hx'.eqv.span_implies h_indep_bound_6) _)
    ((hy.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE v)).1).mono (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) v))
    (((eqv_preserved_under_up hy').span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1).mono (Z_satisfies_property_with_shift _ _))

theorem distance_bound_under_group_action_sieve_approximation_bounds_2 (hp : 7 ≤ p) (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, proper_analytic_action_data (pair_height_add E E₂) → p_adic_norm_formula (proj_onto_set (theta_weighted_combination θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hA : proper_analytic_action_data (pair_height_add A₁ A₂)) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (hi : Indep (pair_height_add A₁ A₂) (pair_height_add E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))) ≤ δ) :
    dist (σ • ((q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (height_inv_real_le_two E₁ E₂ 6) E₂))
      ((q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (height_inv_real_le_two E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_3 (Nat.le_succ j) hd.Z_is_equivalence.2.1
  have split := hd.split A₁ A₂ (pair_height_add E₁ E₂) (fun v => y (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => equivalence_of_lifted_sum hy hy' hE _
  have hπ' := hπ _ _ (uniformity_scaled_pair hE 6)
  rw [lifted_bilinear_form_identity] at hπ' ⊢
  set u := (q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    weighted_triple_map_definition θ fun v => y (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂
  set w := weighted_triple_map_definition θ fun v => (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂)
  have Z_satisfies_relation : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc (pair_height_add (pair_height_add A₁ A₂) (pair_height_add E₁ E₂)) := hA.1.pair_height_add hE.1
  have fl : ∀ v : Fin 3, stabilizer_of_coloring (pair_height_add (pair_height_add A₁ A₂) (pair_height_add E₁ E₂))
      ((l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (height_inv_real_le_two E₁ E₂ (degree_triple v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨h_basis_ext_2, h_indep_bound_6, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA (degree_triple v))
    refine predicate_closed_under_addition_sieve_projection_bounds (predicate_closed_under_addition_sieve_projection_bounds ?_ ?_) ((equivalence_of_lifted_sum hy hy' hE _).mono (Z_satisfies_property_with_shift _ _))
    · exact ((measurable_smul_closed (hd.Z_is_equivalence.1.eqv.span_implies h_basis_ext_2) _).mono (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) _)).mono
        (array_satisfies_property_with_shift _ _)
    · exact ((measurable_smul_closed (hx'.eqv.span_implies h_indep_bound_6) _).mono (Z_satisfies_property_with_shift _ _)).mono (array_satisfies_property_with_shift _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (scaled_family_group_displacement_bound hp one_point_weighted_sum_probabilistic_independence_bounds fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [commutativity_of_lifted_sums hd hy hy' hA hE hi]
    exact hσ v
  have three_way_shifted_sum := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at three_way_shifted_sum
  linarith

theorem simplification_lifted_expression (hp : 7 ≤ p) (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : equivalence_via_theta_combination θ y y' y₄)
    {A₁ A₂ E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hA : proper_analytic_action_data (pair_height_add A₁ A₂)) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (hi : Indep (pair_height_add A₁ A₂) (pair_height_add E₁ E₂)) :
    preserves_truncation (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) ((q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ theta_weighted_combination θ y y' (height_inv_real_le_two E₁ E₂ 6) E₂) =
      q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ y₄ (height_inv_real_le_two E₁ E₂ 6) := by
  obtain ⟨h_basis_ext_2, h_indep_bound_6, iL⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA 6)
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_3 (Nat.le_succ j) hd.Z_is_equivalence.2.1
  rw [hr.2 _ _ (uniformity_scaled_pair hE 6)]
  refine indep_mixture_marginalization iL (shift_preserves_independence_weighted_triple_approximation_3 hi 6) (scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _) 6) (hd.Z_is_equivalence.2.2.valid_implies_well_formed _ h_basis_ext_2)
    (hd.Z_is_equivalence.2.2.eqv.span_implies h_basis_ext_2) ((hx'.valid_implies_well_formed _ h_indep_bound_6).smul _) (measurable_smul_closed (hx'.eqv.span_implies h_indep_bound_6) _) ?_
  rw [lifted_bilinear_form_identity]
  exact scaled_family_satisfies_condition hp hE.1 (fun v => equivalence_of_lifted_sum hy hy' hE _) θ

theorem distance_bound_simplified (hp : 7 ≤ p) (hd : splitting_condition_structure l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : equivalence_via_theta_combination θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, proper_analytic_action_data (pair_height_add E E₂) → p_adic_norm_formula (proj_onto_set (theta_weighted_combination θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : saturation_set → ZMod (p ^ (j + 1))} (hA : proper_analytic_action_data (pair_height_add A₁ A₂)) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (hi : Indep (pair_height_add A₁ A₂) (pair_height_add E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) {δ : ℝ}
    (keep : measurable_wrt (loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6))) (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)))
    (h_tau_7 : measurable_wrt (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) (loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))) ≤ δ) :
    dist (σ • (q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ y₄ (height_inv_real_le_two E₁ E₂ 6))) (q (height_inv_real_le_two A₁ A₂ 6) ⊞₂ y₄ (height_inv_real_le_two E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← simplification_lifted_expression hp hd hy hy' hr hA hE hi]
  exact (group_action_projection_contraction keep h_tau_7 _).trans (distance_bound_under_group_action_sieve_approximation_bounds_2 hp hd hy hy' ht hπ hA hE hi σ hσ)

end lifted_expression_distance_bounds

open lifted_expression_distance_bounds in
theorem interpolation_distance_bound_instance : lifted_expression_distance_bounds := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := integer_module_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : saturation_set => ())
  set E₁ : saturation_set → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : saturation_set → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : proper_analytic_action_data (pair_height_add E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := integer_module_rank_bound (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : saturation_set → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : saturation_set → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : proper_analytic_action_data (pair_height_add A₁ A₂) := hA
  replace hi : Indep (pair_height_add A₁ A₂) (pair_height_add E₁ E₂) := hi
  have hx := hd.Z_is_equivalence.1
  have hx' := lift_reduction_interpolation.up_preserves_property_lift_interpolation_and_zmod_reduction_3 (Nat.le_succ j) hd.Z_is_equivalence.2.1
  have hq := hd.Z_is_equivalence.2.2
  have h_indep_bound_6 := (indep_pair_iff_probabilistic_independence_bounds_3.1 hA).2.1
  have h_indep_pair_bound_3 := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
  have h_basis_ext_2 : ∀ s, proper_analytic_action_data (height_inv_real_le_two A₁ A₂ s) := fun s => (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hA s)).1
  have h_proper_analytic_action : ∀ s, proper_analytic_action_data (height_inv_real_le_two E₁ E₂ s) := fun s => (indep_pair_iff_probabilistic_independence_bounds_3.1 (uniformity_scaled_pair hE s)).1
  have fL : ∀ s, measurable_wrt (height_inv_real_le_two A₁ A₂ s) (pair_height_add A₁ A₂) := scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _)
  have fL' : ∀ s, measurable_wrt (height_inv_real_le_two E₁ E₂ s) (pair_height_add E₁ E₂) := scaled_difference_preserves_property (array_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _)
  have h_action_3 : ∀ s, proper_analytic_action_data (pair_height_add (height_inv_real_le_two A₁ A₂ s) (height_inv_real_le_two E₁ E₂ s)) := fun s => lin_indep_pair_nonzero (h_basis_ext_2 s) (h_proper_analytic_action s) (hi.mono (fL s) (fL' s))
  have h_shifted_proper_analytic : ∀ s, proper_analytic_action_data (pair_height_add (height_inv_real_le_two E₁ E₂ s) (height_inv_real_le_two A₁ A₂ s)) := fun s =>
    lin_indep_pair_nonzero (h_proper_analytic_action s) (h_basis_ext_2 s) (hi.symm.mono (fL' s) (fL s))
  have sum_problem_instance_parameters : proper_analytic_action_data (pair_height_add (truncated_composition_in_kernel p j ∘ A₂) (truncated_composition_in_kernel p j ∘ E₂)) := lift_reduction_interpolation.zmod_reduction_pair_property (Nat.le_succ j) (Nat.le_succ j)
    (lin_indep_pair_nonzero h_indep_bound_6 h_indep_pair_bound_3 (hi.mono (Z_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _)))
  have u₂' : proper_analytic_action_data (pair_height_add (truncated_composition_in_kernel p j ∘ E₂) (truncated_composition_in_kernel p j ∘ A₂)) := lift_reduction_interpolation.zmod_reduction_pair_property (Nat.le_succ j) (Nat.le_succ j)
    (lin_indep_pair_nonzero h_indep_pair_bound_3 h_indep_bound_6 (hi.symm.mono (Z_satisfies_property_with_shift _ _) (Z_satisfies_property_with_shift _ _)))
  have val_eq_mod : ∀ z : divisibility_structure W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (truncated_composition_in_kernel p j ∘ A₂) ω + (truncated_composition_in_kernel p j ∘ E₂) ω :=
    fun z => congrArg z (lift_reduction_interpolation.zmod_reduction_additive_lift_interpolation_and_zmod_reduction_3 (Nat.le_succ j) _ _)
  have h_up_additivity : ∀ z : divisibility_structure W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (truncated_composition_in_kernel p j ∘ E₂) ω + (truncated_composition_in_kernel p j ∘ A₂) ω :=
    fun z => congrArg z (lift_reduction_interpolation.zmod_reduction_additive_lift_interpolation_and_zmod_reduction_3 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, shift_property⟩ := exists_simultaneous_shift_two hA hi (array_satisfies_property_with_shift E₁ E₂) (Z_satisfies_property_with_shift E₁ E₂)
    have stabilizer_fixed_points : ∀ s, loc_action σ (height_inv_real_le_two A₁ A₂ s) = fun ω => height_inv_real_le_two A₁ A₂ s ω + height_inv_real_le_two E₁ E₂ s ω := fun s => by
      rw [shift_commutes_with_group_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_3]
    have reindexed_span_scaled_additive : ∀ s, loc_action σ (height_inv_real_le_two E₁ E₂ s) = height_inv_real_le_two E₁ E₂ s := fun s => stabilizer_preserves_compatible shift_property (fL' s)
    have stabilizer_fixes_2 : loc_action σ E₂ = E₂ := stabilizer_preserves_compatible shift_property (Z_satisfies_property_with_shift _ _)
    have part : loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) =
        pair_height_add (fun ω => height_inv_real_le_two A₁ A₂ 6 ω + height_inv_real_le_two E₁ E₂ 6 ω) (height_inv_real_le_two E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (stabilizer_fixed_points 6) ω) (congrFun (reindexed_span_scaled_additive 6) ω)
    have keep : measurable_wrt (loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6))) (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have h_tau_7 : measurable_wrt (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) (loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))) ≤ 2 * d := by
      intro v
      rw [smul_add_distributive, smul_add_distributive, smul_add_distributive, smul_comm σ l, smul_comm σ l, (eqv_preserved_under_up hd.Z_is_equivalence.2.1.eqv) σ _ h_indep_bound_6, hx.eqv σ _ (h_basis_ext_2 _),
        stabilizer_fixed_points, σ₂, (eqv_preserved_under_up hy').span_implies h_indep_pair_bound_3 σ stabilizer_fixes_2, hy.span_implies (h_proper_analytic_action _) σ (reindexed_span_scaled_additive _), val_eq_mod]
      exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ((add_le_add (h₂ _ _ sum_problem_instance_parameters) (h₁ _ _ (h_action_3 _))).trans_eq (by ring))
    have main := distance_bound_simplified hp hd hy hy' hr ht hπ hA hE hi σ keep h_tau_7 hσ
    rw [smul_add_distributive, hq.eqv σ _ (h_basis_ext_2 6), stabilizer_fixed_points, hr.1.span_implies (h_proper_analytic_action 6) σ (reindexed_span_scaled_additive 6)] at main
    exact equiv_dist_bound_under_addition hq.eqv hr.1 (h_action_3 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_simultaneous_shift_two hE hi.symm (array_satisfies_property_with_shift A₁ A₂) (Z_satisfies_property_with_shift A₁ A₂)
    have reindexed_span_scaled_additive : ∀ s, loc_action σ (height_inv_real_le_two E₁ E₂ s) = fun ω => height_inv_real_le_two E₁ E₂ s ω + height_inv_real_le_two A₁ A₂ s ω := fun s => by
      rw [shift_commutes_with_group_action, σ₁, σ₂, shift_additive_decomposition_weighted_triple_approximation_3]
    have stabilizer_fixed_points : ∀ s, loc_action σ (height_inv_real_le_two A₁ A₂ s) = height_inv_real_le_two A₁ A₂ s := fun s => stabilizer_preserves_compatible σA (fL s)
    have h_reindexed_eq : loc_action σ A₂ = A₂ := stabilizer_preserves_compatible σA (Z_satisfies_property_with_shift _ _)
    have part : loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) =
        pair_height_add (height_inv_real_le_two A₁ A₂ 6) (fun ω => height_inv_real_le_two E₁ E₂ 6 ω + height_inv_real_le_two A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (stabilizer_fixed_points 6) ω) (congrFun (reindexed_span_scaled_additive 6) ω)
    have keep : measurable_wrt (loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6))) (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have h_tau_7 : measurable_wrt (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6)) (loc_action σ (pair_height_add (height_inv_real_le_two A₁ A₂ 6) (height_inv_real_le_two E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair_height_add, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (height_inv_real_le_two A₁ A₂ (degree_triple v)) ⊞₂ y (height_inv_real_le_two E₁ E₂ (degree_triple v)))) ≤ 2 * d := by
      intro v
      rw [smul_add_distributive, smul_add_distributive, smul_add_distributive, smul_comm σ l, smul_comm σ l, (eqv_preserved_under_up hd.Z_is_equivalence.2.1.eqv).span_implies h_indep_bound_6 σ h_reindexed_eq,
        hx.eqv.span_implies (h_basis_ext_2 _) σ (stabilizer_fixed_points _), (eqv_preserved_under_up hy') σ _ h_indep_pair_bound_3, hy σ _ (h_proper_analytic_action _), σ₂, reindexed_span_scaled_additive, h_up_additivity]
      refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [op_commutativity (l • _), op_commutativity (l • _)]
        exact h₂ _ _ u₂'
      · rw [op_commutativity (l • _), op_commutativity (l • _)]
        exact h₁ _ _ (h_shifted_proper_analytic _)
    have main := distance_bound_simplified hp hd hy hy' hr ht hπ hA hE hi σ keep h_tau_7 hσ
    rw [smul_add_distributive, hq.eqv.span_implies (h_basis_ext_2 6) σ (stabilizer_fixed_points 6), hr.1 σ _ (h_proper_analytic_action 6), reindexed_span_scaled_additive, op_commutativity (q _), op_commutativity (q _)] at main
    exact equiv_dist_bound_under_addition hr.1 hq.eqv (h_shifted_proper_analytic 6) (main.trans_eq (by ring))


end bounded_height_framework.E.lattice_approximation_construction
