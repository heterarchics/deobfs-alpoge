module

public import Proofs.conditional_flow_lipschitz
public import Proofs.outer_measure_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space sieve_projection_bounds

variable {Γ Δ Θ Λ : Type}
theorem dist_bound_via_group_action {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (Z : product_finite_type → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z → dist (g • x) x ≤ δ) :
    dist x (proj_onto_config_range Z x) ≤ δ := by
  have : IsIsometricSMul (stab_u (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := fixed_point_near_orbit_convex_geometry_busemann (G := stab_u (Setoid.ker Z)) x δ fun g => h g.1 (rename_fixes_iff_kernel.2 g.2)
  have fix : stabilizer_of_fixed_point Z y := fun g hg => hy ⟨g, rename_fixes_iff_kernel.1 hg⟩
  exact (proj_le_any_point_in_set ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2) x fix).trans (dist_comm x y ▸ hd)

namespace weighted_triple_approximation
theorem stabilizer_preserves_dependent {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} {V : product_finite_type → Δ} (h : loc_rename g Z = Z) (hV : measurable_wrt V Z) : loc_rename g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
theorem group_action_double_inverse (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename g (loc_rename g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem group_action_inverse_compose (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename g⁻¹ (loc_rename g Z) = Z := group_action_double_inverse g⁻¹ Z
theorem exists_group_element_adding_function [Fintype Γ] [AddCommGroup Γ] {E f : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (h : Indep E Z)
    (hf : measurable_wrt f Z) : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = (fun ω => E ω + f ω) ∧ loc_rename g Z = Z := by
  obtain ⟨κ, hκ⟩ := measurable_factorization_sieve_projection_bounds_2 hf
  simpa only [Equiv.coe_addRight, ← hκ] using fiberwise_renaming hE h fun z => Equiv.addRight (κ z)
theorem exists_group_element_simultaneous_shift [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂))
    (h : Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z) (h₁ : measurable_wrt f₁ Z) (h₂ : measurable_wrt f₂ Z) : ∃ g : equiv_relabeling_as_monodromy_matrix,
      loc_rename g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ loc_rename g E₂ = (fun ω => E₂ ω + f₂ ω) ∧ loc_rename g Z = Z := by
  obtain ⟨g, hg, morphism_evaluation_at_points⟩ := exists_group_element_adding_function hE h (indep_pair_projection h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), morphism_evaluation_at_points⟩
theorem exists_equiv_of_measurable [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') : ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g E = E' :=
  conj' h.1 h'.1 (sigma_finite_independence_unique h h')
theorem pointwise_sum_is_sum_free [Fintype Γ] [AddCommGroup Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) :
    uniform_random_variable fun ω => E ω + E' ω :=
  (shift (indep_pair_iff_probabilistic_independence_bounds_2.1 h).1 (indep_pair_iff_probabilistic_independence_bounds_2.1 h).2.2 (measurable_self _)).1
theorem indep_swap_pair {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Θ} (hAB : Indep A B) (h : Indep (computable_pair_computable_function_closure_5_2 A B) Z) :
    Indep A (computable_pair_computable_function_closure_5_2 B Z) :=
  indep_trans_right (h.symm.shift_assoc hAB).2 (indep_pair_projection (relation_right_projection _ _) (relation_left_projection _ _))

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K}
theorem equivalence_preserved_under_scaling [Fintype Γ] {x : (product_finite_type → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem cond_set_closed_add {Z : product_finite_type → Γ} {x y : W.M.F} (hx : stabilizer_of_fixed_point Z x) (hy : stabilizer_of_fixed_point Z y) : stabilizer_of_fixed_point Z (x ⊞₂ y) :=
  (config_range_nonempty_closed Z).1.box _ hx _ hy
theorem cond_set_closed_smul {Z : product_finite_type → Γ} {x : W.M.F} (hx : stabilizer_of_fixed_point Z x) (c : ℝ≥0) : stabilizer_of_fixed_point Z (c • x) := (config_range_nonempty_closed Z).1.smul c _ hx
theorem projection_is_fixed_point (Z : product_finite_type → Γ) (u : W.M.F) : stabilizer_of_fixed_point Z (proj_onto_config_range Z u) := proj_mem ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2) u
theorem projection_lipschitz_sieve_projection_bounds (Z : product_finite_type → Γ) (u u' : W.M.F) : dist (proj_onto_config_range Z u) (proj_onto_config_range Z u') ≤ dist u u' := by
  simpa [proj_onto_config_range] using (proj_lipschitz_one_convex_geometry_busemann ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2)).dist_le_mul u u'
theorem norm_of_map_bounded (u u' : W.M.F) : norm_from_origin (proj_onto_special_set u) ≤ norm_from_origin (proj_onto_special_set u') + dist u u' := by
  have realized_L_lipschitz : dist (proj_onto_special_set u) (proj_onto_special_set u') ≤ dist u u' := by
    simpa [proj_onto_special_set] using (proj_lipschitz_one_convex_geometry_busemann (special_set_nonempty_closed_probabilistic_independence_bounds_2.1.cone_is_star_convex special_set_nonempty_closed_probabilistic_independence_bounds_2.2)).dist_le_mul u u'
  rw [norm_from_origin, norm_from_origin]
  linarith [dist_triangle (proj_onto_special_set u) (proj_onto_special_set u') 0]
theorem boxop_contractive_left (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using shift_isometry x y x' y
theorem boxop_contractive_right (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using shift_isometry x y x y'
theorem norm_subadditive_sieve_projection_bounds (x y : W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by simpa [norm_from_origin] using shift_isometry x y 0 0
theorem projection_group_action_bound {g : equiv_relabeling_as_monodromy_matrix} {Z : product_finite_type → Γ} (h : measurable_wrt (loc_rename g Z) Z) (h' : measurable_wrt Z (loc_rename g Z)) (u : W.M.F) :
    dist (g • proj_onto_config_range Z u) (proj_onto_config_range Z u) ≤ dist (g • u) u := by
  rw [barycenter_equivariance_probabilistic_independence_bounds_2, barycenter_well_defined h h']
  exact projection_lipschitz_sieve_projection_bounds Z _ _
theorem proj_eq_when_indep {Z : product_finite_type → Γ} {V : product_finite_type → Δ} {E : product_finite_type → Θ} (h : Indep V Z) (hE : measurable_wrt E Z) {u : W.M.F}
    (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 V E) u) : proj_onto_config_range Z u = proj_onto_config_range E u := cond_exp_invariant_under_equivalence (indep_preserves_equidistribution_under_shift h hE) hE hu

section Order
variable [Fintype Γ]
theorem equiv_dist_invariant {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := exists_equiv_of_measurable hE h_k_exists_2
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem approx_dist_criterion {δ : ℝ} {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : product_finite_type → Γ}
    (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : pairwise_approximate_independence δ x y := by
  intro E₁ E₁' h_approx_condition
  obtain ⟨g, hg⟩ := exists_equiv_of_measurable hE h_approx_condition
  obtain rfl : loc_rename g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : loc_rename g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have sum : g • x (fun ω => E ω + E' ω) = x fun ω => loc_rename g E ω + loc_rename g E' ω := hx g _ (pointwise_sum_is_sum_free hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← smul_add_2, ← smul_add_2, _root_.dist_smul]
theorem approx_group_action_covariance {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {Z : product_finite_type → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : approximate_independence_bound δ x Z f y) (g : equiv_relabeling_as_monodromy_matrix) : approximate_independence_bound δ x (loc_rename g Z) f (g • y) := by
  intro E hE hi
  have h_k_exists_2 := hE.loc_rename g⁻¹
  have hi' : Indep (loc_rename g⁻¹ E) Z := group_action_inverse_compose g Z ▸ hi.loc_rename g⁻¹
  have sum : g • x (fun ω => loc_rename g⁻¹ E ω + f (Z ω)) = x fun ω => loc_rename g (loc_rename g⁻¹ E) ω + f (loc_rename g Z ω) :=
    hx g _ (shift (f := f ∘ Z) h_k_exists_2 hi' fun _ _ e => congrArg f e).1
  have := h _ h_k_exists_2 hi'
  rwa [← _root_.dist_smul g, smul_add_2, smul_add_2, sum, hx g _ h_k_exists_2, group_action_double_inverse] at this

variable [W.IsDense]
theorem equiv_dist_upper_bound {δ τ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : pairwise_approximate_independence δ x fun E => ϱ • kernel_quotient_path_construction W E) {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E')
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have loc : Loc fun ω => E ω - E' ω := (hE.1.computable_pair_computable_function_closure_5_2 h_k_exists_2.1).pair_is_dependent (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have mutual_info_fano_bound_fintype := entropy_bound_by_disagreement loc 0
  simp only [sub_ne_zero] at mutual_info_fano_bound_fintype
  have h0 := density_nonneg_equidistribution_zeta_properties_2 fun ω => E ω ≠ E' ω
  have mono : Real.binEntropy (probability_x fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (cell_lifting_data hx h hE h_k_exists_2).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine mutual_info_fano_bound_fintype.trans ?_
  gcongr
theorem equiv_map_norm_bound {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (h : Le x (kernel_quotient_path_construction W)) {E : product_finite_type → Γ} (hE : uniform_random_variable E) :
    norm_from_origin (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := equiv_entropy_bound hx.eqv equiv_const_map (instance_size_le_iff.1 h) hE
  rw [(zero_canonical_projection_iff _).1 (hx.phi_satisfies_property E hE), norm_zero_normed_cone_structure_2, add_zero, add_zero] at this
  rwa [← hE.H, ← gaussian_variance_eq_entropy (W := W) hE.1, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
end Order

def entropy_rate_condition (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ

variable [W.IsDense]
theorem entropy_rate_condition.of_target [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : entropy_rate_condition Γ τ κ) {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : pairwise_approximate_independence δ x fun E => ϱ • kernel_quotient_path_construction W E) {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E')
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  refine (equiv_dist_upper_bound hx h hE h_k_exists_2 hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
theorem entropy_rate_condition.dist_bound_exact [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : entropy_rate_condition Γ τ κ) {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • kernel_quotient_path_construction W E) {E E' : product_finite_type → Γ} (hE : uniform_random_variable E) (h_k_exists_2 : uniform_random_variable E')
    (hτ : probability_x (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.of_target hx (instance_size_le_iff.1 h) hE h_k_exists_2 hτ

theorem indep_addition_commute {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Θ} (hAB : Indep A B) (h : Indep (computable_pair_computable_function_closure_5_2 A B) Z)
    {a b c d : W.M.F} (le_add_dup : is_nonpositive_on_special_set a) (fa : stabilizer_of_fixed_point A a) (nb : is_nonpositive_on_special_set b) (fb : stabilizer_of_fixed_point B b) (lattice_relation_polynomial_family : stabilizer_of_fixed_point Z c) (fd : stabilizer_of_fixed_point Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have identity_in_set : Indep B (computable_pair_computable_function_closure_5_2 A Z) := indep_swap_pair hAB.symm (indep_trans_left h (indep_pair_projection (relation_right_projection _ _) (relation_left_projection _ _)))
  have spec_inclusion_localization : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 A Z) a := fa.mono (relation_left_projection _ _)
  have up : ∀ {u : W.M.F}, stabilizer_of_fixed_point Z u → stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 A Z) u := fun hu => hu.mono (relation_right_projection _ _)
  calc (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = b ⊞₂ (a ⊞₂ (c ⊞₂ d)) := by
        rw [add2_comm a b, (isometry_and_assoc_independent identity_in_set nb fb spec_inclusion_localization (up (cond_set_closed_add lattice_relation_polynomial_family fd))).2]
    _ = b ⊞₂ (d ⊞₂ (a ⊞₂ c)) := by
        rw [(isometry_and_assoc_independent (indep_trans_left h (relation_left_projection _ _)) le_add_dup fa lattice_relation_polynomial_family fd).2, add2_comm _ d]
    _ = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := (isometry_and_assoc_independent identity_in_set nb fb (up fd) (cond_set_closed_add spec_inclusion_localization (up lattice_relation_polynomial_family))).2
theorem conditional_convolution_collapse {A : product_finite_type → Γ} {B : product_finite_type → Δ} {Z : product_finite_type → Θ} {C : product_finite_type → Λ} (hAB : Indep A B) (h : Indep (computable_pair_computable_function_closure_5_2 A B) Z)
    (hC : measurable_wrt C Z) {a b u : W.M.F} (le_add_dup : is_nonpositive_on_special_set a) (fa : stabilizer_of_fixed_point A a) (nb : is_nonpositive_on_special_set b) (fb : stabilizer_of_fixed_point B b) (hu : stabilizer_of_fixed_point Z u) :
    proj_onto_config_range (computable_pair_computable_function_closure_5_2 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ proj_onto_config_range C u := by
  have iA := indep_swap_pair hAB h
  rw [← (isometry_and_assoc_independent iA le_add_dup fa (fb.mono (relation_left_projection _ _)) (hu.mono (relation_right_projection _ _))).2]
  exact proj_add_two_independent iA (indep_trans_left h (relation_right_projection _ _)) hC le_add_dup fa nb fb hu

end weighted_triple_approximation
end entropy_decomposition_determinant.probabilistic_independence_bounds
