module

public import Proofs.orthogonal_invariant_preservation
import Proofs.projection_stabilizer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space renaming_stabilizer_and_projections
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ Θ Γ' Δ' : Type}

def approximate_independence_bound [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (product_finite_type → Γ) → W.M.F) (Z : product_finite_type → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, uniform_random_variable E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def pairwise_approximate_independence [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (product_finite_type → Γ) → W.M.F) : Prop :=
  ∀ E E', uniform_random_variable (computable_pair_computable_function_closure_5_2 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def Le [Fintype Γ] [AddCommGroup Γ] (x y : (product_finite_type → Γ) → W.M.F) : Prop :=
  ∀ E E', uniform_random_variable (computable_pair_computable_function_closure_5_2 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure eqv_and_measurable_structure [Fintype Γ] (x : (product_finite_type → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  phi_satisfies_property : ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (x E)

variable [W.IsDense]
private theorem indep_meet_join_right_absorb {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_fixed_point Z x)
    (hy : stabilizer_of_fixed_point Z' y) (hu : stabilizer_of_fixed_point Z' u) : inner_product_form (x ⊞₂ y) u = inner_product_form y u := by
  have zero : is_nonpositive_on_special_set (0 : W.M.F) := fun p _ => (inner_zero_right_normed_cone_structure_2 p).le
  simpa using (pythagorean_independent_families h hN zero ((infop_zero_right x).symm ▸ hN) hx (config_range_nonempty_closed Z).1.zero hy hu).2.1

private theorem distance_lower_bound_dependent {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
    (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant)) (hZ' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) {x y u : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x)
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I' y) (hN : is_nonpositive_on_special_set x) (hu : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z Z') u) :
    dist x (proj_onto_config_range Z x) - norm_from_origin (proj_onto_special_set y) ≤ dist (x ⊞₂ y) u := by
  have cc := (config_range_nonempty_closed (X := W.M.F) Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2
  have realized_L_lipschitz := (proj_lipschitz_one_convex_geometry_busemann ((indexed_set_nonempty_closed (X := W.M.F) I).1.cone_is_star_convex (indexed_set_nonempty_closed I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (proj_onto_indexed_set_probabilistic_independence_bounds_2 I _) (proj_onto_indexed_set_probabilistic_independence_bounds_2 I _) ≤ _ at realized_L_lipschitz
  rw [projection_decomposition_disjoint hd hN hx hy, cond_exp_eq_conditional_on_independent hd morphism_evaluation_at_points hZ' hu, NNReal.coe_one, one_mul] at realized_L_lipschitz
  have of_target : dist x (proj_onto_config_range Z x) ≤ dist x (proj_onto_config_range Z u) := proj_le_any_point_in_set cc x (proj_mem cc u)
  have triangular_map := dist_triangle x (x ⊞₂ proj_onto_special_set y) (proj_onto_config_range Z u)
  rw [dist_self_add_eq_norm] at triangular_map
  linarith

theorem conditional_expectation_commutation_bound {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (morphism_evaluation_at_points : DependsOn Z (I : Set pair_index_type_entropy_decomposition_determinant))
    (hZ' : DependsOn Z' (I' : Set pair_index_type_entropy_decomposition_determinant)) {x y : W.M.F} (hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I x) (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 I' y) (hN : is_nonpositive_on_special_set x)
    (hN₀ : is_nonpositive_on_special_set (proj_onto_config_range Z x)) : dist (proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z Z') (x ⊞₂ y)) (proj_onto_config_range Z x ⊞₂ proj_onto_config_range Z' y) ^ 2 ≤
      2 * dist x (proj_onto_config_range Z x) * norm_from_origin (proj_onto_special_set (proj_onto_config_range Z' y)) := by
  obtain ⟨cone, closed⟩ := config_range_nonempty_closed (X := W.M.F) (computable_pair_computable_function_closure_5_2 Z Z')
  obtain ⟨fx, sum_x_coords, -⟩ := projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed Z).1 (config_range_nonempty_closed Z).2 x
  obtain ⟨successor_x, alternating_dot_product, -⟩ := projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed Z').1 (config_range_nonempty_closed Z').2 y
  have one_point_to_k := proj_norm_decomposition (config_range_nonempty_closed Z).1 (config_range_nonempty_closed Z).2 x
  change stabilizer_of_fixed_point Z (proj_onto_config_range Z x) at fx
  change stabilizer_of_fixed_point Z' (proj_onto_config_range Z' y) at successor_x
  change inner_product_form x (proj_onto_config_range Z x) = norm_from_origin (proj_onto_config_range Z x) ^ 2 at sum_x_coords
  change inner_product_form y (proj_onto_config_range Z' y) = norm_from_origin (proj_onto_config_range Z' y) ^ 2 at alternating_dot_product
  change _ = norm_from_origin (proj_onto_config_range Z x) ^ 2 + dist x (proj_onto_config_range Z x) ^ 2 at one_point_to_k
  generalize hx₀ : proj_onto_config_range Z x = x₀ at *
  generalize hy₀ : proj_onto_config_range Z' y = y₀ at *
  have h_atom_support := fx.atom_in_empty_support morphism_evaluation_at_points
  have bounded_automorphism_family_at_y := successor_x.atom_in_empty_support hZ'
  have step₁ : norm_from_origin (proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z Z') (x ⊞₂ y)) ≤ norm_from_origin (proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z Z') (x ⊞₂ y₀)) :=
    projection_norm_leq cone closed fun u hu => hy₀ ▸ inner_product_ineq_disjoint_supports hd hZ' hN hx hy fun g J hg r left_kernel_of_one_minus_eps =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.renaming_fixes_disjoint r left_kernel_of_one_minus_eps morphism_evaluation_at_points) ω) (congrFun hg ω))
  have tail_span := distance_lower_bound_dependent hd morphism_evaluation_at_points hZ' hx bounded_automorphism_family_at_y hN (proj_mem (cone.cone_is_star_convex closed) (x ⊞₂ y₀))
  have one_point_to_pair_snd := proj_norm_decomposition cone closed (x ⊞₂ y₀)
  rw [hx₀] at tail_span
  rw [norm_add_sq_x, inner_prod_disjoint_supports hd hN hx bounded_automorphism_family_at_y] at one_point_to_pair_snd
  have step₂ : norm_from_origin (proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      norm_from_origin x₀ ^ 2 + norm_from_origin y₀ ^ 2 + 2 * dist x x₀ * norm_from_origin (proj_onto_special_set y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := norm_nonneg_normed_cone_structure_2 (proj_onto_special_set y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [proj_onto_config_range]
    rcases le_total (dist x x₀) (norm_from_origin (proj_onto_special_set y₀)) with h | h <;> nlinarith
  have norm_sum_le_inner : norm_from_origin x₀ ^ 2 + norm_from_origin y₀ ^ 2 ≤ inner_product_form (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := inner_add_le_right (x ⊞₂ y) x₀ y₀
    have h₂ := inner_add_le_right x₀ x y
    have h₃ := inner_add_le_right y₀ x y
    rw [inner_prod_disjoint_supports hd hN₀ h_atom_support hy, dist_symm_normed_cone_structure x₀, dist_symm_normed_cone_structure x₀] at h₂
    rw [dist_symm_normed_cone_structure y₀, dist_symm_normed_cone_structure y₀, dist_symm_normed_cone_structure y₀, inner_prod_disjoint_supports hd hN hx bounded_automorphism_family_at_y] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 Z Z') v} :=
    cone.box _ (fx.mono (relation_left_projection Z Z')) _ (successor_x.mono (relation_right_projection Z Z'))
  have of_target := (projection_properties_probabilistic_independence_bounds_2 cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [norm_add_sq_x, inner_prod_disjoint_supports hd hN₀ h_atom_support bounded_automorphism_family_at_y, dist_comm] at of_target
  have sq := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) step₁ 2
  rw [proj_onto_config_range] at sq ⊢
  linarith
theorem conditional_expectation_commutation_independent {Z₁ : product_finite_type → Γ'} {Z₂ : product_finite_type → Δ'} (h : Indep Z₁ Z₂) {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (morphism_evaluation_at_points : measurable_wrt Z Z₁)
    (hZ' : measurable_wrt Z' Z₂) {x y : W.M.F} (hx : stabilizer_of_fixed_point Z₁ x) (hy : stabilizer_of_fixed_point Z₂ y) (hN : is_nonpositive_on_special_set x) (hN₀ : is_nonpositive_on_special_set (proj_onto_config_range Z x)) :
    dist (proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z Z') (x ⊞₂ y)) (proj_onto_config_range Z x ⊞₂ proj_onto_config_range Z' y) ^ 2 ≤
      2 * dist x (proj_onto_config_range Z x) * norm_from_origin (proj_onto_special_set (proj_onto_config_range Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := pairwise_disjoint_renamings h
  have := conditional_expectation_commutation_bound hd (depends_on_transfer_renaming_fixed_point_projection h₁ (preserved_under_map_renaming_stabilizer_and_projections morphism_evaluation_at_points g)) (depends_on_transfer_renaming_fixed_point_projection h₂ (preserved_under_map_renaming_stabilizer_and_projections hZ' g))
    ((hx.smul g).atom_in_empty_support h₁) ((hy.smul g).atom_in_empty_support h₂) (hN.g g) (barycenter_equivariance_probabilistic_independence_bounds_2 g Z x ▸ hN₀.g g)
  rwa [← smul_add_2, ← barycenter_equivariance_probabilistic_independence_bounds_2, ← barycenter_equivariance_probabilistic_independence_bounds_2, ← smul_add_2, (canonical_projection_properties g _).1, _root_.dist_smul g,
    show computable_pair_computable_function_closure_5_2 (loc_rename g Z) (loc_rename g Z') = loc_rename g (computable_pair_computable_function_closure_5_2 Z Z') from rfl, ← barycenter_equivariance_probabilistic_independence_bounds_2, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem proj_fix_on_measurable {Z : product_finite_type → Γ} {x : W.M.F} (h : stabilizer_of_fixed_point Z x) : proj_onto_config_range Z x = x :=
  proj_of_mem_eq_self ((config_range_nonempty_closed Z).1.cone_is_star_convex (config_range_nonempty_closed Z).2) h
theorem proj_add_independent_left {Z₁ : product_finite_type → Γ} {Z₃ : product_finite_type → Θ} {Z : product_finite_type → Γ'} (h : Indep Z₁ Z₃) (morphism_evaluation_at_points : measurable_wrt Z Z₃) {x₁ u : W.M.F}
    (n₁ : is_nonpositive_on_special_set x₁) (f₁ : stabilizer_of_fixed_point Z₁ x₁) (hu : stabilizer_of_fixed_point Z₃ u) : proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ proj_onto_config_range Z u := by
  have := conditional_expectation_commutation_independent h (measurable_self Z₁) morphism_evaluation_at_points f₁ hu n₁ ((proj_fix_on_measurable f₁).symm ▸ n₁)
  rw [proj_fix_on_measurable f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem proj_add_independent_right {Z₂ : product_finite_type → Δ} {Z₃ : product_finite_type → Θ} {Z : product_finite_type → Γ'} (h : Indep Z₂ Z₃) (morphism_evaluation_at_points : measurable_wrt Z Z₃) {x₂ u : W.M.F}
    (n₂ : is_nonpositive_on_special_set x₂) (f₂ : stabilizer_of_fixed_point Z₂ x₂) (hu : stabilizer_of_fixed_point Z₃ u) : proj_onto_config_range Z (x₂ ⊞₂ u) = proj_onto_config_range Z u :=
  projection_unique_by_inner_product (config_range_nonempty_closed Z).1 (config_range_nonempty_closed Z).2 fun _ boolean_component_weight => indep_meet_join_right_absorb h n₂ f₂ hu (stabilizer_of_fixed_point.mono boolean_component_weight morphism_evaluation_at_points)
theorem proj_add_two_independent {Z₁ : product_finite_type → Γ} {Z₂ : product_finite_type → Δ} {Z₃ : product_finite_type → Θ} {Z : product_finite_type → Γ'} (h₁ : Indep Z₁ (computable_pair_computable_function_closure_5_2 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (morphism_evaluation_at_points : measurable_wrt Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : is_nonpositive_on_special_set x₁) (f₁ : stabilizer_of_fixed_point Z₁ x₁) (n₂ : is_nonpositive_on_special_set x₂) (f₂ : stabilizer_of_fixed_point Z₂ x₂)
    (hu : stabilizer_of_fixed_point Z₃ u) : proj_onto_config_range (computable_pair_computable_function_closure_5_2 Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ proj_onto_config_range Z u := by
  rw [proj_add_independent_left h₁ (fun _ _ e => morphism_evaluation_at_points _ _ (congrArg Prod.snd e)) n₁ f₁
    ((config_range_nonempty_closed _).1.box _ (f₂.mono (relation_left_projection Z₂ Z₃)) _ (hu.mono (relation_right_projection Z₂ Z₃))), proj_add_independent_right h₂ morphism_evaluation_at_points n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem instance_size_le_iff {x y : (product_finite_type → Γ) → W.M.F} : Le x y ↔ pairwise_approximate_independence 0 x y := by simp only [Le, pairwise_approximate_independence, dist_le_zero]
omit [W.IsDense] in
theorem approx_iff_eventwise {δ : ℝ} {x y : (product_finite_type → Γ) → W.M.F} : pairwise_approximate_independence δ x y ↔ ∀ E', uniform_random_variable E' → approximate_independence_bound δ x E' id (y E') :=
  ⟨fun h E' h_k_exists_2 E hE hi => h E E' (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, h_k_exists_2, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem approx_from_dist_bound {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {Z : product_finite_type → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : stabilizer_of_fixed_point Z y) {E : product_finite_type → Γ} (hE : uniform_random_variable E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : approximate_independence_bound δ x Z f y := by
  intro E' h_k_exists_2 hi'
  obtain ⟨g, rfl, keep⟩ := renaming_stabilizer_and_projections.exists_equiv_of_measurable hE h_k_exists_2 hi hi'
  rw [← _root_.dist_smul g, smul_add_2, smul_add_2, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have normalized_aeval : loc_rename g (fun ω => E ω + f (Z ω)) = fun ω => loc_rename g E ω + f (loc_rename g Z ω) := rfl
  rwa [normalized_aeval, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (product_finite_type → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← smul_sup_x, ← smul_sup_x, h E E' hE]
omit [W.IsDense] in
theorem le_const_map : Le (kernel_quotient_path_construction W : (product_finite_type → Γ) → W.M.F) (kernel_quotient_path_construction W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  rw [← (independent_gaussian_additivity ind).1, ← (independent_gaussian_additivity (shift u ind fun c => c).2).1]
  exact invariant_under_mutual_refinement (relation_composition_right (fun p : Γ × Γ => (p.1 + p.2, p.2)) (computable_pair_computable_function_closure_5_2 E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem equiv_const_map : eqv_and_measurable_structure (kernel_quotient_path_construction W : (product_finite_type → Γ) → W.M.F) := ⟨gaussian_measure_finite_type_equivalence, fun _ hE => loc_implies_of_map hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.approx_nsmul {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : product_finite_type → Γ}
    (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, iterated_covering_nonvanishing⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨v, u', iterated_covering_nonvanishing⟩)).trans ih
theorem approximate_independence_bound.box {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) {Z : product_finite_type → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : stabilizer_of_fixed_point Z y) (hy' : stabilizer_of_fixed_point Z y') (h : approximate_independence_bound δ x Z f y) : approximate_independence_bound δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(isometry_and_assoc_independent hi (hx.phi_satisfies_property E hE) (hx.eqv.holds_operator_norm_indicator_properties hE) hy hy').2,
    (isometry_and_assoc_independent ind (hx.phi_satisfies_property _ v) (hx.eqv.holds_operator_norm_indicator_properties v) hy hy').2]
  exact (shift_isometry _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.le_scale_up {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ bound_2 : ℝ≥0} (h : Le x fun E => ϱ • kernel_quotient_path_construction W E) (h_kernel_cond : ϱ ≤ bound_2) :
    Le x fun E => bound_2 • kernel_quotient_path_construction W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le h_kernel_cond
  rw [← translation_additivity, ← translation_additivity, h E E' hE]
theorem nonneg_pairing_probabilistic_independence_bounds_2 {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (hf : Le x x) {E : product_finite_type → Γ} (hE : uniform_random_variable E) {u : W.M.F}
    (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_2 u) : 0 ≤ inner_product_form (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := exists_independent_surjective Γ (hE.1.computable_pair_computable_function_closure_5_2 (image_preserves_automorphic_data I).1)
  obtain ⟨v, iterated_covering_nonvanishing⟩ := shift hD ind Prod.fst
  have triple_y_one_one_y_inv := hI.mono (relation_right_projection E (coordinate_projection_probabilistic_independence_bounds I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, hD, (indep_pair_left_component ind).symm⟩)
  have low := inner_add_le_right u (x fun ω => D ω + E ω) (x D)
  rw [dist_symm_normed_cone_structure u, dist_symm_normed_cone_structure u, dist_symm_normed_cone_structure u, inner_prod_independent_families iterated_covering_nonvanishing (hx.phi_satisfies_property _ v) (hx.eqv.holds_operator_norm_indicator_properties v) triple_y_one_one_y_inv,
    inner_prod_independent_families ind (hx.phi_satisfies_property _ hD) (hx.eqv.holds_operator_norm_indicator_properties hD) triple_y_one_one_y_inv, sum, flat, add2_comm,
    indep_meet_join_right_absorb ind (hx.phi_satisfies_property _ hD) (hx.eqv.holds_operator_norm_indicator_properties hD) ((hx.eqv.holds_operator_norm_indicator_properties hE).mono (relation_left_projection E _)) triple_y_one_one_y_inv] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem measurable_scaled_const {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) (ϱ : ℝ≥0) : stabilizer_of_fixed_point Z (ϱ • kernel_quotient_path_construction W Z) :=
  (config_range_nonempty_closed Z).1.smul ϱ _ (satisfies_probabilistic_independence_bounds_2 morphism_evaluation_at_points)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem const_map_decomposition {D : product_finite_type → Γ} {T : product_finite_type → Θ} {Z : product_finite_type → Δ} (h : Indep D T) (morphism_evaluation_at_points : measurable_wrt Z T) {a : W.M.F}
    (ha : stabilizer_of_fixed_point T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 D Z) = (a ⊞₂ ϱ • kernel_quotient_path_construction W D) ⊞₂ ϱ • kernel_quotient_path_construction W Z ∧
      a ⊞₂ ϱ • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 D Z) = ϱ • kernel_quotient_path_construction W D ⊞₂ (a ⊞₂ ϱ • kernel_quotient_path_construction W Z) := by
  have n := (loc_implies_of_map (W := W) h.1).smul ϱ
  have cubic_polynomial_log_height_main_inequality := (measurable_scaled_const (W := W) (h.2.1.pair_is_dependent morphism_evaluation_at_points) ϱ).mono morphism_evaluation_at_points
  have e₁ := (isometry_and_assoc_independent h n (measurable_scaled_const h.1 ϱ) ha cubic_polynomial_log_height_main_inequality).2
  have e₂ := (isometry_and_assoc_independent h n (measurable_scaled_const h.1 ϱ) cubic_polynomial_log_height_main_inequality ha).2
  rw [← smul_sup_x, ← (independent_gaussian_additivity (h.mono (measurable_self D) morphism_evaluation_at_points)).1, add2_comm _ a, add2_comm _ a] at e₂
  exact ⟨by rw [← e₂, e₁, add2_comm _ a], e₂.symm⟩
private theorem equiv_approx_shift_bound {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : pairwise_approximate_independence δ x fun E => ϱ • kernel_quotient_path_construction W E) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ} (t : independent_pair_structure A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 D Z)) (x A ⊞₂ ϱ • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(const_map_decomposition t.indep_pair_D_vs_AD_Z (relation_right_projection _ Z) ((hx.holds_operator_norm_indicator_properties t.proper_action_data).mono (relation_left_projection _ Z)) ϱ).1,
    (const_map_decomposition t'.indep_pair_D_vs_AD_Z (relation_right_projection _ Z) ((hx.holds_operator_norm_indicator_properties t'.proper_action_data).mono (relation_left_projection _ Z)) ϱ).1]
  exact (shift_isometry _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.pair_AD_satisfies)
theorem equiv_local_approximation {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : pairwise_approximate_independence δ x fun E => ϱ • kernel_quotient_path_construction W E)
    {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) (κ : Δ → Γ) : approximate_independence_bound (2 * δ) x Z κ (ϱ • kernel_quotient_path_construction W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := existence_polynomial_nonvanishing hE hi
  have h_shift_bound_3 := equiv_approx_shift_bound hx h t
  have move₂ := equiv_approx_shift_bound hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have T_r_determine_point : kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 (fun ω => D ω + -κ (Z ω)) Z) = kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 D Z) :=
    invariant_under_mutual_refinement (relation_composition_right (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (computable_pair_computable_function_closure_5_2 D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [T_r_determine_point, sum] at move₂
  have f₁ : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.holds_operator_norm_indicator_properties (shift hE hi κ).1).mono (relation_composition_right (fun p : Γ × Δ => p.1 + κ p.2) (computable_pair_computable_function_closure_5_2 E Z))
  have f₂ : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E Z) (x E) := (hx.holds_operator_norm_indicator_properties hE).mono (relation_left_projection E Z)
  have cubic_polynomial_log_height_main_inequality := (measurable_scaled_const (W := W) morphism_evaluation_at_points ϱ).mono (relation_right_projection E Z)
  rw [← (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z ((loc_implies_of_map t.proper_action_data_2.1).smul ϱ) (measurable_scaled_const t.proper_action_data_2.1 ϱ)
      ((config_range_nonempty_closed _).1.box _ f₁ _ cubic_polynomial_log_height_main_inequality) ((config_range_nonempty_closed _).1.box _ f₂ _ cubic_polynomial_log_height_main_inequality)).1,
    ← (const_map_decomposition t.indep_pair_D_vs_AD_Z (relation_right_projection E Z) f₁ ϱ).2, ← (const_map_decomposition t.indep_pair_D_vs_AD_Z (relation_right_projection E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem equiv_independent_smoothing_identity {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • kernel_quotient_path_construction W E) {E : product_finite_type → Γ}
    {Z : product_finite_type → Δ} (hE : uniform_random_variable E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • kernel_quotient_path_construction W Z = x E ⊞₂ ϱ • kernel_quotient_path_construction W Z :=
  dist_le_zero.1 ((equiv_local_approximation hx (instance_size_le_iff.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem convolution_rearrangement {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) {A D : product_finite_type → Γ} {Z : product_finite_type → Δ}
    {z : W.M.F} (hz : stabilizer_of_fixed_point Z z) (t : independent_pair_structure A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.holds_operator_norm_indicator_properties t.proper_action_data).mono (relation_left_projection A Z)
  have cubic_polynomial_log_height_main_inequality := hz.mono (relation_right_projection A Z)
  have n := hy.phi_satisfies_property D t.proper_action_data_2
  have successor_x := hy.eqv.holds_operator_norm_indicator_properties t.proper_action_data_2
  exact ⟨by rw [(isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n successor_x fx cubic_polynomial_log_height_main_inequality).2, add2_comm (y D)],
    by rw [add2_comm (x A), (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z n successor_x cubic_polynomial_log_height_main_inequality fx).2]⟩
set_option linter.unusedVariables false in
theorem periodicity_data_structure {x y : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) (h : Le x y) {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : stabilizer_of_fixed_point Z z) (h' : approximate_independence_bound 0 y Z f z) : approximate_independence_bound 0 x Z f z := by
  have h_shift_bound_3 : ∀ {A D : product_finite_type → Γ}, independent_pair_structure A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(convolution_rearrangement hx hy hz t).1, (convolution_rearrangement hx hy hz (t.left Prod.fst)).1, h _ _ t.pair_AD_satisfies]
  have move₂ : ∀ {A D : product_finite_type → Γ}, independent_pair_structure A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(convolution_rearrangement hx hy hz t).2, (convolution_rearrangement hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.proper_action_data_2 t.derivation_poly_independence_multi)]
  intro E hE hi
  obtain ⟨D, t⟩ := existence_polynomial_nonvanishing hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← h_shift_bound_3 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      h_shift_bound_3 (t.right f), move₂ t]
  have f₁ : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.holds_operator_norm_indicator_properties (shift hE hi f).1).mono (relation_composition_right (fun p : Γ × Δ => p.1 + f p.2) (computable_pair_computable_function_closure_5_2 E Z))
  have cubic_polynomial_log_height_main_inequality := hz.mono (relation_right_projection E Z)
  rw [← (isometry_and_assoc_independent t.indep_pair_D_vs_AD_Z (hy.phi_satisfies_property D t.proper_action_data_2) (hy.eqv.holds_operator_norm_indicator_properties t.proper_action_data_2) ((config_range_nonempty_closed _).1.box _ f₁ _ cubic_polynomial_log_height_main_inequality)
    ((config_range_nonempty_closed _).1.box _ ((hx.holds_operator_norm_indicator_properties hE).mono (relation_left_projection E Z)) _ cubic_polynomial_log_height_main_inequality)).1, comm, dist_self]
theorem Le.trans {x y z : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) (hy : eqv_and_measurable_structure y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := instance_size_le_iff.2 (approx_iff_eventwise.2 fun E hE => periodicity_data_structure hx hy h hE.1 (hz.holds_operator_norm_indicator_properties hE) (approx_iff_eventwise.1 (instance_size_le_iff.1 h') E hE))

omit [W.IsDense] in
private theorem norm_shift_bound {D V : product_finite_type → Γ} (hD : uniform_random_variable D) (hV : Loc V) (hD' : uniform_random_variable fun ω => D ω + V ω) :
    dist (kernel_quotient_path_construction W fun ω => D ω + V ω) (kernel_quotient_path_construction W D) ≤ 2 * √(H V) := by
  have pair_multiset_count : H (computable_pair_computable_function_closure_5_2 (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (entropy_monotone_deterministic_map (hD.1.computable_pair_computable_function_closure_5_2 hV) (relation_composition_right (fun p : Γ × Γ => (p.1 + p.2, p.1)) (computable_pair_computable_function_closure_5_2 D V))).trans (entropy_subadditivity_joint hD.1 hV)
  have T_r_determine_point : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (computable_pair_computable_function_closure_5_2 (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := dist_bound_via_join_entropy (W := W) hD'.1 hD.1
  rw [T_r_determine_point] at this
  linarith
theorem cell_lifting_data {δ : ℝ} {x : (product_finite_type → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : pairwise_approximate_independence δ x fun E => ϱ • kernel_quotient_path_construction W E)
    {E₁ E₂ : product_finite_type → Γ} (h₁ : uniform_random_variable E₁) (h₂ : uniform_random_variable E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := exists_independent_surjective Γ (h₁.1.computable_pair_computable_function_closure_5_2 h₂.1)
  obtain ⟨hD', iterated_covering_nonvanishing⟩ := shift hD ind fun p => p.1 - p.2
  have of_target := norm_shift_bound (W := W) hD ((h₁.1.computable_pair_computable_function_closure_5_2 h₂.1).comp fun p => p.1 - p.2) hD'
  have h_shift_bound_3 := h E₁ D (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₁, hD, (indep_pair_left_component ind).symm⟩)
  have move₂ := h E₂ _ (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨h₂, hD', (indep_pair_right_component iterated_covering_nonvanishing).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • kernel_quotient_path_construction W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • kernel_quotient_path_construction W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (shift_isometry _ _ _ _).trans (by
      rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
      exact mul_le_mul_of_nonneg_left of_target ϱ.2)
  have cancel := (isometry_and_assoc_independent ind ((loc_implies_of_map (W := W) hD.1).smul ϱ) (measurable_scaled_const hD.1 ϱ)
    ((hx.holds_operator_norm_indicator_properties h₁).mono (relation_left_projection E₁ E₂)) ((hx.holds_operator_norm_indicator_properties h₂).mono (relation_right_projection E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, add2_comm _ (x E₁), add2_comm _ (x E₂)]
  have h_triangle_left := dist_triangle_left (x E₁ ⊞₂ ϱ • kernel_quotient_path_construction W D) (x E₂ ⊞₂ ϱ • kernel_quotient_path_construction W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • kernel_quotient_path_construction W D)
  have dist_triangle4_bound := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • kernel_quotient_path_construction W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • kernel_quotient_path_construction W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • kernel_quotient_path_construction W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • kernel_quotient_path_construction W D)
  have h_dist_swap := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem le_variance_inequality {δ : ℝ} {q : (product_finite_type → Γ) → W.M.F} (hq : eqv_and_measurable_structure q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • kernel_quotient_path_construction W E) {Z : product_finite_type → Δ}
    (morphism_evaluation_at_points : Loc Z) {f : Δ → Γ} (hf : uniform_random_variable (f ∘ Z)) {y : W.M.F} (hy : stabilizer_of_fixed_point Z y) (h' : approximate_independence_bound δ q Z f y) :
    norm_from_origin (q (f ∘ Z)) ^ 2 - δ * norm_from_origin (q (f ∘ Z)) ≤ inner_product_form (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := exists_independent_surjective Γ morphism_evaluation_at_points
  obtain ⟨hS, iterated_covering_nonvanishing⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.indep_exists_block ind
  have scale_integer_matrix : stabilizer_of_fixed_point Z (q (f ∘ Z)) := (hq.eqv.holds_operator_norm_indicator_properties hf).mono (relation_composition_right f Z)
  have flat := h (f ∘ Z) E (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hf, hE, (ind.mono (measurable_self E) (relation_composition_right f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : norm_from_origin s = norm_from_origin (q (f ∘ Z)) := hs ▸ equiv_map_constant_on hq.eqv hS hf
  have low := inner_add_le_right s s y
  have greedy_orthogonal_outside : inner_product_form s y = 0 := hs ▸ inner_prod_independent_families iterated_covering_nonvanishing (hq.phi_satisfies_property _ hS) (hq.eqv.holds_operator_norm_indicator_properties hS) hy
  have realized_L_lipschitz := (bregman_one_sided_lipschitz s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (norm_nonneg_normed_cone_structure_2 s))
  rw [dist_self_eq_norm_sq, greedy_orthogonal_outside, norm] at low
  rw [norm] at realized_L_lipschitz
  have up := inner_add_le_right (q E ⊞₂ y) s (ϱ • kernel_quotient_path_construction W E)
  have off : ∀ v : W.M.F, stabilizer_of_fixed_point Z v → sieve_parameter_conditions (B.top W) (B.int_neg_primrec W) v := fun v boolean_component_weight =>
    (B.H_dominates_image.step_decomposition_iff v).1 (partition_block.transform_vanishes_when_s_zero (boolean_component_weight.sqrt_2 hB'))
  have eval_with_bound : sieve_parameter_conditions (B.top W) (B.int_neg_primrec W) (q E ⊞₂ y) :=
    sieve_parameter_conditions.box B.H_dominates_image ((B.H_dominates_image.step_decomposition_iff _).1 (partition_block.implies_top_relation ((hq.eqv.holds_operator_norm_indicator_properties hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, sieve_parameter_conditions.inner_add_le_right (dist_zero_scalar_mul B.H_dominates_image ϱ) ((off _ scale_integer_matrix).subrelation_scalar_mult ϱ) (eval_with_bound.subrelation_scalar_mult ϱ),
    indep_meet_join_right_absorb ind (hq.phi_satisfies_property E hE) (hq.eqv.holds_operator_norm_indicator_properties hE) hy scale_integer_matrix, dist_symm_normed_cone_structure _ s, dist_symm_normed_cone_structure y] at up
  linarith
theorem equiv_entropy_bound {δ : ℝ} {y q : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (hq : eqv_and_measurable_structure q) (h : pairwise_approximate_independence δ y q) {E : product_finite_type → Γ} (hE : uniform_random_variable E) :
    norm_from_origin (y E) ≤ norm_from_origin (q E) + norm_from_origin (proj_onto_special_set (y E)) + δ := by
  obtain ⟨E', h_k_exists_2, ind⟩ := exists_independent_surjective Γ hE.1
  obtain ⟨hS, alg_indep_product_family⟩ := shift hE ind.symm fun c => c
  have h_indep_sum : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift h_k_exists_2 ind fun c => c).2.symm
  have n := hq.phi_satisfies_property E' h_k_exists_2
  have scale_integer_matrix := hq.eqv.holds_operator_norm_indicator_properties h_k_exists_2
  have cond_exp_invariant_under_equivalence : ∀ v : W.M.F, stabilizer_of_fixed_point (fun ω => E ω + E' ω) v → pointwise_stabilizer (proj_onto_config_range E v) := fun v boolean_component_weight => by
    rw [cond_exp_independent_is_unconditional h_indep_sum boolean_component_weight]
    exact fun g => (canonical_projection_properties g v).2
  have key := computable_binary_composition_computable_function_closure_5 special_set_nonempty_closed_probabilistic_independence_bounds_2.1 special_set_nonempty_closed_probabilistic_independence_bounds_2.2 (config_range_nonempty_closed E).1 (config_range_nonempty_closed E).2 (config_range_nonempty_closed fun ω => E ω + E' ω).1
    (config_range_nonempty_closed _).2 cond_exp_invariant_under_equivalence (q E' ⊞₂ y E)
  change norm_from_origin (proj_onto_config_range E _) ^ 2 + norm_from_origin (proj_onto_config_range _ _) ^ 2 ≤ _ + norm_from_origin (proj_onto_special_set _) ^ 2 at key
  rw [proj_add_independent_right ind (measurable_self E) n scale_integer_matrix (hy.holds_operator_norm_indicator_properties hE), proj_fix_on_measurable (hy.holds_operator_norm_indicator_properties hE), (norm_and_null_independent_shift ind n scale_integer_matrix (hy.holds_operator_norm_indicator_properties hE)).1,
    norm_add_sq_x, inner_prod_independent_families ind n scale_integer_matrix (hy.holds_operator_norm_indicator_properties hE), equiv_map_constant_on hq.eqv h_k_exists_2 hE] at key
  have realized_L_lipschitz := (proj_lipschitz_one_convex_geometry_busemann ((config_range_nonempty_closed (X := W.M.F) fun ω => E ω + E' ω).1.cone_is_star_convex (config_range_nonempty_closed _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (proj_onto_config_range _ _) (proj_onto_config_range _ _) ≤ _ at realized_L_lipschitz
  have of_target := h E E' (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hE, h_k_exists_2, ind.symm⟩)
  rw [add2_comm _ (q E'), add2_comm _ (q E')] at of_target
  rw [proj_add_independent_right alg_indep_product_family.symm (measurable_self _) n scale_integer_matrix (hy.holds_operator_norm_indicator_properties hS), proj_fix_on_measurable (hy.holds_operator_norm_indicator_properties hS), NNReal.coe_one, one_mul] at realized_L_lipschitz
  have triangular_map := dist_triangle (y fun ω => E ω + E' ω) (proj_onto_config_range (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have T_r_determine_point := equiv_map_constant_on hy hS hE
  have short : norm_from_origin (proj_onto_config_range (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ norm_from_origin (q E) + norm_from_origin (proj_onto_special_set (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (norm_nonneg_normed_cone_structure_2 (q E)) (norm_nonneg_normed_cone_structure_2 (proj_onto_special_set (y E)))])
      (add_nonneg (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)) |>.2
  change norm_from_origin _ ≤ _ + norm_from_origin _ at triangular_map
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
