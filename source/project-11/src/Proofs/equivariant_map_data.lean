module

public import Proofs.swap_isometry_equidistant
public import Proofs.dual_module_eventually_fixing
import Proofs.bilinear_form_dual_pair
import Proofs.orthogonal_partial_sums
import Proofs.equiv_addition_rearrangement
import Proofs.row_update_invariants
import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K}
structure full_equivalence_data (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) where
  F : finsupp_zmod_p p → M.F
  H : monic_homogeneous_degree_condition p → M.F
  module_map_equiv : ∀ (g : eventually_basis_fixing_subgroup p) d, d ≠ 0 → a.to_module_map g (F d) = F (g.1 d)
  module_map_eq : ∀ (g : eventually_basis_fixing_subgroup p) φ, is_nonzero_vanishing_eventually p φ → a.to_module_map g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_nnreal_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_nnreal_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).step_mean = 0
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (F (e p 0)) (H (dual_eval_map p 0))
  inner_product_zero : inner_product_form (F (e p 0)) (F (e p 1)) = 0
  inner_product_zero_2 : inner_product_form (F (e p 0)) (H (dual_eval_map p 1)) = 0
  orthogonality_eq : inner_product_form (H (dual_eval_map p 0)) (H (dual_eval_map p 1)) = 0
  f_add_d_shifts_under_independent_pair : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  h_entropy_sum_eq : H (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ H (dual_eval_map p 1) = H (dual_eval_map p 0) ⊞₂ H (dual_eval_map p 1)
structure single_map_equivalence_data (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) where
  F : finsupp_zmod_p p → M.F
  module_map_equiv : ∀ (g : eventually_basis_fixing_subgroup p) d, d ≠ 0 → a.to_module_map g (F d) = F (g.1 d)
  F_nnreal_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).step_mean = 0
  inner_product_zero : inner_product_form (F (e p 0)) (F (e p 1)) = 0
  f_add_d_shifts_under_independent_pair : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace full_equivalence_data
abbrev f (X : full_equivalence_data a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : full_equivalence_data a) (i : ℕ) : M.F := X.H (dual_eval_map p i)
abbrev pairwise_condition_abbreviation (X : full_equivalence_data a) (i : ℕ) (z : M.F) : Prop := step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (X.f i) (X.h i) z
def Eqv (X Y : full_equivalence_data a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def all_four_evals_vanish (X Y : full_equivalence_data a) : Prop :=
  Y.pairwise_condition_abbreviation 0 (X.f 0) ∧ Y.pairwise_condition_abbreviation 0 (X.h 0) ∧ Y.pairwise_condition_abbreviation 0 (X.f 1) ∧ Y.pairwise_condition_abbreviation 0 (X.h 1)
def midpoint_def (X : full_equivalence_data a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (one_point_to_finsupp s) ⊞₂ X.H (one_point_to_dual s))
abbrev f_zero_distance (X Y : full_equivalence_data a) : ℝ := inner_product_form (X.f 0) (Y.f 0)
def V (X : full_equivalence_data a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : full_equivalence_data a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : full_equivalence_data a}

section sum_elimination_family_construction
open orthogonal_partial_sums_bilinear_forms
variable {u v : finsupp_zmod_p p} {φ ψ : monic_homogeneous_degree_condition p}
private theorem f_eval_via_action (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (i : ℕ) : a.to_module_map g (X.f i) = X.F (g.1 (e p i)) :=
  X.module_map_equiv g _ (basis_ne_zero_x i)
private theorem h_eval_via_action (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (i : ℕ) : a.to_module_map g (X.h i) = X.H (finite_support_shift g (dual_eval_map p i)) :=
  X.module_map_eq g _ (dual_basis_finite_support i)
private structure row_op_closed_property (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (g : eventually_basis_fixing_subgroup p) (u v : finsupp_zmod_p p) (φ ψ : monic_homogeneous_degree_condition p) : Prop where
  f₀ : ∀ X : full_equivalence_data a, X.F u = a.to_module_map g (X.f 0)
  f₁ : ∀ X : full_equivalence_data a, X.F v = a.to_module_map g (X.f 1)
  h₀ : ∀ X : full_equivalence_data a, X.H φ = a.to_module_map g (X.h 0)
  h₁ : ∀ X : full_equivalence_data a, X.H ψ = a.to_module_map g (X.h 1)
private theorem exists_equiv_data (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (h : dual_pair_separation u v φ ψ) : ∃ g, row_op_closed_property a g u v φ ψ := by
  have normed : dual_pair_separation u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.vanishing_eventually.smul (inv_ne_zero h.nonzero_condition), h.h_nonzero_vanishing.smul (inv_ne_zero h.h_psi_ne_zero), by simp [h.nonzero_condition], by simp [h.h_psi_ne_zero],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.extends_to_linear_map (by simp [h.nonzero_condition]) (by simp [h.h_psi_ne_zero])
  exact ⟨g, fun X => by rw [f_eval_via_action, e₀], fun X => by rw [f_eval_via_action, e₁],
    fun X => by rw [h_eval_via_action, s₀, X.H_nnreal_smul _ _ (inv_ne_zero h.nonzero_condition)],
    fun X => by rw [h_eval_via_action, s₁, X.H_nnreal_smul _ _ (inv_ne_zero h.h_psi_ne_zero)]⟩
private theorem map_preserves_pairing_combined_element_construction (g : eventually_basis_fixing_subgroup p) (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y := preserves_distance_matroid_filtration_valuation _ _ x y
private theorem action_preserves_triple_relation (g : eventually_basis_fixing_subgroup p) {x y z : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x y z) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (a.to_module_map g x) (a.to_module_map g y) (a.to_module_map g z) := (isometry_preserves_ternary_relation_iff _ _).2 h
private theorem exists_g_for_nonzero_u (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (hu : u ≠ 0) : ∃ g, ∀ X : full_equivalence_data a, X.F u = a.to_module_map g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := nonzero_vector_extends_to_cross_ratio hu
  exact (exists_equiv_data a fr).imp fun _ m => m.f₀
private theorem exists_g_for_valid_phi (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (hφ : is_nonzero_vanishing_eventually p φ) :
    ∃ g, ∀ X : full_equivalence_data a, X.H φ = a.to_module_map g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := nonzero_functional_extends_to_cross_ratio hφ
  exact (exists_equiv_data a fr).imp fun _ m => m.h₀
private theorem exists_g_for_u_and_phi (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (hφ : is_nonzero_vanishing_eventually p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : full_equivalence_data a, X.F u = a.to_module_map g (X.f 0) ∧ X.H φ = a.to_module_map g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := exists_dual_and_vector hφ h
  exact (exists_equiv_data a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end sum_elimination_family_construction
open orthogonal_partial_sums_bilinear_forms

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := exists_g_for_nonzero_u a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := exists_g_for_valid_phi a hφ
  rw [m, m, h.2]
theorem f_h_orthogonality_nonzero_coeff (X : full_equivalence_data a) {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ d ≠ 0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := exists_g_for_u_and_phi a hφ h
  rw [(m X).1, (m X).2]
  exact (isometry_preserves_relation_iff _ _).2 X.H_dominates_image
theorem f_d_valuation_zero (X : full_equivalence_data a) {d} (hd : d ≠ 0) : (X.F d).step_mean = 0 := by
  obtain ⟨g, m⟩ := exists_g_for_nonzero_u a hd
  rw [m]
  exact (isometry_preserves_component _ _ _).trans X.mean
theorem eval_H_decompose (X : full_equivalence_data a) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : (X.H φ).step_mean = 0 := by
  obtain ⟨d, hd⟩ := nonzero_functional_nonvanishing_point hφ
  rw [(X.f_h_orthogonality_nonzero_coeff hφ hd).step_mean, X.f_d_valuation_zero fun e => hd (by simp [e]), neg_zero]
theorem square_of_F_d (X : full_equivalence_data a) {d} (hd : d ≠ 0) : norm_from_origin (X.F d) = norm_from_origin (X.f 0) := by
  obtain ⟨g, m⟩ := exists_g_for_nonzero_u a hd
  rw [m]
  exact isometry_preserves_norm_probabilistic_independence_bounds_2 _ _ _
theorem h_phi_norm_eq_f_zero (X : full_equivalence_data a) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : norm_from_origin (X.H φ) = norm_from_origin (X.f 0) := by
  obtain ⟨d, hd⟩ := nonzero_functional_nonvanishing_point hφ
  rw [(X.f_h_orthogonality_nonzero_coeff hφ hd).F_variance_equals_norm, X.square_of_F_d fun e => hd (by simp [e])]

private theorem exists_special_element_bounded_linear_combination_extremality (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) : ∃ g, row_op_closed_property a g (e p 1) (e p 0) (dual_eval_map p 1) (dual_eval_map p 0) :=
  exists_equiv_data a (coordinate_dual_pair_exists one_ne_zero)
private theorem f_one_h_zero_pairing_vanishes (X : full_equivalence_data a) : inner_product_form (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := exists_special_element_bounded_linear_combination_extremality a
  rw [f, h, m.f₀, m.h₁, map_preserves_pairing_combined_element_construction, X.inner_product_zero_2]
theorem equiv_relation_reflexive (X : full_equivalence_data a) : all_four_evals_vanish X X :=
  ⟨X.H_dominates_image.mirror_point_n, X.H_dominates_image.mirror_point_n_prime,
    (X.H_dominates_image.step_decomposition_iff _).2 (by rw [dist_symm_normed_cone_structure _ (X.F _), X.inner_product_zero, X.f_one_h_zero_pairing_vanishes, add_zero]),
    (X.H_dominates_image.step_decomposition_iff _).2 (by rw [dist_symm_normed_cone_structure _ (X.F _), X.inner_product_zero_2, dist_symm_normed_cone_structure, X.orthogonality_eq, add_zero])⟩
private theorem all_four_evals_vanish.equiv_implies_orthogonality (h : all_four_evals_vanish X Y) {u v φ ψ} (fr : dual_pair_separation u v φ ψ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.F u) (Y.H φ) (X.F u) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.F u) (Y.H φ) (X.H φ) ∧
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.F u) (Y.H φ) (X.F v) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := exists_equiv_data a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨action_preserves_triple_relation g h.1, action_preserves_triple_relation g h.2.1, action_preserves_triple_relation g h.2.2.1, action_preserves_triple_relation g h.2.2.2⟩
theorem all_four_evals_vanish.symm (h : all_four_evals_vanish X Y) : all_four_evals_vanish Y X := by
  have of_target := symmetric_relation_transfer X.H_dominates_image Y.H_dominates_image h.1 h.2.1
  have swap_two_variables := h.equiv_implies_orthogonality (coordinate_dual_pair_exists one_ne_zero)
  have tail_span := symmetric_relation_transfer X.H_dominates_image (Y.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support 1) (by simp)) swap_two_variables.2.2.1 swap_two_variables.2.2.2
  exact ⟨of_target.1, of_target.2, tail_span.1, tail_span.2⟩
theorem all_four_evals_vanish.congr {X' Y'} (h : all_four_evals_vanish X Y) (hX : Eqv X X') (hY : Eqv Y Y') : all_four_evals_vanish X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (basis_ne_zero_x 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (dual_basis_finite_support 1)
  rw [all_four_evals_vanish, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem all_four_evals_vanish.equiv_f_v_orthogonality (h : all_four_evals_vanish X Y) {d φ v} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) (boolean_component_weight : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_dual_for_vanishing_vector hφ hd boolean_component_weight hf
    exact (h.equiv_implies_orthogonality fr).2.2.1
  · obtain ⟨_, _, fr⟩ := exists_dual_and_vector hφ hd
    rw [X.F_nnreal_smul c d (left_ne_zero_of_smul boolean_component_weight)]
    exact (h.equiv_implies_orthogonality fr).1
theorem all_four_evals_vanish.equiv_h_psi_orthogonality (h : all_four_evals_vanish X Y) {d φ ψ} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_vector_for_vanishing_functional hφ hd hψ hf
    exact (h.equiv_implies_orthogonality fr).2.2.2
  · obtain ⟨_, _, fr⟩ := exists_dual_and_vector hφ hd
    rw [X.H_nnreal_smul c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.equiv_implies_orthogonality fr).2.1
theorem norm_squared_formula_bounded_linear_combination_extremality (X : full_equivalence_data a) (ι : ℕ ↪ ℕ) (n) :
    norm_from_origin (partial_swap_sum (fun i => X.f (ι i)) n) ^ 2 = norm_from_origin (X.f 0) ^ 2 * n ∧
      norm_from_origin (partial_swap_sum (fun i => X.h (ι i)) n) ^ 2 = norm_from_origin (X.f 0) ^ 2 * n := by
  have H_dominates_image : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f (ι i)) (X.h (ι i)) := fun i => X.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support _) (by simp)
  have fr : ∀ {i k}, i < k → dual_pair_separation (e p (ι k)) (e p (ι i)) (dual_eval_map p (ι k)) (dual_eval_map p (ι i)) :=
    fun hik => coordinate_dual_pair_exists (ι.injective.ne hik.ne')
  refine ⟨partial_sum_norm_squared_formula H_dominates_image (fun i => X.square_of_F_d (basis_ne_zero_x _)) (fun i k hik => ?_) n,
    partial_sum_norm_squared_formula (fun i => (H_dominates_image i).symm) (fun i => X.h_phi_norm_eq_f_zero (dual_basis_finite_support _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := exists_equiv_data a (fr hik)
    exact ⟨(H_dominates_image k).index_map_fin3_to_fin7 (X.equiv_relation_reflexive.equiv_implies_orthogonality (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, map_preserves_pairing_combined_element_construction, X.inner_product_zero]⟩
  · obtain ⟨g, m⟩ := exists_equiv_data a (fr hik)
    exact ⟨((H_dominates_image k).index_map_fin3_to_fin7 (X.equiv_relation_reflexive.equiv_implies_orthogonality (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, map_preserves_pairing_combined_element_construction, X.orthogonality_eq]⟩

private theorem cross_pairing_nonpositive (X Y : full_equivalence_data a) : (inner_product_form (X.f 1) (Y.f 0) ≤ 0 ∧ inner_product_form (X.f 1) (Y.h 0) ≤ 0) ∧
    inner_product_form (X.h 1) (Y.f 0) ≤ 0 ∧ inner_product_form (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => exists_equiv_data a (coordinate_dual_pair_exists (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.norm_squared_formula_bounded_linear_combination_extremality nat_succ_embedding n).1.le
  have hyps := fun n => (X.norm_squared_formula_bounded_linear_combination_extremality nat_succ_embedding n).2.le
  refine ⟨⟨sublinear_norm_implies_nonpositive (ξ := Y.f 0) lines fun i => ?_, sublinear_norm_implies_nonpositive (ξ := Y.h 0) lines fun i => ?_⟩,
    sublinear_norm_implies_nonpositive (ξ := Y.f 0) hyps fun i => ?_, sublinear_norm_implies_nonpositive (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← map_preserves_pairing_combined_element_construction (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← map_preserves_pairing_combined_element_construction (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← map_preserves_pairing_combined_element_construction (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← map_preserves_pairing_combined_element_construction (g i), ← (m i).h₁, ← (m i).h₀]; rfl
private structure pairing_pattern_structure (X Y : full_equivalence_data a) (u v : finsupp_zmod_p p) (φ ψ : monic_homogeneous_degree_condition p) : Prop where
  commutation_relation_with_lifting : inner_product_form (X.F u) (Y.F u) = f_zero_distance X Y
  smooth_function_bound_prop : inner_product_form (X.F u) (Y.H φ) = -f_zero_distance X Y
  HF : inner_product_form (X.H φ) (Y.F u) = -f_zero_distance X Y
  HH : inner_product_form (X.H φ) (Y.H φ) = f_zero_distance X Y
  pairing_orthogonality_2 : inner_product_form (X.F v) (Y.F u) = 0
  pairing_orthogonality_3 : inner_product_form (X.F v) (Y.H φ) = 0
  pairing_orthogonality : inner_product_form (X.H ψ) (Y.F u) = 0
  h_inner_product_zero : inner_product_form (X.H ψ) (Y.H φ) = 0
private theorem all_four_evals_vanish.sign_type_from_embedding (h : all_four_evals_vanish X Y) {u v φ ψ} (fr : dual_pair_separation u v φ ψ) : pairing_pattern_structure X Y u v φ ψ := by
  obtain ⟨g, m⟩ := exists_equiv_data a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := cross_pairing_nonpositive X Y
  have k₁ := (Y.H_dominates_image.step_decomposition_iff _).1 h.1
  have k₂ := (Y.H_dominates_image.step_decomposition_iff _).1 h.2.1
  have k₃ := (Y.H_dominates_image.step_decomposition_iff _).1 h.2.2.1
  have k₄ := (Y.H_dominates_image.step_decomposition_iff _).1 h.2.2.2
  have h5_witness := (X.H_dominates_image.step_decomposition_iff _).1 h.symm.1
  rw [dist_symm_normed_cone_structure _ (X.F _), dist_symm_normed_cone_structure _ (X.H _)] at h5_witness
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, map_preserves_pairing_combined_element_construction] <;> linarith
theorem all_four_evals_vanish.f_f_invariant_under_relation (h : all_four_evals_vanish X Y) {d} (hd : d ≠ 0) : inner_product_form (X.F d) (Y.F d) = f_zero_distance X Y := by
  obtain ⟨_, _, _, fr⟩ := nonzero_vector_extends_to_cross_ratio hd
  exact (h.sign_type_from_embedding fr).commutation_relation_with_lifting
theorem all_four_evals_vanish.h_h_invariant_under_relation (h : all_four_evals_vanish X Y) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : inner_product_form (X.H φ) (Y.H φ) = f_zero_distance X Y := by
  obtain ⟨_, _, _, fr⟩ := nonzero_functional_extends_to_cross_ratio hφ
  exact (h.sign_type_from_embedding fr).HH
theorem all_four_evals_vanish.f_h_cross_invariant (h : all_four_evals_vanish X Y) {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (hd : d ≠ 0) :
    inner_product_form (X.F d) (Y.H φ) = if φ d = 0 then 0 else -f_zero_distance X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := exists_nonvanishing_extension hφ hd h₀
    exact (h.sign_type_from_embedding fr).pairing_orthogonality_3
  · obtain ⟨_, _, fr⟩ := exists_dual_and_vector hφ h₀
    exact (h.sign_type_from_embedding fr).smooth_function_bound_prop
theorem all_four_evals_vanish.f_f_vanishes_independent (h : all_four_evals_vanish X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    inner_product_form (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := indep_implies_cross_ratio huv
  exact (h.sign_type_from_embedding fr.symm).pairing_orthogonality_2
theorem all_four_evals_vanish.h_h_vanishes_independent (h : all_four_evals_vanish X Y) {φ ψ} (hφ : is_nonzero_vanishing_eventually p φ) (hψ : is_nonzero_vanishing_eventually p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : inner_product_form (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := dual_indep_implies_cross_ratio hφ hψ huv
  exact (h.sign_type_from_embedding fr.symm).h_inner_product_zero
private theorem smul_preserves_sup (g : eventually_basis_fixing_subgroup p) (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem f_sum_span_invariant (X : full_equivalence_data a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine span_join_sum_eq_span_join (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => add2_comm _ _)
    (fun c u v hc => by rw [X.F_nnreal_smul c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := indep_implies_cross_ratio huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.extends_to_linear_map h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (dual_eval_map p 0) e
  rw [← map_add, ← X.module_map_equiv g _ ne, ← f_eval_via_action, ← f_eval_via_action, ← smul_preserves_sup, ← smul_preserves_sup, X.f_add_d_shifts_under_independent_pair]
theorem h_sum_span_invariant (X : full_equivalence_data a) {u v u' v'} (hu : is_nonzero_vanishing_eventually p u) (boolean_component_weight : is_nonzero_vanishing_eventually p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine span_join_sum_eq_span_join (P := eventually_vanishing_submodule_orthogonal_partial_sums_bilinear_forms_2 p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => add2_comm _ _)
    (fun c u v hc => by rw [X.H_nnreal_smul c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 boolean_component_weight.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := dual_indep_implies_cross_ratio ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.extends_to_linear_map h₁ h₂
  have fin : is_nonzero_vanishing_eventually p (dual_eval_map p 0 + dual_eval_map p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (probabilistic_independence_bounds.e p 0),
    (eventually_vanishing_submodule_orthogonal_partial_sums_bilinear_forms_2 p).add_mem (dual_basis_finite_support 0).2 (dual_basis_finite_support 1).2⟩
  rw [← LinearMap.add_comp, ← X.module_map_eq g _ fin, ← h_eval_via_action, ← h_eval_via_action, ← smul_preserves_sup, ← smul_preserves_sup, X.h_entropy_sum_eq]
private theorem framed_pair_orthogonality (X : full_equivalence_data a) {u v φ ψ} (fr : dual_pair_separation u v φ ψ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (X.F u) (X.H φ) z → step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (X.F v) (X.H ψ) z →
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.f_h_orthogonality_nonzero_coeff fr.vanishing_eventually fr.nonzero_condition
  have o₂ := X.f_h_orthogonality_nonzero_coeff fr.h_nonzero_vanishing fr.h_psi_ne_zero
  obtain ⟨k₁, k₂⟩ := (X.equiv_relation_reflexive.equiv_implies_orthogonality fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.triple_relation_sum_preservation o₁ k₁ k₂ h₂ h₁⟩
theorem v_and_v_prime_orthogonal (X : full_equivalence_data a) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair X.V X.V' := (X.framed_pair_orthogonality (coordinate_dual_pair_exists zero_ne_one)).1
theorem character_vanishing_pairing (X : full_equivalence_data a) {χ : monic_homogeneous_degree_condition p} (hχ : χ = 0 ∨ is_nonzero_vanishing_eventually p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F v) (X.H ψ) S) {v ψ} (boolean_component_weight : χ v = 0)
    (hψ : is_nonzero_vanishing_eventually p ψ) (h' : ψ v ≠ 0) : inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (X.F v) = 0 ∧ inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := exists_periodic_extremal_path hχ hψ h'
  have tail_span : ∀ i, inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (X.f (i + N)) = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (X.F v) ∧
      inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (X.h (i + N)) = -inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' boolean_component_weight fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (dual_basis_finite_support (i + N)) (by simp)
    constructor <;> linarith
  have le := sublinear_norm_implies_nonpositive (ξ := step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (fun n => (X.norm_squared_formula_bounded_linear_combination_extremality (addRightEmbedding N) n).1.le)
    fun i => ((dist_symm_normed_cone_structure _ _).trans (tail_span i).1).ge
  have ge := sublinear_norm_implies_nonpositive (ξ := step_function_structure_entropy_decomposition_determinant.ite_one_zero S) (fun n => (X.norm_squared_formula_bounded_linear_combination_extremality (addRightEmbedding N) n).2.le)
    fun i => ((dist_symm_normed_cone_structure _ _).trans (tail_span i).2).ge
  have k : _ + _ = _ := h v ψ boolean_component_weight hψ h'
  constructor <;> linarith

theorem point_subspaces_orthogonal (X : full_equivalence_data a) {s t} (h : s ≠ t) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.midpoint_def s) (X.midpoint_def t) := by
  have fr := cross_ratio_distinct_ne h
  obtain ⟨k₁, k₂⟩ := (X.equiv_relation_reflexive.equiv_implies_orthogonality fr.symm).2.2
  have := (X.f_h_orthogonality_nonzero_coeff fr.h_nonzero_vanishing fr.h_psi_ne_zero).symm.box (X.f_h_orthogonality_nonzero_coeff fr.vanishing_eventually fr.nonzero_condition) k₁.symm k₂.symm
  rw [add2_comm (X.H _)] at this
  exact this.smul _
private theorem all_four_evals_vanish.framed_pair_diagonal_sum_pairing (h : all_four_evals_vanish X Y) {u v φ ψ} (fr : dual_pair_separation u v φ ψ) :
    inner_product_form (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * f_zero_distance X Y ∧ inner_product_form (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * f_zero_distance X Y) := by
  have set_def := X.f_h_orthogonality_nonzero_coeff fr.h_nonzero_vanishing fr.h_psi_ne_zero
  have orthogonality_nonzero_2 := Y.f_h_orthogonality_nonzero_coeff fr.vanishing_eventually fr.nonzero_condition
  have orthogonality_nonzero := Y.f_h_orthogonality_nonzero_coeff fr.h_nonzero_vanishing fr.h_psi_ne_zero
  have frac_ring_symm := (set_def.index_map_fin3_to_fin7 (X.equiv_relation_reflexive.equiv_implies_orthogonality fr.symm).2.2.1).symm
  obtain ⟨equiv_implies_orth, h_second, h_orthogonality_2, h_orthogonality⟩ := h.symm.equiv_implies_orthogonality fr.symm
  have t := h.sign_type_from_embedding fr
  have t' := h.sign_type_from_embedding fr.symm
  constructor
  · rw [sieve_parameter_conditions.equiv_addition_expansion set_def.symm orthogonality_nonzero.symm frac_ring_symm (set_def.index_map_fin3_to_fin7 h_orthogonality_2).symm (set_def.index_map_fin3_to_fin7 h_second).symm
      (orthogonality_nonzero.index_map_fin3_to_fin7 (h.equiv_implies_orthogonality fr.symm).2.2.1).symm (orthogonality_nonzero.index_map_fin3_to_fin7 (Y.equiv_relation_reflexive.equiv_implies_orthogonality fr.symm).2.2.1).symm
      (orthogonality_nonzero.index_map_fin3_to_fin7 (h.equiv_implies_orthogonality fr.symm).2.1).symm, t.commutation_relation_with_lifting, t.pairing_orthogonality, t'.pairing_orthogonality_3, t'.HH]
    ring
  · rw [sieve_parameter_conditions.equiv_addition_expansion set_def.symm orthogonality_nonzero_2.symm frac_ring_symm (set_def.index_map_fin3_to_fin7 equiv_implies_orth).symm (set_def.index_map_fin3_to_fin7 h_orthogonality).symm
      (orthogonality_nonzero_2.index_map_fin3_to_fin7 (h.equiv_implies_orthogonality fr).1).symm (orthogonality_nonzero_2.index_map_fin3_to_fin7 (Y.equiv_relation_reflexive.equiv_implies_orthogonality fr).2.2.1).symm
      (orthogonality_nonzero_2.index_map_fin3_to_fin7 (h.equiv_implies_orthogonality fr).2.2.2).symm, t'.pairing_orthogonality_2, t'.HF, t.smooth_function_bound_prop, t.h_inner_product_zero]
    ring
private theorem section_index_decomposition (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : full_equivalence_data a,
    X.V = X.F (one_point_to_finsupp s) ⊞₂ X.F (one_point_to_finsupp t) ∧ X.V' = X.H (one_point_to_dual t) ⊞₂ X.H (one_point_to_dual s) := by
  have fr : dual_pair_separation (e p 0) (e p 1) (dual_eval_map p 0) (dual_eval_map p 1) := coordinate_dual_pair_exists zero_ne_one
  have fin : ∀ (c : ZMod p) (X : full_equivalence_data a), X.V = X.F (one_point_to_finsupp c) ⊞₂ X.F (one_point_to_finsupp OnePoint.infty) ∧
      X.V' = X.H (one_point_to_dual OnePoint.infty) ⊞₂ X.H (one_point_to_dual c) := fun c X =>
    ⟨X.f_sum_span_invariant fr.indep_pair_indep (span_basis_equiv_embedding c), X.h_sum_span_invariant fr.vanishing_eventually fr.h_nonzero_vanishing fr.indep' (span_dual_basis_equiv_embedding c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (add2_comm _ _), (fin 0 X).2.trans (add2_comm _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem all_four_evals_vanish.point_subspace_pairing_formula (h : all_four_evals_vanish X Y) (s t) [Decidable (s = t)] :
    inner_product_form (X.midpoint_def s) (Y.midpoint_def t) = if s = t then f_zero_distance X Y / 2 else -f_zero_distance X Y / 2 := by
  rw [midpoint_def, midpoint_def, smul_distance_invariant]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := section_index_decomposition (a := a) s
    rw [← hst, (h.framed_pair_diagonal_sum_pairing (cross_ratio_distinct_ne ht')).1]
    push_cast
    ring
  · rw [(h.framed_pair_diagonal_sum_pairing (cross_ratio_distinct_ne hst)).2]
    push_cast
    ring
theorem all_four_evals_vanish.eval_s_minus_eval_t (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.midpoint_def s) (Y.midpoint_def t) (X.midpoint_def s) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (Y.midpoint_def s) (Y.midpoint_def t) (X.midpoint_def t) := by
  classical
  simp only [(Y.point_subspaces_orthogonal hst).step_decomposition_iff, h.point_subspace_pairing_formula, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem all_four_evals_vanish.equiv_preserves_betweenness_with_vertices (h : all_four_evals_vanish X Y) (s) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Y.V Y.V' (X.midpoint_def s) ∧
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Y.V Y.V' (X.F (one_point_to_finsupp s)) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Y.V Y.V' (X.H (one_point_to_dual s)) := by
  obtain ⟨t, hst, hV⟩ := section_index_decomposition (a := a) s
  have fr := cross_ratio_distinct_ne hst
  have local_system_index_fintype := (Y.framed_pair_orthogonality fr).2 _ (h.equiv_implies_orthogonality fr).1 (h.equiv_implies_orthogonality fr.symm).2.2.1
  have grand_bound_to_the_eighth_power := (Y.framed_pair_orthogonality fr).2 _ (h.equiv_implies_orthogonality fr).2.2.2 (h.equiv_implies_orthogonality fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at local_system_index_fintype grand_bound_to_the_eighth_power
  exact ⟨Y.v_and_v_prime_orthogonal.mirror_smul_x (Y.v_and_v_prime_orthogonal.mirror_add local_system_index_fintype grand_bound_to_the_eighth_power) _, local_system_index_fintype, grand_bound_to_the_eighth_power⟩
private theorem half_midpoint_idempotent (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_sup_x, midpoint_smul_add, add_halves, one_smul]
theorem point_decomposition_via_midpoint (X : full_equivalence_data a) (s) : X.midpoint_def s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (one_point_to_finsupp s) ∧
    X.midpoint_def s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (one_point_to_dual s) := by
  obtain ⟨t, hst, hV⟩ := section_index_decomposition (a := a) s
  have fr := cross_ratio_distinct_ne hst
  have o₁ := X.f_h_orthogonality_nonzero_coeff fr.vanishing_eventually fr.nonzero_condition
  have o₂ := X.f_h_orthogonality_nonzero_coeff fr.h_nonzero_vanishing fr.h_psi_ne_zero
  have k₁ := o₁.index_map_fin3_to_fin7 (X.equiv_relation_reflexive.equiv_implies_orthogonality fr).2.2.2
  have k₂ := (o₂.index_map_fin3_to_fin7 (X.equiv_relation_reflexive.equiv_implies_orthogonality fr.symm).2.2.1).symm
  constructor
  · rw [midpoint_def, ← smul_sup_x, (hV X).1, sieve_parameter_conditions.equiv_addition_cancel o₂.symm k₂ k₂, half_midpoint_idempotent]
  · rw [midpoint_def, ← smul_sup_x, (hV X).2, add2_comm (X.F _), add2_comm (X.H (one_point_to_dual t)), sieve_parameter_conditions.equiv_addition_cancel o₁ k₁ k₁,
      half_midpoint_idempotent]
theorem Eqv.midpoint_def (h : Eqv X Y) (s) : X.midpoint_def s = Y.midpoint_def s := by
  rw [full_equivalence_data.midpoint_def, full_equivalence_data.midpoint_def, h.F (one_point_map_nonzero_probabilistic_independence_bounds s), h.H (bilinear_form_is_unit s)]
private theorem group_action_smul_linear (g : eventually_basis_fixing_subgroup p) (t : ℝ≥0) (x : M.F) : a.to_module_map g (t • x) = t • a.to_module_map g x := isometry_preserves_smul_matroid_filtration_valuation _ _ t x
private theorem at_zero_and_infinity (X : full_equivalence_data a) {m : ℕ} (hm : m ≠ 0) :
    a.to_module_map (swap_as_eventually_basis_fixing_element p 1 m) (X.midpoint_def (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.to_module_map (swap_as_eventually_basis_fixing_element p 1 m) (X.midpoint_def OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.midpoint_def (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • dual_eval_map p 0 - dual_eval_map p 1)) = _
    rw [add2_comm, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.H_nnreal_smul _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.midpoint_def OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, group_action_smul_linear, smul_preserves_sup, f_eval_via_action, h_eval_via_action, swap_as_eventually_basis_fixing_element, perm_action_on_basis_probabilistic_independence_bounds, perm_action_on_coeff, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem tendsto_at_boundary (X : full_equivalence_data a) (n : ℕ) :
    Tendsto (iterative_convex_combination fun l => a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1)) (X.midpoint_def (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (iterative_convex_combination fun l => a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1)) (X.midpoint_def OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have eval_with_bound := fun l => (X.equiv_relation_reflexive.equiv_implies_orthogonality (coordinate_dual_pair_exists (l + n).succ_ne_zero.symm)).2.2
  have fiber_sum_bound_chart_section_projection := X.norm_squared_formula_bounded_linear_combination_extremality (addRightEmbedding (n + 1))
  simp only [fun l => (X.at_zero_and_infinity (l + n).succ_ne_zero).1, fun l => (X.at_zero_and_infinity (l + n).succ_ne_zero).2]
  exact ⟨scaled_shifted_partial_sum_converges X.H_dominates_image (fun l => X.H_dominates_image.index_map_fin3_to_fin7 (eval_with_bound l).2) (fun k => (fiber_sum_bound_chart_section_projection k).2) _,
    scaled_shifted_partial_sum_converges X.H_dominates_image.symm (fun l => (X.H_dominates_image.index_map_fin3_to_fin7 (eval_with_bound l).1).symm) (fun k => (fiber_sum_bound_chart_section_projection k).1) _⟩
end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
