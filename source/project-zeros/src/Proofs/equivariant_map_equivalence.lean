module

public import Proofs.swap_symmetric_centroid
public import Proofs.eventually_fixed_dual_module
import Proofs.bilinear_dual_pair
import Proofs.orthogonal_sum_convergence
import Proofs.cotorsion_add_identities
import Proofs.row_update_invariants
import Proofs.step_function_integration

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K}
structure full_equivalence_data (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) where
  F : finsupp_zmod_p p → M.F
  H : witt_vector_height_bounds p → M.F
  module_map_equiv : ∀ (g : eventually_basis_fixing_subgroup p) d, d ≠ 0 → a.to_module_map g (F d) = F (g.1 d)
  module_map_eq : ∀ (g : eventually_basis_fixing_subgroup p) φ, is_nonzero_vanishing_eventually p φ → a.to_module_map g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  f_map_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  h_map_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).step_mean = 0
  top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (F (e p 0)) (H (dual_eval_map p 0))
  inner_product_zero : inner_product_form (F (e p 0)) (F (e p 1)) = 0
  inner_product_zero_3 : inner_product_form (F (e p 0)) (H (dual_eval_map p 1)) = 0
  orthogonality_eq : inner_product_form (H (dual_eval_map p 0)) (H (dual_eval_map p 1)) = 0
  f_add_indep_swap : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  h_entropy_sum_eq : H (dual_eval_map p 0 + dual_eval_map p 1) ⊞₂ H (dual_eval_map p 1) = H (dual_eval_map p 0) ⊞₂ H (dual_eval_map p 1)
structure single_map_equivalence_data (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) where
  F : finsupp_zmod_p p → M.F
  module_map_equiv : ∀ (g : eventually_basis_fixing_subgroup p) d, d ≠ 0 → a.to_module_map g (F d) = F (g.1 d)
  f_map_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).step_mean = 0
  inner_product_zero : inner_product_form (F (e p 0)) (F (e p 1)) = 0
  f_add_indep_swap : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
namespace full_equivalence_data
abbrev f (X : full_equivalence_data a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : full_equivalence_data a) (i : ℕ) : M.F := X.H (dual_eval_map p i)
abbrev pairwise_condition_abbreviation (X : full_equivalence_data a) (i : ℕ) (z : M.F) : Prop := step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.f i) (X.h i) z
def Eqv (X Y : full_equivalence_data a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def all_four_evals_vanish (X Y : full_equivalence_data a) : Prop :=
  Y.pairwise_condition_abbreviation 0 (X.f 0) ∧ Y.pairwise_condition_abbreviation 0 (X.h 0) ∧ Y.pairwise_condition_abbreviation 0 (X.f 1) ∧ Y.pairwise_condition_abbreviation 0 (X.h 1)
def half_sum_def (X : full_equivalence_data a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (one_point_to_finsupp s) ⊞₂ X.H
    (one_point_embedding s))
abbrev f_zero_distance (X Y : full_equivalence_data a) : ℝ := inner_product_form (X.f 0) (Y.f 0)
def V (X : full_equivalence_data a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : full_equivalence_data a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : full_equivalence_data a}

section sum_elimination_family_construction
open orthogonal_partial_sums_bilinear_forms
variable {u v : finsupp_zmod_p p} {φ ψ : witt_vector_height_bounds p}
private theorem f_component_evaluation (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (i : ℕ) : a.to_module_map g (X.f i) = X.F (g.1 (e p i)) :=
  X.module_map_equiv g _ (basis_ne_zero_x i)

private theorem h_component_evaluation (X : full_equivalence_data a) (g : eventually_basis_fixing_subgroup p) (i : ℕ) : a.to_module_map g (X.h i) = X.H (twist_by_subgroup_element g (dual_eval_map p
    i)) :=
  X.module_map_eq g _ (basis_vector_is_finite_support i)

private structure row_op_closed_property (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (g : eventually_basis_fixing_subgroup p) (u v : finsupp_zmod_p p) (φ ψ : witt_vector_height_bounds p) : Prop where
  f₀ : ∀ X : full_equivalence_data a, X.F u = a.to_module_map g (X.f 0)
  f₁ : ∀ X : full_equivalence_data a, X.F v = a.to_module_map g (X.f 1)
  h₀ : ∀ X : full_equivalence_data a, X.H φ = a.to_module_map g (X.h 0)
  h₁ : ∀ X : full_equivalence_data a, X.H ψ = a.to_module_map g (X.h 1)
private theorem exists_group_element_satisfying_dual_pair (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (h : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) : ∃ g, row_op_closed_property a g u v φ ψ := by
  have h₁ := inv_ne_zero h.nonzero_condition
  have h₂ := inv_ne_zero h.h_psi_ne_zero
  obtain ⟨g, g_at_base, g1, h_g_exists_2, modular_existence_of_good_triple⟩ := dual_pair_condition_orthogonal_partial_sums_bilinear_forms.dual_pair_extends_to_equiv (u := u) (v := v) (φ := (φ u)⁻¹ • φ) (ψ := (ψ v)⁻¹ •
    ψ)
    ⟨h.vanishing_eventually.smul h₁, h.h_nonzero_vanishing.smul h₂, by simp [h.nonzero_condition], by simp [h.h_psi_ne_zero], by simp [h.eq₁], by simp
      [h.eq₂]⟩
    (by simp [h.nonzero_condition]) (by simp [h.h_psi_ne_zero])
  exact ⟨g, ⟨fun X => by rw [f_component_evaluation, g_at_base], fun X => by rw [f_component_evaluation, g1],
    fun X => by rw [h_component_evaluation, h_g_exists_2, X.h_map_smul _ _ h₁], fun X => by rw [h_component_evaluation, modular_existence_of_good_triple, X.h_map_smul _ _ h₂]⟩⟩

private theorem map_preserves_pairing_combined_element_construction (g : eventually_basis_fixing_subgroup p) (x y : M.F) : inner_product_form (a.to_module_map g x) (a.to_module_map g y) = inner_product_form x y :=
  preserves_inner_product _ _ x y

private theorem nonzero_element_factorization (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (hu : u ≠ 0) : ∃ g, ∀ X : full_equivalence_data a, X.F u = a.to_module_map g
    (X.f 0) := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_decomposition_from_nonzero_u hu
  obtain ⟨g, hg⟩ := exists_group_element_satisfying_dual_pair a fr
  exact ⟨g, hg.f₀⟩

private theorem exists_g_for_H_component (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (hφ : is_nonzero_vanishing_eventually p φ) :
    ∃ g, ∀ X : full_equivalence_data a, X.H φ = a.to_module_map g (X.h 0) := by
  obtain ⟨u, v, ψ, fr⟩ := exists_decomposition_from_predicate hφ
  obtain ⟨g, hg⟩ := exists_group_element_satisfying_dual_pair a fr
  exact ⟨g, hg.h₀⟩

private theorem exists_g_for_F_and_H (a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M) (hφ : is_nonzero_vanishing_eventually p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : full_equivalence_data a, X.F u = a.to_module_map g (X.f 0) ∧ X.H φ = a.to_module_map g (X.h 0) := by
  obtain ⟨v, ψ, fr⟩ := exists_decomposition_from_nonzero_eval hφ h
  obtain ⟨g, hg⟩ := exists_group_element_satisfying_dual_pair a fr
  exact ⟨g, fun X => ⟨hg.f₀ X, hg.h₀ X⟩⟩

end sum_elimination_family_construction
open orthogonal_partial_sums_bilinear_forms

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, hg⟩ := nonzero_element_factorization a hd
  rw [hg X, hg Y, h.1]

theorem Eqv.H (h : Eqv X Y) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, hg⟩ := exists_g_for_H_component a hφ
  rw [hg X, hg Y, h.2]

theorem F_H_compatibility (X : full_equivalence_data a) {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ d ≠ 0) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.F d) (X.H φ) := by
  obtain ⟨g, hg⟩ := exists_g_for_F_and_H a hφ h
  rw [(hg X).1, (hg X).2]
  exact (map_preserves_relation_matroid_filtration_valuation _ _).mpr X.top_relation

theorem F_d_vanishes (X : full_equivalence_data a) {d} (hd : d ≠ 0) : (X.F d).step_mean = 0 := by
  obtain ⟨g, hg⟩ := nonzero_element_factorization a hd
  rw [hg X]
  exact (preserves_valuation _ _ _).trans X.mean

theorem H_phi_vanishes (X : full_equivalence_data a) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : (X.H φ).step_mean = 0 := by
  obtain ⟨g, hg⟩ := exists_g_for_H_component a hφ
  rw [hg X]
  exact (preserves_valuation _ _ _).trans (by rw [X.top_relation.step_mean, X.mean, neg_zero])

theorem F_d_equals_f0 (X : full_equivalence_data a) {d} (hd : d ≠ 0) : norm_from_origin (X.F d) = norm_from_origin (X.f 0) := by
  obtain ⟨g, hg⟩ := nonzero_element_factorization a hd
  rw [hg X]
  exact isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ _

theorem H_phi_equals_f0 (X : full_equivalence_data a) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : norm_from_origin (X.H φ) = norm_from_origin (X.f 0) := by
  obtain ⟨g, hg⟩ := exists_g_for_H_component a hφ
  rw [hg X]
  exact (isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ _).trans X.top_relation.eq_norm_x

private theorem e_p_j_nonzero (j : ℕ) : dual_eval_map p j (e p j) ≠ 0 := (standard_basis_dual_pair (Nat.succ_ne_self j).symm).nonzero_condition

private theorem f_h_compatibility (X : full_equivalence_data a) (j : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f j) (X.h j) := X.F_H_compatibility (basis_vector_is_finite_support j)
    (e_p_j_nonzero j)

private theorem F_H_orthogonality (X : full_equivalence_data a) {i j : ℕ} (h : i ≠ j) :
    inner_product_form (X.F (e p i)) (X.F (e p j)) = 0 ∧ inner_product_form (X.H (dual_eval_map p i)) (X.H (dual_eval_map p j)) = 0 := by
  obtain ⟨g, hg⟩ := exists_group_element_satisfying_dual_pair a (standard_basis_dual_pair (p := p) h)
  rw [hg.f₀ X, hg.f₁ X, hg.h₀ X, hg.h₁ X, map_preserves_pairing_combined_element_construction, map_preserves_pairing_combined_element_construction]
  exact ⟨X.inner_product_zero, X.orthogonality_eq⟩

private theorem f1_h0_orthogonal (X : full_equivalence_data a) : inner_product_form (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, hg⟩ := exists_group_element_satisfying_dual_pair a (standard_basis_dual_pair one_ne_zero)
  rw [f, h, hg.f₀ X, hg.h₁ X, map_preserves_pairing_combined_element_construction]
  exact X.inner_product_zero_3

theorem reflexive_bounded_linear_combination_extremality (X : full_equivalence_data a) : all_four_evals_vanish X X :=
  ⟨X.top_relation.mirror_point_n, X.top_relation.between_self,
    (X.top_relation.step_partition_characterization _).2 (by rw [inner_symm_normed_cone_structure, X.inner_product_zero, f1_h0_orthogonal, add_zero]),
    (X.top_relation.step_partition_characterization _).2 (by rw [inner_symm_normed_cone_structure, X.inner_product_zero_3, inner_symm_normed_cone_structure, X.orthogonality_eq, add_zero])⟩

private theorem all_four_evals_vanish.implies_bounded_linear_combination_extremality (h : all_four_evals_vanish X Y) {u v φ ψ} (fr : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.F u) (Y.H φ) (X.F u) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.F u) (Y.H φ) (X.H φ) ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.F u) (Y.H φ) (X.F v) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, hg⟩ := exists_group_element_satisfying_dual_pair a fr
  rw [hg.f₀ X, hg.f₀ Y, hg.h₀ X, hg.h₀ Y, hg.f₁ X, hg.h₁ X]
  exact ⟨(preserves_relation_matroid_filtration_valuation_3 _ _).2 h.1, (preserves_relation_matroid_filtration_valuation_3 _ _).2 h.2.1, (preserves_relation_matroid_filtration_valuation_3 _ _).2 h.2.2.1, (preserves_relation_matroid_filtration_valuation_3
    _ _).2 h.2.2.2⟩

theorem all_four_evals_vanish.symm (h : all_four_evals_vanish X Y) : all_four_evals_vanish Y X := by
  have h' := h.implies_bounded_linear_combination_extremality (standard_basis_dual_pair (p := p) (one_ne_zero (α := ℕ)))
  have k := relation_symmetric_exchange X.top_relation Y.top_relation h.1 h.2.1
  have k' := relation_symmetric_exchange X.top_relation (f_h_compatibility Y 1) h'.2.2.1 h'.2.2.2
  exact ⟨k.1, k.2, k'.1, k'.2⟩

theorem all_four_evals_vanish.congr {X' Y'} (h : all_four_evals_vanish X Y) (hX : Eqv X X') (hY : Eqv Y Y') : all_four_evals_vanish X' Y' := by
  have f1 : X'.f 1 = X.f 1 := (hX.F (basis_ne_zero_x 1)).symm
  have h1 : X'.h 1 = X.h 1 := (hX.H (basis_vector_is_finite_support 1)).symm
  rw [all_four_evals_vanish, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, pairwise_condition_abbreviation, ← hX.1, ← hX.2, ← hY.1, ← hY.2, f1, h1]
  exact h

theorem all_four_evals_vanish.equiv_relation_F_H_pairing (h : all_four_evals_vanish X Y) {d φ v} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) (boolean_component_weight : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.F d) (Y.H φ) (X.F v) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨ψ, fr⟩ := exists_dual_functional_from_vector_pair hφ hd boolean_component_weight hf
    exact (h.implies_bounded_linear_combination_extremality fr).2.2.1
  · obtain ⟨w, ψ, fr⟩ := exists_decomposition_from_nonzero_eval hφ hd
    rw [X.f_map_smul c d (by rintro rfl; exact boolean_component_weight (zero_smul _ d))]
    exact (h.implies_bounded_linear_combination_extremality fr).1

theorem all_four_evals_vanish.equiv_relation_H_H_pairing (h : all_four_evals_vanish X Y) {d φ ψ} (hφ : is_nonzero_vanishing_eventually p φ) (hd : φ d ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.F d) (Y.H φ) (X.H ψ) := by
  rcases hf with hf | ⟨c, rfl⟩
  · obtain ⟨v, fr⟩ := exists_dual_vector_from_functional_pair hφ hd hψ hf
    exact (h.implies_bounded_linear_combination_extremality fr).2.2.2
  · obtain ⟨w, ψ, fr⟩ := exists_decomposition_from_nonzero_eval hφ hd
    rw [X.h_map_smul c φ (by rintro rfl; exact hψ.1 (zero_smul _ φ))]
    exact (h.implies_bounded_linear_combination_extremality fr).2.1

theorem norm_squared_embedding_identity (X : full_equivalence_data a) (ι : ℕ ↪ ℕ) (n) :
    norm_from_origin (partial_swap_sum (fun i => X.f (ι i)) n) ^ 2 = norm_from_origin (X.f 0) ^ 2 * n ∧
      norm_from_origin (partial_swap_sum (fun i => X.h (ι i)) n) ^ 2 = norm_from_origin (X.f 0) ^ 2 * n := by
  have hi : ∀ {i k : ℕ}, i < k → ι k ≠ ι i := fun h => ι.injective.ne h.ne'
  exact ⟨partial_sum_norm_squared (x' := fun i => X.h (ι i)) (fun i => f_h_compatibility X _) (fun i => X.F_d_equals_f0 (basis_ne_zero_x
    _))
      (fun i k hk => ⟨(f_h_compatibility X _).choice_implies_existence ((reflexive_bounded_linear_combination_extremality X).equiv_relation_F_H_pairing (basis_vector_is_finite_support _) (e_p_j_nonzero _) (basis_ne_zero_x
        _)
        (.inl (standard_basis_dual_pair (hi hk)).eq₁)), (F_H_orthogonality X (hi hk)).1⟩) n,
    partial_sum_norm_squared (x' := fun i => X.f (ι i)) (fun i => (f_h_compatibility X _).symm) (fun i => X.H_phi_equals_f0
      (basis_vector_is_finite_support _))
      (fun i k hk => ⟨(f_h_compatibility X _).symm.choice_implies_existence ((reflexive_bounded_linear_combination_extremality X).equiv_relation_H_H_pairing (basis_vector_is_finite_support _) (e_p_j_nonzero _)
        (basis_vector_is_finite_support _) (.inl (standard_basis_dual_pair (hi hk).symm).eq₁)).symm, (F_H_orthogonality X (hi hk)).2⟩) n⟩

private theorem pairing_nonpositive_inequality (X Y : full_equivalence_data a) : (inner_product_form (X.f 1) (Y.f 0) ≤ 0 ∧ inner_product_form (X.f 1) (Y.h 0) ≤ 0) ∧
    inner_product_form (X.h 1) (Y.f 0) ≤ 0 ∧ inner_product_form (X.h 1) (Y.h 0) ≤ 0 := by
  have mv := fun i : ℕ => exists_group_element_satisfying_dual_pair a (standard_basis_dual_pair (p := p) (j := nat_succ_embedding i) (Nat.succ_ne_zero i).symm)
  have b := norm_squared_embedding_identity X nat_succ_embedding
  have go := fun (x : ℕ → M.F) ξ (hb : ∀ n : ℕ, norm_from_origin (partial_swap_sum x n) ^ 2 = norm_from_origin (X.f 0) ^ 2 * n)
    (he : ∀ i, inner_product_form (x i) ξ = inner_product_form (x 0) ξ) => nonpositive_limit_under_growth_bound (fun n => (hb n).le) (fun i => (he
      i).ge)
  refine ⟨⟨go (X.f ∘ nat_succ_embedding) _ (fun n => (b n).1) fun i => ?_, go (X.f ∘ nat_succ_embedding) _ (fun n => (b n).1) fun
    i => ?_⟩,
    go (X.h ∘ nat_succ_embedding) _ (fun n => (b n).2) fun i => ?_, go (X.h ∘ nat_succ_embedding) _ (fun n => (b n).2) fun i =>
      ?_⟩ <;>
    obtain ⟨g, hg⟩ := mv i
  exacts [(congrArg₂ inner_product_form (hg.f₁ X) (hg.f₀ Y)).trans (map_preserves_pairing_combined_element_construction g _ _),
    (congrArg₂ inner_product_form (hg.f₁ X) (hg.h₀ Y)).trans (map_preserves_pairing_combined_element_construction g _ _),
    (congrArg₂ inner_product_form (hg.h₁ X) (hg.f₀ Y)).trans (map_preserves_pairing_combined_element_construction g _ _),
    (congrArg₂ inner_product_form (hg.h₁ X) (hg.h₀ Y)).trans (map_preserves_pairing_combined_element_construction g _ _)]

private structure pairing_pattern_structure (X Y : full_equivalence_data a) (u v : finsupp_zmod_p p) (φ ψ : witt_vector_height_bounds p) : Prop where
  commutation_relation_with_lifting : inner_product_form (X.F u) (Y.F u) = f_zero_distance X Y
  smooth_function_bound_prop : inner_product_form (X.F u) (Y.H φ) = -f_zero_distance X Y
  HF : inner_product_form (X.H φ) (Y.F u) = -f_zero_distance X Y
  HH : inner_product_form (X.H φ) (Y.H φ) = f_zero_distance X Y
  pairing_orthogonality_2 : inner_product_form (X.F v) (Y.F u) = 0
  pairing_orthogonality_3 : inner_product_form (X.F v) (Y.H φ) = 0
  pairing_orthogonality : inner_product_form (X.H ψ) (Y.F u) = 0
  h_inner_product_zero : inner_product_form (X.H ψ) (Y.H φ) = 0
private theorem all_four_evals_vanish.sign_type_from_embedding (h : all_four_evals_vanish X Y) {u v φ ψ} (fr : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) : pairing_pattern_structure X Y u v φ ψ := by
  obtain ⟨g, hg⟩ := exists_group_element_satisfying_dual_pair a fr
  have ceiling_quotient_formula := (X.top_relation.step_partition_characterization _).1 h.symm.1
  have degree_formula_local_embedding_approximation := (Y.top_relation.step_partition_characterization _).1 h.1
  have unit_shift_lemma := (Y.top_relation.step_partition_characterization _).1 h.2.1
  have pair_four_eq_neg_2 := (Y.top_relation.step_partition_characterization _).1 h.2.2.1
  have pair_five_eq_inv := (Y.top_relation.step_partition_characterization _).1 h.2.2.2
  have n := pairing_nonpositive_inequality X Y
  rw [inner_symm_normed_cone_structure (Y.f 0), inner_symm_normed_cone_structure (Y.f 0)] at ceiling_quotient_formula
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hg.f₀ X, hg.f₀ Y, hg.f₁ X, hg.h₀ X, hg.h₀ Y, hg.h₁ X, map_preserves_pairing_combined_element_construction, f_zero_distance] <;> linarith

theorem all_four_evals_vanish.f_f_inner_product (h : all_four_evals_vanish X Y) {d} (hd : d ≠ 0) : inner_product_form (X.F d) (Y.F d) = f_zero_distance X Y := by
  obtain ⟨v, φ, ψ, fr⟩ := exists_decomposition_from_nonzero_u hd
  exact (h.sign_type_from_embedding fr).commutation_relation_with_lifting

theorem all_four_evals_vanish.h_h_inner_product (h : all_four_evals_vanish X Y) {φ} (hφ : is_nonzero_vanishing_eventually p φ) : inner_product_form (X.H φ) (Y.H φ) = f_zero_distance X Y := by
  obtain ⟨u, v, ψ, fr⟩ := exists_decomposition_from_predicate hφ
  exact (h.sign_type_from_embedding fr).HH

theorem all_four_evals_vanish.f_h_inner_product (h : all_four_evals_vanish X Y) {d φ} (hφ : is_nonzero_vanishing_eventually p φ) (hd : d ≠ 0) :
    inner_product_form (X.F d) (Y.H φ) = if φ d = 0 then 0 else -f_zero_distance X Y := by
  split_ifs with h0
  · obtain ⟨u, ψ, fr⟩ := exists_decomposition_v_nonzero_phi_vanishes hφ hd h0
    exact (h.sign_type_from_embedding fr).pairing_orthogonality_3
  · obtain ⟨v, ψ, fr⟩ := exists_decomposition_from_nonzero_eval hφ h0
    exact (h.sign_type_from_embedding fr).smooth_function_bound_prop

theorem all_four_evals_vanish.equiv_F_orthogonality (h : all_four_evals_vanish X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    inner_product_form (X.F u) (Y.F v) = 0 := by
  obtain ⟨φ, ψ, fr, -⟩ := indep_implies_normalized_dual_pair huv
  exact (h.sign_type_from_embedding fr.symm).pairing_orthogonality_2

theorem all_four_evals_vanish.equiv_H_orthogonality (h : all_four_evals_vanish X Y) {φ ψ} (hφ : is_nonzero_vanishing_eventually p φ) (hψ : is_nonzero_vanishing_eventually p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : inner_product_form (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨u, v, fr, -⟩ := dual_indep_implies_normalized_dual_pair hφ hψ huv
  exact (h.sign_type_from_embedding fr.symm).h_inner_product_zero

private theorem equivariant_map_additive (g : eventually_basis_fixing_subgroup p) (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y :=
  map_preserves_addition_matroid_filtration_valuation _ _ x y

private theorem F_addition_binary_identity (X : full_equivalence_data a) {u v : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![u, v]) :
    X.F (u + v) ⊞₂ X.F v = X.F u ⊞₂ X.F v := by
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := indep_implies_normalized_dual_pair h
  obtain ⟨g, rfl, rfl, -⟩ := fr.dual_pair_extends_to_equiv h₁ h₂
  rw [← map_add, ← X.module_map_equiv g _ (by simpa [one_point_to_finsupp] using one_point_embedding_nonzero ((1 : ZMod p) : OnePoint (ZMod
    p))), ← f_component_evaluation, ← f_component_evaluation,
    ← equivariant_map_additive, ← equivariant_map_additive, X.f_add_indep_swap]

private theorem H_addition_binary_identity (X : full_equivalence_data a) {φ ψ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (hψ : is_nonzero_vanishing_eventually p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : X.H (φ + ψ) ⊞₂ X.H ψ = X.H φ ⊞₂ X.H ψ := by
  obtain ⟨u, v, fr, h₁, h₂⟩ := dual_indep_implies_normalized_dual_pair hφ hψ h
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.dual_pair_extends_to_equiv h₁ h₂
  rw [← LinearMap.add_comp, ← X.module_map_eq g _ (by simpa [one_point_embedding, add_comm] using
    (one_point_pairing_finite_support ((-1 : ZMod p) : OnePoint           (ZMod p))).smul (neg_ne_zero.2 (one_ne_zero (α :=
      ZMod p)))),
    ← h_component_evaluation, ← h_component_evaluation, ← equivariant_map_additive, ← equivariant_map_additive, X.h_entropy_sum_eq]

theorem F_span_invariance (X : full_equivalence_data a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' :=
  span_join_identity (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => op_commutativity _ _)
    (fun c u v hc => by simp only [X.f_map_smul c u hc]) (fun _ _ _ _ h => X.F_addition_binary_identity h) trivial trivial
      h hs

theorem H_span_invariance (X : full_equivalence_data a) {u v u' v'} (hu : is_nonzero_vanishing_eventually p u) (boolean_component_weight : is_nonzero_vanishing_eventually p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' :=
  span_join_identity (P := eventually_vanishing_submodule_orthogonal_partial_sums_bilinear_forms_3 p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => op_commutativity _ _)
    (fun c u v hc => by simp only [X.h_map_smul c u hc])
    (fun _ hu _ boolean_component_weight h => X.H_addition_binary_identity ⟨fun h0 => h.ne_zero 0 (by simpa using h0), hu⟩
      ⟨fun h0 => h.ne_zero 1 (by simpa using h0), boolean_component_weight⟩ h) hu.2 boolean_component_weight.2 h hs

private theorem frame_pair_orthogonality (X : full_equivalence_data a) {u v φ ψ} (fr : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.F u) (X.H φ) z → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.F
      v) (X.H ψ) z →
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have k := (reflexive_bounded_linear_combination_extremality X).implies_bounded_linear_combination_extremality fr
  have o := X.F_H_compatibility fr.vanishing_eventually fr.nonzero_condition
  have o' := X.F_H_compatibility fr.h_nonzero_vanishing fr.h_psi_ne_zero
  rw [op_commutativity (X.F u), op_commutativity (X.H φ)]
  exact ⟨o.box o' k.2.2.1 k.2.2.2, fun z hz hz' => o.relation_additive_row_update_invariants o' k.2.2.1 k.2.2.2 hz hz'⟩

theorem V_V_prime_orthogonal (X : full_equivalence_data a) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair X.V X.V' :=
  (frame_pair_orthogonality X (standard_basis_dual_pair zero_ne_one)).1

theorem sub_orthogonality_from_frame_data (X : full_equivalence_data a) {χ : witt_vector_height_bounds p} (hχ : χ = 0 ∨ is_nonzero_vanishing_eventually p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F v) (X.H ψ) S) {v ψ} (boolean_component_weight : χ v =
      0)
    (hψ : is_nonzero_vanishing_eventually p ψ) (h' : ψ v ≠ 0) : inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.F v) = 0 ∧ inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.H ψ) = 0 :=
      by
  obtain ⟨N, hN⟩ := exists_new_index_pair hχ hψ h'
  have c : ∀ n ≥ N, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.F (e p n)) = inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.F v) ∧
      inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.H (dual_eval_map p n)) = -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.F v) := by
    intro n hn
    obtain ⟨nat_degree_le_n, ψ', hψ', hv', hn'⟩ := hN n hn
    have ceiling_quotient_formula := h _ _ nat_degree_le_n hψ' hn'
    have degree_formula_local_embedding_approximation := h _ _ boolean_component_weight hψ' hv'
    have unit_shift_lemma := h _ _ nat_degree_le_n (basis_vector_is_finite_support n) (e_p_j_nonzero n)
    unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma
    constructor <;> linarith
  let ι : ℕ ↪ ℕ := ⟨fun i => i + N, add_left_injective N⟩
  have b := norm_squared_embedding_identity X ι
  have l1 := nonpositive_limit_under_growth_bound (x := X.f ∘ ι) (ξ := step_function_structure_entropy_decomposition_determinant.of_submodule S) (t := inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.F v))
    (fun k => (b k).1.le) fun i => by rw [inner_symm_normed_cone_structure ((X.f ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).1.ge
  have choice_q_H_pi_bound := nonpositive_limit_under_growth_bound (x := X.h ∘ ι) (ξ := step_function_structure_entropy_decomposition_determinant.of_submodule S) (t := -inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule S) (X.F v))
    (fun k => (b k).2.le) fun i => by rw [inner_symm_normed_cone_structure ((X.h ∘ ι) i)]; exact (c _ (Nat.le_add_left N
      i)).2.ge
  have k := h v ψ boolean_component_weight hψ h'
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level at k
  constructor <;> linarith

theorem distinct_index_orthogonality (X : full_equivalence_data a) {s t} (h : s ≠ t) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.half_sum_def s) (X.half_sum_def t) := by
  have fr := projective_line_dual_pair h
  have k := (reflexive_bounded_linear_combination_extremality X).implies_bounded_linear_combination_extremality fr
  have o := (X.F_H_compatibility fr.vanishing_eventually fr.nonzero_condition).box (X.F_H_compatibility fr.h_nonzero_vanishing fr.h_psi_ne_zero).symm k.2.2.2 k.2.2.1
  rw [op_commutativity (X.H (one_point_embedding s))] at o
  exact o.smul _

private theorem all_four_evals_vanish.equivalent_pair_inner_products (h : all_four_evals_vanish X Y) {u v φ ψ} (fr : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) :
    inner_product_form (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * f_zero_distance X Y ∧ inner_product_form (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2
      * f_zero_distance X Y) := by
  have P : ∀ {x y z : M.F}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate y x z → valid_params_probabilistic_independence_bounds x y z := fun o k => o.choice_implies_existence k.symm
  have set_def := (X.F_H_compatibility fr.h_nonzero_vanishing fr.h_psi_ne_zero).symm
  have h_deficiency := (Y.F_H_compatibility fr.h_nonzero_vanishing fr.h_psi_ne_zero).symm
  have h_lifted_deriv := (Y.F_H_compatibility fr.vanishing_eventually fr.nonzero_condition).symm
  have a1 := (reflexive_bounded_linear_combination_extremality X).implies_bounded_linear_combination_extremality fr.symm
  have a2 := h.symm.implies_bounded_linear_combination_extremality fr.symm
  have a3 := h.implies_bounded_linear_combination_extremality fr.symm
  have a_le_t_minus_invR_times_J_with_Q := (reflexive_bounded_linear_combination_extremality Y).implies_bounded_linear_combination_extremality fr.symm
  have choice_2_aI1_n1_le_k0_2T := h.implies_bounded_linear_combination_extremality fr
  have choice_a_n1_bound := (reflexive_bounded_linear_combination_extremality Y).implies_bounded_linear_combination_extremality fr
  have t := h.sign_type_from_embedding fr
  have t' := h.sign_type_from_embedding fr.symm
  rw [valid_params_probabilistic_independence_bounds.weight_subadditivity_product set_def h_deficiency (P set_def a1.2.2.1) (P set_def a2.2.2.1) (P set_def a2.2.1) (P h_deficiency a3.2.2.1) (P h_deficiency
    a_le_t_minus_invR_times_J_with_Q.2.2.1)
      (P h_deficiency a3.2.1),
    valid_params_probabilistic_independence_bounds.weight_subadditivity_product set_def h_lifted_deriv (P set_def a1.2.2.1) (P set_def a2.1) (P set_def a2.2.2.2) (P h_lifted_deriv choice_2_aI1_n1_le_k0_2T.1) (P h_lifted_deriv choice_a_n1_bound.2.2.1)
      (P h_lifted_deriv choice_2_aI1_n1_le_k0_2T.2.2.2)]
  constructor <;> linarith [t.commutation_relation_with_lifting, t.pairing_orthogonality, t'.pairing_orthogonality_3, t'.HH, t'.pairing_orthogonality_2, t'.HF, t.smooth_function_bound_prop, t.h_inner_product_zero]

private theorem every_point_is_cube_root (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : full_equivalence_data a,
    X.V = X.F (one_point_to_finsupp s) ⊞₂ X.F (one_point_to_finsupp t) ∧ X.V' = X.H (one_point_embedding t) ⊞₂ X.H (one_point_embedding s) := by
  have i := (standard_basis_dual_pair (p := p) zero_ne_one).indep_2
  have i' := (standard_basis_dual_pair (p := p) zero_ne_one).indep'
  induction s using OnePoint.rec with
  | infty => exact ⟨(0 : ZMod p), OnePoint.infty_ne_coe 0, fun X =>
      ⟨X.F_span_invariance i ((span_e_equiv_projective 0).trans (by rw [Set.pair_comm])),
        (X.H_span_invariance (basis_vector_is_finite_support 0) (basis_vector_is_finite_support 1) i' (span_dual_equiv_projective 0)).trans (op_commutativity _ _)⟩⟩
  | coe c => exact ⟨OnePoint.infty, OnePoint.coe_ne_infty c, fun X =>
      ⟨X.F_span_invariance i (span_e_equiv_projective c), X.H_span_invariance (basis_vector_is_finite_support 0) (basis_vector_is_finite_support 1) i' (span_dual_equiv_projective c)⟩⟩

theorem all_four_evals_vanish.equivalent_pair_inner_product_formula (h : all_four_evals_vanish X Y) (s t) [Decidable (s = t)] :
    inner_product_form (X.half_sum_def s) (Y.half_sum_def t) = if s = t then f_zero_distance X Y / 2 else -f_zero_distance X Y / 2 := by
  rw [half_sum_def, half_sum_def, smul_invariant_dist]
  split_ifs with hst
  · subst hst
    obtain ⟨t', ht', -⟩ := every_point_is_cube_root (a := a) s
    rw [(h.equivalent_pair_inner_products (projective_line_dual_pair ht')).1]
    push_cast
    ring
  · rw [(h.equivalent_pair_inner_products (projective_line_dual_pair hst)).2]
    push_cast
    ring

theorem all_four_evals_vanish.equivalent_pair_orthogonality_transfer (h : all_four_evals_vanish X Y) {s t} (hst : s ≠ t) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.half_sum_def s) (Y.half_sum_def t) (X.half_sum_def s) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (Y.half_sum_def s) (Y.half_sum_def t) (X.half_sum_def t) := by
  classical
  have o := Y.distinct_index_orthogonality hst
  refine ⟨(o.step_partition_characterization _).2 ?_, (o.step_partition_characterization _).2 ?_⟩ <;> rw [h.equivalent_pair_inner_product_formula, h.equivalent_pair_inner_product_formula] <;>
    simp [hst, Ne.symm hst] <;> ring

theorem all_four_evals_vanish.equivalent_pair_V_orthogonality (h : all_four_evals_vanish X Y) (s) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Y.V Y.V' (X.half_sum_def s) ∧
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Y.V Y.V' (X.F (one_point_to_finsupp s)) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Y.V Y.V' (X.H (one_point_embedding s)) := by
  obtain ⟨t, hst, hV⟩ := every_point_is_cube_root (a := a) s
  have fr := projective_line_dual_pair hst
  have k := h.implies_bounded_linear_combination_extremality fr
  have k' := h.implies_bounded_linear_combination_extremality fr.symm
  obtain ⟨o, ok⟩ := frame_pair_orthogonality Y fr
  rw [(hV Y).1, (hV Y).2]
  have local_system_index_fintype := ok _ k.1 k'.2.2.1
  have scaled_k_pow8 := ok _ k.2.2.2 k'.2.1
  exact ⟨o.mirror_smul_x (o.between_add_closed local_system_index_fintype scaled_k_pow8) _, local_system_index_fintype, scaled_k_pow8⟩

private theorem half_sum_self_eq_self (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  have e := op_smul_add (1 : ℝ≥0) 1 x
  rw [one_smul] at e
  rw [e, smul_smul]
  norm_num

theorem half_convolution_decomposition (X : full_equivalence_data a) (s) : X.half_sum_def s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (one_point_to_finsupp s) ∧
    X.half_sum_def s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (one_point_embedding s) := by
  obtain ⟨t, hst, hV⟩ := every_point_is_cube_root (a := a) s
  have fr := projective_line_dual_pair hst
  have k := (reflexive_bounded_linear_combination_extremality X).implies_bounded_linear_combination_extremality fr
  have k' := (reflexive_bounded_linear_combination_extremality X).implies_bounded_linear_combination_extremality fr.symm
  have o := X.F_H_compatibility fr.vanishing_eventually fr.nonzero_condition
  have o' := (X.F_H_compatibility fr.h_nonzero_vanishing fr.h_psi_ne_zero).symm
  rw [(hV X).1, (hV X).2, half_sum_def, ← smul_dist_add, ← smul_dist_add,
    valid_params_probabilistic_independence_bounds.inverse_cotorsion_cancellation o' (o'.choice_implies_existence k'.2.2.1.symm) (o'.choice_implies_existence k'.2.2.1.symm), op_commutativity (X.F _) (X.H _),
    op_commutativity (X.H (one_point_embedding t)), valid_params_probabilistic_independence_bounds.inverse_cotorsion_cancellation o (o.choice_implies_existence k.2.2.2) (o.choice_implies_existence k.2.2.2), half_sum_self_eq_self,
    half_sum_self_eq_self]
  exact ⟨rfl, rfl⟩

theorem Eqv.half_sum_def (h : Eqv X Y) (s) : X.half_sum_def s = Y.half_sum_def s := by
  rw [full_equivalence_data.half_sum_def, full_equivalence_data.half_sum_def, h.F (one_point_embedding_nonzero s), h.H (one_point_pairing_finite_support s)]

private theorem equivariant_map_smul (g : eventually_basis_fixing_subgroup p) (t : ℝ≥0) (x : M.F) : a.to_module_map g (t • x) = t • a.to_module_map g x :=
  map_preserves_smul _ _ t x

private theorem boundary_values (X : full_equivalence_data a) (m : ℕ) :
    a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (m + 1)) (X.half_sum_def (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h (m + 1) ⊞₂ X.f 0) ∧
      a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (m + 1)) (X.half_sum_def OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f (m + 1) ⊞₂ X.h 0) :=
        by
  have s0 : (swap_as_eventually_basis_fixing_element p 1 (m + 1)).1 (e p 0) = e p 0 := by
    simp [swap_as_eventually_basis_fixing_element, finsupp_perm_as_gl_element, e, Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have s1 : (swap_as_eventually_basis_fixing_element p 1 (m + 1)).1 (e p 1) = e p (m + 1) := by simp [swap_as_eventually_basis_fixing_element, finsupp_perm_as_gl_element, e]
  have t0 : twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 1 (m + 1)) (dual_eval_map p 0) = dual_eval_map p 0 := by
    ext v
    simp [swap_as_eventually_basis_fixing_element, finsupp_perm_as_gl_element, dual_eval_map, Finsupp.single_apply, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_of_ne_of_ne zero_ne_one (Nat.succ_ne_zero m).symm]
  have t1 : twist_by_subgroup_element (swap_as_eventually_basis_fixing_element p 1 (m + 1)) (dual_eval_map p 1) = dual_eval_map p (m + 1) := by
    ext v
    simp [swap_as_eventually_basis_fixing_element, finsupp_perm_as_gl_element, dual_eval_map, Finsupp.single_apply, Equiv.swap_apply_eq_iff]
  have v0 : X.F (one_point_to_finsupp ((0 : ZMod p) : OnePoint (ZMod p))) = X.f 0 := by simp [one_point_to_finsupp]
  have pair_zero_eq_encode_decode_state : X.H (one_point_embedding ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
    rw [show one_point_embedding ((0 : ZMod p) : OnePoint (ZMod p)) = (-1 : ZMod p) • dual_eval_map p 1 by simp [one_point_embedding]]
    exact X.h_map_smul _ _ (neg_ne_zero.mpr one_ne_zero)
  have coeffs_in_subring_eventually_holds : X.F (one_point_to_finsupp (OnePoint.infty : OnePoint (ZMod p))) = X.f 1 := rfl
  have proper_subgroup_existence : X.H (one_point_embedding (OnePoint.infty : OnePoint (ZMod p))) = X.h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [half_sum_def, equivariant_map_smul, equivariant_map_additive, v0, pair_zero_eq_encode_decode_state, f_component_evaluation, h_component_evaluation, s0, t1, op_commutativity]
  · rw [half_sum_def, equivariant_map_smul, equivariant_map_additive, coeffs_in_subring_eventually_holds, proper_subgroup_existence, f_component_evaluation, h_component_evaluation, s1, t0]

theorem limit_convergence_bounded_linear_combination_extremality (X : full_equivalence_data a) (n : ℕ) :
    Tendsto (iterative_convex_combination fun l => a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1)) (X.half_sum_def (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (iterative_convex_combination fun l => a.to_module_map (swap_as_eventually_basis_fixing_element p 1 (l + n + 1)) (X.half_sum_def OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  let ι : ℕ ↪ ℕ := ⟨fun l => l + n + 1, fun i j h => by simpa using h⟩
  have kernel_nonzero_2 : ∀ l, ι l ≠ 0 := fun l => Nat.succ_ne_zero _
  simp only [boundary_values]
  have b := norm_squared_embedding_identity X ι
  exact ⟨tendsto_scaled_orthogonal_sum X.top_relation (fun i => X.top_relation.choice_implies_existence ((reflexive_bounded_linear_combination_extremality X).equiv_relation_H_H_pairing (basis_vector_is_finite_support 0)
    (e_p_j_nonzero 0)
      (basis_vector_is_finite_support _) (.inl (standard_basis_dual_pair (kernel_nonzero_2 i)).eq₁))) (fun k => (b k).2) _,
    tendsto_scaled_orthogonal_sum X.top_relation.symm (fun i => X.top_relation.symm.choice_implies_existence ((reflexive_bounded_linear_combination_extremality X).equiv_relation_F_H_pairing (basis_vector_is_finite_support
      0)
      (e_p_j_nonzero 0) (basis_ne_zero_x _) (.inl (standard_basis_dual_pair (kernel_nonzero_2 i).symm).eq₁)).symm) (fun k => (b k).1) _⟩

end full_equivalence_data

end entropy_decomposition_determinant.probabilistic_independence_bounds
