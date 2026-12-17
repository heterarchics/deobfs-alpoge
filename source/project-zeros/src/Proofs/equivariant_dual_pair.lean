module

public import Proofs.equivariant_map_equivalence
public import Proofs.linear_duality_scalar_inv
import Proofs.cotorsion_add_identities
import Proofs.row_update_invariants
import Proofs.sub_unit_predicate_lattice

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
open normed_smul_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K}
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {X Y : full_equivalence_data a}

theorem equivariant_map_smul {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.to_module_map g (t • x) = t • a.to_module_map g x := map_preserves_smul _ _ t x

theorem equivariant_map_additive {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (x y : M.F) :
    a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := map_preserves_addition_matroid_filtration_valuation _ _ x y

theorem group_action_continuous_duality_and_group_action {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) : Continuous (a.to_module_map g) :=
  (linear_map_is_isometry _ _).continuous

theorem existence_of_optimal_path {v : finsupp_zmod_p p} {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ X : full_equivalence_data a, X.F v = a.to_module_map g (X.f 0) ∧ X.H φ = a.to_module_map g (X.h 0) := by
  obtain ⟨g, boolean_component_weight, hg⟩ := complement_pair_existence hφ h
  refine ⟨g, fun X => ⟨?_, ?_⟩⟩
  · rw [← boolean_component_weight]; exact (X.module_map_equiv g _ (basis_ne_zero_x 0)).symm
  · rw [← X.h_map_smul _ φ (inv_ne_zero h), ← hg]; exact (X.module_map_eq g _ (basis_vector_is_finite_support 0)).symm

theorem eval_at_eigenvalue_nonzero (i : ℕ) : dual_eval_map p i (e p i) ≠ 0 := by simp

theorem dual_pair_predicate_holds (X : full_equivalence_data a) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f i) (X.h i) :=
  X.F_H_compatibility (basis_vector_is_finite_support i) (eval_at_eigenvalue_nonzero i)

theorem triple_relation_first_form (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.f j) :=
  h.equiv_relation_F_H_pairing (basis_vector_is_finite_support i) (eval_at_eigenvalue_nonzero i) (basis_ne_zero_x j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij]))

theorem dual_pair_Y_predicate_of_X_h (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.h j) :=
  h.equiv_relation_H_H_pairing (basis_vector_is_finite_support i) (eval_at_eigenvalue_nonzero i) (basis_vector_is_finite_support j) ((eq_or_ne i j).elim
    (fun e => .inr ⟨1, by rw [e, one_smul]⟩) fun hij => .inl (by simp [hij.symm]))

theorem dual_pair_cross_f_h_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.f i) (Y.h j) = 0 := by
  rw [h.f_h_inner_product (basis_vector_is_finite_support j) (basis_ne_zero_x i)]; simp [hij.symm]

theorem dual_pair_cross_h_f_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.h i) (Y.f j) = 0 := by
  rw [inner_symm_normed_cone_structure, h.symm.f_h_inner_product (basis_vector_is_finite_support i) (basis_ne_zero_x j)]; simp [hij]

theorem dual_pair_f_f_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.f i) (Y.f j) = 0 :=
  h.equiv_F_orthogonality <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij] using congrArg (dual_eval_map p i) hst,
      by simpa [hij.symm] using congrArg (dual_eval_map p j) hst⟩

theorem dual_pair_h_h_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.h i) (Y.h j) = 0 :=
  h.equiv_H_orthogonality (basis_vector_is_finite_support i) (basis_vector_is_finite_support j) <| LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [hij.symm] using LinearMap.congr_fun hst (e p i),
      by simpa [hij] using LinearMap.congr_fun hst (e p j)⟩

section Two
variable {L : Type*} [valued_complete_lattice L] {n n' m m' x y : step_function_structure_entropy_decomposition_determinant L} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hm : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair m m')
  (model_from_valuation_and_family : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate m m' n) (iterate_99 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' x) (ny : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' y) (height_max_height_cardinality_instances : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate m m' x)
  (my : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate m m' y)
include hn hm model_from_valuation_and_family iterate_99 ny height_max_height_cardinality_instances my
theorem indep_rearrange_sum : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [op_commutativity (n ⊞₂ m), op_commutativity n x, op_commutativity m y]
  exact (valid_params_probabilistic_independence_bounds.swap_additivity hn hm (hn.choice_implies_existence iterate_99) (hn.choice_implies_existence ny) (hm.choice_implies_existence height_max_height_cardinality_instances) (hm.choice_implies_existence my) (hm.choice_implies_existence model_from_valuation_and_family)).symm

theorem orthogonality_preserved_under_addition (h₁ : inner_product_form n x = 0) (h₂ : inner_product_form n y = 0) (h₃ : inner_product_form m x = 0)
    (h₄ : inner_product_form m y = 0) : inner_product_form (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [inner_symm_normed_cone_structure, hm.additive_pairing model_from_valuation_and_family (hm.between_add_closed height_max_height_cardinality_instances my), inner_symm_normed_cone_structure _ n, inner_symm_normed_cone_structure _ m,
    hn.weight_self_box_sum iterate_99 ny, hm.weight_self_box_sum height_max_height_cardinality_instances my, h₁, h₂, h₃, h₄, add_zero, add_zero]
end Two

theorem dual_pair_F_rearrangement (h : all_four_evals_vanish X Y) {u v : finsupp_zmod_p p} {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ)
    (hu : φ u ≠ 0) (boolean_component_weight : v ≠ 0) (h₀ : φ v = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) := by
  have k := fun {Z W : full_equivalence_data a} (c : all_four_evals_vanish Z W) => c.equiv_relation_F_H_pairing hφ hu boolean_component_weight (.inl h₀)
  exact indep_rearrange_sum (X.F_H_compatibility hφ hu) (Y.F_H_compatibility hφ hu) (h.equiv_relation_F_H_pairing hφ hu (fun e => hu (by simp [e]))
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.reflexive_bounded_linear_combination_extremality) (k h.symm) (k h) (k Y.reflexive_bounded_linear_combination_extremality)

theorem dual_pair_H_rearrangement (h : all_four_evals_vanish X Y) {u : finsupp_zmod_p p} {φ ψ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ)
    (hu : φ u ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) := by
  have k := fun {Z W : full_equivalence_data a} (c : all_four_evals_vanish Z W) => (c.equiv_relation_H_H_pairing hφ hu hψ (.inl h₀)).symm
  exact indep_rearrange_sum (X.F_H_compatibility hφ hu).symm (Y.F_H_compatibility hφ hu).symm (h.equiv_relation_H_H_pairing hφ hu hφ
    (.inr ⟨1, (one_smul _ _).symm⟩)).symm (k X.reflexive_bounded_linear_combination_extremality) (k h.symm) (k h) (k Y.reflexive_bounded_linear_combination_extremality)

theorem dual_pair_F_H_rearrangement (h : all_four_evals_vanish X Y) {u : finsupp_zmod_p p} {ψ : witt_vector_height_bounds p} (hu : u ≠ 0)
    (hψ : is_nonzero_vanishing_eventually p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := nonzero_vector_has_nonzero_component hu
  have hφ := basis_vector_is_finite_support (p := p) i
  have k := fun {Z W : full_equivalence_data a} (c : all_four_evals_vanish Z W) => c.equiv_relation_H_H_pairing hφ hi hψ (.inl h₀)
  exact indep_rearrange_sum (X.F_H_compatibility hφ hi) (Y.F_H_compatibility hφ hi) (h.equiv_relation_F_H_pairing hφ hi hu
    (.inr ⟨1, (one_smul _ _).symm⟩)) (k X.reflexive_bounded_linear_combination_extremality) (k h.symm) (k h) (k Y.reflexive_bounded_linear_combination_extremality)

theorem dist_preserved_under (h : all_four_evals_vanish X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.top_relation.dist_low_eq_up Y.top_relation h.2.1 h.symm.1

section chain_transfer_class
variable (d : equivariant_matroid_morphism a b) (hX : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (X.f 0)) (d.to_module_map (X.h 0)))
include hX
theorem d_map_predicate_from_nonzero_eval {v : finsupp_zmod_p p} {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (X.F v)) (d.to_module_map (X.H φ)) := by
  obtain ⟨g, hg⟩ := existence_of_optimal_path (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.morphism_equivariance, d.morphism_equivariance]
  exact (map_preserves_relation_matroid_filtration_valuation _ _).2 hX

theorem d_map_additive_on_span {v : finsupp_zmod_p p} {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.F v) (X.H φ) z) : d.to_module_map (z ⊞₂ X.F v) = d.to_module_map z ⊞₂ d.to_module_map (X.F v) :=
  inverse_isometry_additive_under_condition d.tochain_transfer_class (relation_triple_preserved_under_embedding d.tochain_transfer_class (d_map_predicate_from_nonzero_eval d hX hφ h) hz).2.1.le

theorem degree_add_hom_eq_add_degree {v : finsupp_zmod_p p} {φ : witt_vector_height_bounds p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (X.F v) (X.H φ) z) : d.to_module_map (z ⊞₂ X.H φ) = d.to_module_map z ⊞₂ d.to_module_map (X.H φ) :=
  inverse_isometry_additive_under_condition d.tochain_transfer_class (relation_triple_preserved_under_embedding d.tochain_transfer_class (d_map_predicate_from_nonzero_eval d hX hφ h).symm hz.symm).2.1.le
end chain_transfer_class

section structure_good_function
variable {S : ℕ → full_equivalence_data a}
theorem exists_limit_F_v_of_limit_f_zero {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : finsupp_zmod_p p}
    (boolean_component_weight : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : full_equivalence_data a, X.f 0 = x → X.F v = y := by
  obtain ⟨g, hg⟩ := existence_of_optimal_path (a := a) (basis_vector_is_finite_support _) (nonzero_vector_has_nonzero_component boolean_component_weight).choose_spec
  exact ⟨a.to_module_map g x, (((group_action_continuous_duality_and_group_action a g).tendsto x).comp h).congr fun n => (hg (S n)).1.symm,
    fun X hX => by rw [(hg X).1, hX]⟩

theorem exists_limit_H_phi_of_limit_h_zero {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : witt_vector_height_bounds p}
    (hφ : is_nonzero_vanishing_eventually p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : full_equivalence_data a, X.h 0 = x → X.H φ = y := by
  obtain ⟨g, hg⟩ := existence_of_optimal_path (a := a) hφ (nonvanishing_functional_exists_nonzero hφ).choose_spec
  exact ⟨a.to_module_map g x, (((group_action_continuous_duality_and_group_action a g).tendsto x).comp h).congr fun n => (hg (S n)).2.symm,
    fun X hX => by rw [(hg X).2, hX]⟩

theorem relation_preserved_under_limits (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, all_four_evals_vanish (S n) Y) :
    all_four_evals_vanish X Y := by
  have closed : IsClosed {z | Y.pairwise_condition_abbreviation 0 z} := by
    simp only [pairwise_condition_abbreviation, Y.top_relation.witness_equivalence_under_condition]; exact relation_set_is_closed _ _
  obtain ⟨y, hy, hX⟩ := exists_limit_F_v_of_limit_f_zero hf (basis_ne_zero_x 1)
  obtain ⟨y', hy', hX'⟩ := exists_limit_H_phi_of_limit_h_zero hh (basis_vector_is_finite_support 1)
  have k₃ := closed.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1)
  have k₄ := closed.mem_of_tendsto hy' (.of_forall fun n => (h n).2.2.2)
  rw [← hX X rfl] at k₃; rw [← hX' X rfl] at k₄
  exact ⟨closed.mem_of_tendsto hf (.of_forall fun n => (h n).1),
    closed.mem_of_tendsto hh (.of_forall fun n => (h n).2.1), k₃, k₄⟩
end structure_good_function
section Cont
variable {E : Type*} [MetricSpace E] [normed_smul_metric_space E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_midpoint (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => inner_product_form (x n) (y n)) atTop (𝓝 (inner_product_form x' y')) := by
  have hc : Continuous fun q : E × E => inner_product_form q.1 q.2 := by unfold inner_product_form norm_from_origin; fun_prop
  exact ((hc.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)

theorem binary_op_zero_preserved_under_limits_duality_and_group_action_3 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y'))
    (h : ∀ n, inner_product_form (x n) (y n) = 0) : inner_product_form x' y' = 0 :=
  tendsto_nhds_unique (tendsto_midpoint hx hy) (by simp only [h]; exact tendsto_const_nhds)

theorem tendsto_add_seq [katet_metric_space E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) :=
  ((op_continuous.tendsto (x', y')).comp (hx.prodMk_nhds hy) :)
end Cont

end entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
