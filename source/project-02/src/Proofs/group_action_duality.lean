module

public import Proofs.equivariant_map_data
public import Proofs.dual_eval_vanishing_duality
import Proofs.equiv_addition_rearrangement
import Proofs.row_update_invariants
import Proofs.orthogonal_pair_congruence

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
open normed_smul_metric_space full_equivalence_data
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : finite_strict_complete_distance.{0} K}
variable {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} {X Y : full_equivalence_data a}

theorem group_action_smul_linear {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.to_module_map g (t • x) = t • a.to_module_map g x := isometry_preserves_smul_matroid_filtration_valuation _ _ t x
theorem smul_preserves_sup {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) (x y : M.F) :
    a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem group_action_continuous_duality_and_group_action {G : Type} [Group G] (a : group_action_on_matroid G M) (g : G) : Continuous (a.to_module_map g) :=
  (linear_map_is_isometry _ _).continuous

theorem exists_g_matching_F_H {v : finsupp_zmod_p p} {φ : quotient_etale_pderiv_vanishing p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) :
    ∃ g : eventually_basis_fixing_subgroup p, ∀ X : full_equivalence_data a, X.F v = a.to_module_map g (X.f 0) ∧ X.H φ = a.to_module_map g (X.h 0) := by
  obtain ⟨g, frame_derivative_formula, hg⟩ := exists_g_scaling_functional hφ h
  refine ⟨g, fun X => ⟨by rw [X.module_map_equiv g _ (basis_ne_zero_x 0), frame_derivative_formula], ?_⟩⟩
  rw [X.module_map_eq g _ (dual_basis_finite_support 0), ← X.H_nnreal_smul _ φ (inv_ne_zero h), ← hg]

theorem e_i_nonzero (i : ℕ) : dual_eval_map p i (e p i) ≠ 0 := by simp
theorem f_h_dependent (X : full_equivalence_data a) (i : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.f i) (X.h i) := X.f_h_orthogonality_nonzero_coeff (dual_basis_finite_support i) (e_i_nonzero i)
theorem dual_Y_covers_X_f (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.f j) :=
  h.equiv_f_v_orthogonality (dual_basis_finite_support i) (e_i_nonzero i) (basis_ne_zero_x j) <|
    (eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem dual_Y_covers_X_h (h : all_four_evals_vanish X Y) (i j : ℕ) : Y.pairwise_condition_abbreviation i (X.h j) :=
  h.equiv_h_psi_orthogonality (dual_basis_finite_support i) (e_i_nonzero i) (dual_basis_finite_support j) <|
    (eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem dual_Xf_Yh_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.f i) (Y.h j) = 0 := by
  rw [h.f_h_cross_invariant (dual_basis_finite_support j) (basis_ne_zero_x i), ite_eq_left (by simp [hij.symm])]
theorem cross_orthogonality (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.h i) (Y.f j) = 0 := by
  rw [dist_symm_normed_cone_structure, dual_Xf_Yh_orthogonal h.symm hij.symm]
theorem dual_Xf_Yf_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.f i) (Y.f j) = 0 := by
  have := (f_h_dependent Y j).relation_implies_negation (dual_Y_covers_X_f h j i)
  rw [dual_Xf_Yh_orthogonal h hij] at this
  exact neg_eq_zero.1 this.symm
theorem dual_Xh_Yh_orthogonal (h : all_four_evals_vanish X Y) {i j : ℕ} (hij : i ≠ j) : inner_product_form (X.h i) (Y.h j) = 0 := by
  rw [(f_h_dependent Y j).relation_implies_negation (dual_Y_covers_X_h h j i), cross_orthogonality h hij, neg_zero]

section Two
variable {L : Type*} [valued_complete_lattice L] {n n' m m' x y : step_function_structure_entropy_decomposition_determinant L} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hm : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair m m')
  (extended_model : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element m m' n) (iterate_99 : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' x) (ny : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' y) (interleave_sequences_transcendental_element_existence : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element m m' x)
  (my : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element m m' y)
include hn hm extended_model iterate_99 ny interleave_sequences_transcendental_element_existence my
theorem box_plus_mixed_comm : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [add2_comm n x, add2_comm m y, add2_comm (n ⊞₂ m),
    sieve_parameter_conditions.add_add_comm_cone hn hm (hn.index_map_fin3_to_fin7 iterate_99) (hn.index_map_fin3_to_fin7 ny) (hm.index_map_fin3_to_fin7 interleave_sequences_transcendental_element_existence) (hm.index_map_fin3_to_fin7 my) (hm.index_map_fin3_to_fin7 extended_model)]
theorem box_plus_orthogonality (h₁ : inner_product_form n x = 0) (h₂ : inner_product_form n y = 0) (h₃ : inner_product_form m x = 0) (h₄ : inner_product_form m y = 0) :
    inner_product_form (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [dist_symm_normed_cone_structure, hm.inner_add_le_right extended_model (hm.mirror_add interleave_sequences_transcendental_element_existence my), dist_symm_normed_cone_structure _ n, dist_symm_normed_cone_structure _ m, hn.norm_add_distrib iterate_99 ny,
    hm.norm_add_distrib interleave_sequences_transcendental_element_existence my, h₁, h₂, h₃, h₄]
  simp
end Two

theorem dual_F_interchange (h : all_four_evals_vanish X Y) {u v : finsupp_zmod_p p} {φ : quotient_etale_pderiv_vanishing p} (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0) (frame_derivative_formula : v ≠ 0)
    (h₀ : φ v = 0) : (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) :=
  box_plus_mixed_comm (X.f_h_orthogonality_nonzero_coeff hφ hu) (Y.f_h_orthogonality_nonzero_coeff hφ hu)
    (h.equiv_f_v_orthogonality hφ hu (fun e => hu (by simp [e])) (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.equiv_relation_reflexive.equiv_f_v_orthogonality hφ hu frame_derivative_formula (.inl h₀)) (h.symm.equiv_f_v_orthogonality hφ hu frame_derivative_formula (.inl h₀)) (h.equiv_f_v_orthogonality hφ hu frame_derivative_formula (.inl h₀))
    (Y.equiv_relation_reflexive.equiv_f_v_orthogonality hφ hu frame_derivative_formula (.inl h₀))
theorem dual_H_interchange (h : all_four_evals_vanish X Y) {u : finsupp_zmod_p p} {φ ψ : quotient_etale_pderiv_vanishing p} (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0)
    (hψ : is_nonzero_vanishing_eventually p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) :=
  box_plus_mixed_comm (X.f_h_orthogonality_nonzero_coeff hφ hu).symm (Y.f_h_orthogonality_nonzero_coeff hφ hu).symm
    (h.equiv_h_psi_orthogonality hφ hu hφ (.inr ⟨1, (one_smul _ _).symm⟩)).symm
    (X.equiv_relation_reflexive.equiv_h_psi_orthogonality hφ hu hψ (.inl h₀)).symm (h.symm.equiv_h_psi_orthogonality hφ hu hψ (.inl h₀)).symm
    (h.equiv_h_psi_orthogonality hφ hu hψ (.inl h₀)).symm (Y.equiv_relation_reflexive.equiv_h_psi_orthogonality hφ hu hψ (.inl h₀)).symm
theorem dual_FH_interchange (h : all_four_evals_vanish X Y) {u : finsupp_zmod_p p} {ψ : quotient_etale_pderiv_vanishing p} (hu : u ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := nonzero_vector_has_nonzero_coefficient hu
  have hφ := dual_basis_finite_support (p := p) i
  exact box_plus_mixed_comm (X.f_h_orthogonality_nonzero_coeff hφ hi) (Y.f_h_orthogonality_nonzero_coeff hφ hi) (h.equiv_f_v_orthogonality hφ hi hu (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.equiv_relation_reflexive.equiv_h_psi_orthogonality hφ hi hψ (.inl h₀)) (h.symm.equiv_h_psi_orthogonality hφ hi hψ (.inl h₀)) (h.equiv_h_psi_orthogonality hφ hi hψ (.inl h₀))
    (Y.equiv_relation_reflexive.equiv_h_psi_orthogonality hφ hi hψ (.inl h₀))

theorem dual_dist_fh_equal (h : all_four_evals_vanish X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.H_dominates_image.lift_dist_eq_dist Y.H_dominates_image (dual_Y_covers_X_h h 0 0) (dual_Y_covers_X_f h.symm 0 0)

section submodule_morphism
variable (d : equivariant_matroid_morphism a b) (hX : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (X.f 0)) (d.to_module_map (X.h 0)))
include hX
theorem d_F_H_dependent {v : finsupp_zmod_p p} {φ : quotient_etale_pderiv_vanishing p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map (X.F v)) (d.to_module_map (X.H φ)) := by
  obtain ⟨g, hg⟩ := exists_g_matching_F_H (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.iso_map_commutes_with_equiv, d.iso_map_commutes_with_equiv]
  exact (isometry_preserves_relation_iff _ _).2 hX
theorem d_add_f_v {v : finsupp_zmod_p p} {φ : quotient_etale_pderiv_vanishing p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (X.F v) (X.H φ) z) : d.to_module_map (z ⊞₂ X.F v) = d.to_module_map z ⊞₂ d.to_module_map (X.F v) :=
  d_map_add d.tosubmodule_morphism (triple_relation_preservation d.tosubmodule_morphism (d_F_H_dependent d hX hφ h) hz).2.1.le
theorem d_add_h_phi {v : finsupp_zmod_p p} {φ : quotient_etale_pderiv_vanishing p} (hφ : is_nonzero_vanishing_eventually p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (X.F v) (X.H φ) z) : d.to_module_map (z ⊞₂ X.H φ) = d.to_module_map z ⊞₂ d.to_module_map (X.H φ) :=
  d_map_add d.tosubmodule_morphism (triple_relation_preservation d.tosubmodule_morphism (d_F_H_dependent d hX hφ h) hz).2.2.le
end submodule_morphism

section structure_good_function
variable {S : ℕ → full_equivalence_data a}
theorem tendsto_f_component_exists_limit {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : finsupp_zmod_p p} (frame_derivative_formula : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : full_equivalence_data a, X.f 0 = x → X.F v = y := by
  obtain ⟨i, hi⟩ := nonzero_vector_has_nonzero_coefficient frame_derivative_formula
  obtain ⟨g, hg⟩ := exists_g_matching_F_H (a := a) (dual_basis_finite_support i) hi
  refine ⟨a.to_module_map g x, ?_, fun X e => by rw [(hg X).1, e]⟩
  simpa only [(hg _).1, Function.comp_def] using ((group_action_continuous_duality_and_group_action a g).tendsto x).comp h
theorem tendsto_h_component_exists_limit {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : quotient_etale_pderiv_vanishing p} (hφ : is_nonzero_vanishing_eventually p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : full_equivalence_data a, X.h 0 = x → X.H φ = y := by
  obtain ⟨v, frame_derivative_formula⟩ := nonzero_functional_has_nonzero_value hφ
  obtain ⟨g, hg⟩ := exists_g_matching_F_H (a := a) hφ frame_derivative_formula
  refine ⟨a.to_module_map g x, ?_, fun X e => by rw [(hg X).2, e]⟩
  simpa only [(hg _).2, Function.comp_def] using ((group_action_continuous_duality_and_group_action a g).tendsto x).comp h
theorem relation_closed_under_limits_duality_and_group_action (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, all_four_evals_vanish (S n) Y) : all_four_evals_vanish X Y := by
  obtain ⟨y, hy, eval_mv_poly_map⟩ := tendsto_f_component_exists_limit hf (basis_ne_zero_x 1)
  obtain ⟨z, hz, int_mv_polynomial_eval⟩ := tendsto_h_component_exists_limit hh (dual_basis_finite_support 1)
  rw [← eval_mv_poly_map X rfl] at hy
  rw [← int_mv_polynomial_eval X rfl] at hz
  have cl := Y.H_dominates_image.mirror_set_is_sublattice.closed
  exact ⟨cl.mem_of_tendsto hf (.of_forall fun n => (h n).1), cl.mem_of_tendsto hh (.of_forall fun n => (h n).2.1),
    cl.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1), cl.mem_of_tendsto hz (.of_forall fun n => (h n).2.2.2)⟩
end structure_good_function
section Cont
variable {E : Type*} [MetricSpace E] [normed_smul_metric_space E] {x y : ℕ → E} {x' y' : E}
theorem inner_product_tendsto (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => inner_product_form (x n) (y n)) atTop (𝓝 (inner_product_form x' y')) := by
  simpa only [Function.comp_def] using (inner_continuous_normed_cone_structure_2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
theorem binary_op_zero_preserved_under_limits_duality_and_group_action_2 (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) (h : ∀ n, inner_product_form (x n) (y n) = 0) :
    inner_product_form x' y' = 0 := tendsto_nhds_unique (inner_product_tendsto hx hy) (by simpa only [h] using tendsto_const_nhds)
theorem box2_op_continuous [katet_metric_space E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (infop_continuous.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cont

end entropy_decomposition_determinant.probabilistic_independence_bounds.duality_and_group_action
