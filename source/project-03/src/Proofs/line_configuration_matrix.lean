module
public import Proofs.tree_matrix_places

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem configuration_data.exists_line_configuration_with_exponent_identity {s : graph_data_with_weight_condition} (inf good : Bool) {L : Set s.extended_vertex_type}
    {c : Fin (fiber_dim_formula s.σ.g 4) → s.extended_vertex_type} (hc : ∀ l, c l ∈ L)
    {γ : Fin (fiber_dim_formula s.σ.g 4) → Fin (fiber_dim_formula s.σ.g 4) → ℕ} (hγ : ∀ l, ∑ a, γ l a < s.σ.degree_param_map_ring_hom_group * s.β.d)
    {i : Fin (fiber_dim_formula s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.local_height_error_bound) :
    ∃ t : configuration_data s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : extended_fiber_index s.σ.g → K) l,
        ∏ j, u j ^ (t.poly_implies_tower_bound l j : ℕ) = ∏ a, u (s.pivot_as_sum_inl a) ^ γ l a := by
  let e : Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → ℕ :=
    fun l j => ∑ a, if j = s.pivot_as_sum_inl a then γ l a else 0
  have he : ∀ l j, e l j < s.σ.degree_param_map_ring_hom_group * s.β.d := fun l j =>
    (Finset.sum_le_sum fun a _ => by split_ifs <;> omega).trans_lt (hγ l)
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            poly_implies_tower_bound := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            bump_function := fun l a j => ⟨e l j + if j = s.pivot_as_sum_inl a then 1 else 0, by
              have := he l j
              show _ < s.σ.degree_param_map_ring_hom_group * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            weighted_cone_sum_is_cone_element := hc
            bump_fn_eq_coeff_plus_pivot := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (∑ a, if j = s.pivot_as_sum_inl a then γ l a else 0) = _
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [pow_ite]

theorem configuration_data.nonzero_fibonacci_coefficient {s : graph_data_with_weight_condition} (inf good : Bool) {L : Set s.extended_vertex_type}
    {c : Fin (fiber_dim_formula s.σ.g 4) → s.extended_vertex_type} (hc : ∀ l, c l ∈ L) {γ : Fin (fiber_dim_formula s.σ.g 4) → ℕ}
    (hγ : ∀ l, γ l < s.σ.degree_param_map_ring_hom_group * s.β.d) {i : Fin (fiber_dim_formula s.σ.g 4) → ℕ} (hi : ∀ l, i l ≤ s.local_height_error_bound) :
    ∃ t : configuration_data s, t.infinite = inf ∧ t.good = good ∧ t.lines = L ∧ t.line = c ∧ (∀ l, (t.index l : ℕ) = i l) ∧
      ∀ (K : Type) [CommRing K] (u : extended_fiber_index s.σ.g → K) l, ∏ j, u j ^ (t.poly_implies_tower_bound l j : ℕ) = u (.inr false) ^ γ l := by
  let e : Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → ℕ := fun l j => if j = .inr false then γ l else 0
  have he : ∀ l j, e l j < s.σ.degree_param_map_ring_hom_group * s.β.d := fun l j => by
    have := hγ l
    show (if j = .inr false then γ l else 0) < _
    split_ifs <;> omega
  refine ⟨{ infinite := inf, good := good, lines := L, line := c
            poly_implies_tower_bound := fun l j => ⟨e l j, Nat.lt_succ_of_lt (he l j)⟩
            bump_function := fun l a j => ⟨e l j + if j = s.pivot_as_sum_inl a then 1 else 0, by
              have := he l j
              show _ < s.σ.degree_param_map_ring_hom_group * s.β.d + 1
              split_ifs <;> omega⟩
            index := fun l => ⟨i l, Nat.lt_succ_of_le (hi l)⟩
            weighted_cone_sum_is_cone_element := hc
            bump_fn_eq_coeff_plus_pivot := fun _ _ _ => rfl }, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro K _ u l
  show ∏ j, u j ^ (if j = .inr false then γ l else 0) = _
  simp [pow_ite]

theorem graph_data_with_weight_condition.parameter_size_inequalities (s : graph_data_with_weight_condition) :
    s.σ.degree_param_map_ring_hom_group * s.β.d * (4 * s.auxiliary_degree_sq_plus_r) ≤ s.local_height_error_bound ∧
      4 * s.auxiliary_degree_sq_plus_r + s.σ.degree_param_map_ring_hom_group * s.β.d ≤ s.local_height_error_bound ∧
      s.σ.degree_param_map_ring_hom_group * s.β.d * ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) ≤ s.local_height_error_bound := by
  have hk : 1 ≤ Fintype.card (extended_fiber_index s.σ.g) := by
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hP : 8 ≤ s.σ.degree_param_map_ring_hom_group := by
    have := s.σ.two_le
    unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
    omega
  have hy : 1 ≤ s.auxiliary_degree_sq_plus_r := by
    have : 1 ≤ s.σ.degree_param_map_ring_hom_group ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold graph_data_with_weight_condition.auxiliary_degree_sq_plus_r
    omega
  have hW : 4 * s.auxiliary_degree_sq_plus_r ≤ (8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r := Nat.mul_le_mul_right _ (by omega)
  show s.σ.degree_param_map_ring_hom_group * s.β.d * (4 * s.auxiliary_degree_sq_plus_r) ≤ Fintype.card (extended_fiber_index s.σ.g) * (s.σ.degree_param_map_ring_hom_group * s.β.d + 1) *
      ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) ∧
    4 * s.auxiliary_degree_sq_plus_r + s.σ.degree_param_map_ring_hom_group * s.β.d ≤ Fintype.card (extended_fiber_index s.σ.g) * (s.σ.degree_param_map_ring_hom_group * s.β.d + 1) *
      ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) ∧
    s.σ.degree_param_map_ring_hom_group * s.β.d * ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) ≤
      Fintype.card (extended_fiber_index s.σ.g) * (s.σ.degree_param_map_ring_hom_group * s.β.d + 1) * ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r)
  generalize (8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r = W at hW ⊢
  generalize s.σ.degree_param_map_ring_hom_group * s.β.d = x
  generalize s.auxiliary_degree_sq_plus_r = y at hy hW ⊢
  generalize Fintype.card (extended_fiber_index s.σ.g) = k at hk ⊢
  have h1 : (x + 1) * W ≤ k * (x + 1) * W := by
    rw [Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hk
  have h2 : x * W ≤ (x + 1) * W := Nat.mul_le_mul_right W (Nat.le_succ x)
  have h3 : x * (4 * y) ≤ x * W := Nat.mul_le_mul_left x hW
  have h4 : (x + 1) * (4 * y) ≤ (x + 1) * W := Nat.mul_le_mul_left (x + 1) hW
  have h5 : x ≤ x * (4 * y) := Nat.le_mul_of_pos_right x (by omega)
  refine ⟨by omega, ?_, by omega⟩
  have : (x + 1) * (4 * y) = x * (4 * y) + 4 * y := by ring
  omega

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) {f : fiber_index_type s.σ.g → X.K}

theorem coefficient_expansion_formula_perturbed_var_map_bounds (hf : ∀ i, f i ∈ X.core_K_indexed i.1.1) (t : configuration_data s) (sc : extended_fiber_index s.σ.g → X.F)
    (l a : Fin (fiber_dim_formula s.σ.g 4)) :
    C.matrix_from_tree f t sc l a = ((C.build_frame (t.line l)).trace_polynomial
      ((C.build_frame (t.line l)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.poly_implies_tower_bound l c : ℕ))).coeff (t.index l) * sc (s.pivot_as_sum_inl a) := by
  have H_product_rule : ∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.bump_function l a c : ℕ) =
      sc (s.pivot_as_sum_inl a) • ((C.build_frame (t.line l)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.poly_implies_tower_bound l c : ℕ)) := by
    simp_rw [t.bump_fn_eq_coeff_plus_pivot, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, smul_mul_assoc]
    rfl
  have hreg : (C.build_frame (t.line l)).is_integral_over_adjoin ((C.build_frame (t.line l)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
      ∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.poly_implies_tower_bound l c : ℕ)) :=
    ((C.combined_filtration_bound hf (t.line l) (s.pivot_as_sum_inl a)).mul
      (Frame.valuation_fintype_prod_pow (fun c => (C.combined_filtration_bound hf (t.line l) c).smul (sc c)) _)).1
  show ((C.build_frame (t.line l)).trace_polynomial (∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.bump_function l a c : ℕ))).coeff
    (t.index l) = _
  rw [H_product_rule, Frame.poly_map_smul hreg, coeff_smul, smul_eq_mul, mul_comm]

theorem matrix_invertibility_from_coefficient_identity (hf : ∀ i, f i ∈ X.core_K_indexed i.1.1) (t : configuration_data s) {sc : extended_fiber_index s.σ.g → X.F}
    (eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ a, sc (s.pivot_as_sum_inl a) ≠ 0) {M : Matrix (Fin (fiber_dim_formula s.σ.g 4)) (Fin (fiber_dim_formula s.σ.g 4)) X.F}
    (hM : M * (Matrix.of fun l a => ((C.build_frame (t.line l)).trace_polynomial
      ((C.build_frame (t.line l)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.poly_implies_tower_bound l c : ℕ))).coeff (t.index l)) = 1) :
    ∃ N, N * C.matrix_from_tree f t sc = 1 ∧ ∀ a j, sc (s.pivot_as_sum_inl a) * N a j = M a j := by
  have h_const_apply : C.matrix_from_tree f t sc = (Matrix.of fun l a => ((C.build_frame (t.line l)).trace_polynomial
      ((C.build_frame (t.line l)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
        ∏ c, (sc c • C.scalar_family_evaluation f (t.line l) c) ^ (t.poly_implies_tower_bound l c : ℕ))).coeff (t.index l) :
        Matrix (Fin (fiber_dim_formula s.σ.g 4)) (Fin (fiber_dim_formula s.σ.g 4)) X.F) *
      Matrix.diagonal fun a => sc (s.pivot_as_sum_inl a) := by
    ext l a
    rw [Matrix.mul_diagonal, C.coefficient_expansion_formula_perturbed_var_map_bounds hf]
    rfl
  refine ⟨Matrix.diagonal (fun a => (sc (s.pivot_as_sum_inl a))⁻¹) * M, ?_, fun a j => ?_⟩
  · rw [h_const_apply, Matrix.mul_assoc, ← Matrix.mul_assoc M]
    erw [hM]
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (eval2_homogeneous_scaling_compatible_embedding_lifting a)
  · rw [Matrix.diagonal_mul, ← mul_assoc, mul_inv_cancel₀ (eval2_homogeneous_scaling_compatible_embedding_lifting a), one_mul]

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
