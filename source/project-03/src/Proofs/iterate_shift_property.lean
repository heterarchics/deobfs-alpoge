module
public import Proofs.trace_poly_representation
public import Proofs.p_divisibility_property
public import Proofs.coefficient_valuation_property

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module bounded_height_framework.V.algebraic_independence_bounding
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem cell_solution_data.validity_conditions_ring_homomorphism_compatibility.iterate_shift_property {s : graph_data_with_weight_condition} {φ A : Type} [CommRing A] {t : cell_solution_data s φ A}
    {c : cell_data s φ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} (h : t.validity_conditions_ring_homomorphism_compatibility c) (hs : s.model_bounded (G^[i] b))
    (hc : c.model_bounded (G^[i] b)) (total_coeff_degree : t.model_bounded (trivial_size_measure A) (G^[i] b)) :
    has_p_divisibility_property (G^[i + 20] b) (t.curry_at_pair c) (t.summand_weight c) := by
  classical
  set K₀ := Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types with hK₀
  obtain ⟨D, hD, hDf⟩ := table_data.validity_conditions_ring_homomorphism_compatibility.trace_polynomial_representation_linear_recurrence_and_polynomial_bounds hG h.base h.classes total_coeff_degree.classes
  have hk : s.σ.degree_param_map_ring_hom_group + c.A + 13 + D * (3 + K₀) ≤ G^[i + 20] b := by
    have hF : Fintype.card (extended_fiber_index s.σ.g) ≤ G^[i + 11] b :=
      Fintype.card_eq_nat_card.trans_le (extended_fiber_index_card_bound hG hs.model.genus_2)
    have hT : s.degree_bound_extended_vertex_fiber_types ≤ G^[i + 11] b := hG.up (hs.degree_bound_bound hG) (by omega)
    have hK : K₀ ≤ G^[i + 12] b := hG.dual_scalar_mul_le hF hT
    have h3 : 3 + K₀ ≤ G^[i + 13] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.iterate_bound_1000 (i := i + 10) (by norm_num)) hK
    have prod_ne_zero_3 : D * (3 + K₀) ≤ G^[i + 14] b := hG.dual_scalar_mul_le (hG.up hD (by omega)) h3
    have hP : s.σ.degree_param_map_ring_hom_group ≤ G^[i + 14] b := hG.up (hs.model.degree_param_bound hG) (by omega)
    have hA : c.A ≤ G^[i + 14] b := hG.up hc.graded_unit_scaling_alg_hom (by omega)
    have h₁ : s.σ.degree_param_map_ring_hom_group + c.A ≤ G^[i + 15] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hP hA
    have h₂ : s.σ.degree_param_map_ring_hom_group + c.A + 13 ≤ G^[i + 16] b :=
      hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h₁ (hG.iterate_bound_1000 (i := i + 13) (by norm_num))
    have h₃ : s.σ.degree_param_map_ring_hom_group + c.A + 13 + D * (3 + K₀) ≤ G^[i + 17] b :=
      hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h₂ (hG.up prod_ne_zero_3 (by omega))
    exact hG.up h₃ (by omega)
  refine has_p_divisibility_property.mono ?_ hk
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩
  intro p _ hp x₀
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, j, hM, hj, hj', hmp⟩ := natural_number_decomposition_linear_recurrence_and_polynomial_bounds (n := 4) (by norm_num) hp3
  have hg := s.σ.two_le
  let w : valuation_subring_structure s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  have hC : ∀ x : witt_vector_ring_hom p A, Nonempty (core_extension_data (t.pair_data_map x.reduce_element).base.core) := fun x =>
    (h.map x.reduce_element).base.core.core_extension_nonempty (char_p_implies _ (by omega))
  let low_rank_decomposition_circuit_complexity_encoding_3 : ∀ x : witt_vector_ring_hom p A, core_extension_data (t.pair_data_map x.reduce_element).base.core := fun x => (hC x).some
  have hf : ∀ x : witt_vector_ring_hom p A, def_zsmul_submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (low_rank_decomposition_circuit_complexity_encoding_3 x).ξ 4 ≤
      Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Set.range ((t.pair_data_map x.reduce_element).basis_element_cell_solution_validity (low_rank_decomposition_circuit_complexity_encoding_3 x))) :=
    fun x =>
    (h.map x.reduce_element).base.span_contains_submodule (low_rank_decomposition_circuit_complexity_encoding_3 x) (valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le)
  have hα : ∀ x : witt_vector_ring_hom p A, ∀ f, valuation_eigenfunction_def (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (low_rank_decomposition_circuit_complexity_encoding_3 x).ξ ((t.pair_data_map x.reduce_element).basis_element_cell_solution_validity (low_rank_decomposition_circuit_complexity_encoding_3 x))
      (fun a => if a = c.pivot then 1 else 0) ((t.pair_data_map x.reduce_element).lift_coord_map c (low_rank_decomposition_circuit_complexity_encoding_3 x) f) := fun x f =>
    (h.map x.reduce_element).pivot_identity (low_rank_decomposition_circuit_complexity_encoding_3 x) f
  have hη : def_zsmul_submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (low_rank_decomposition_circuit_complexity_encoding_3 x₀).ξ j ≤ Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (Set.range fun a => (t.pair_data_map x₀.reduce_element).base.basis_element_eval (low_rank_decomposition_circuit_complexity_encoding_3 x₀) ⟨w, a⟩) :=
    (h.map x₀.reduce_element).base.span_contains_submodule (low_rank_decomposition_circuit_complexity_encoding_3 x₀) w
  have h_height_bound_33 := (t.pair_data_map x₀.reduce_element).base.basis_element_in_module (low_rank_decomposition_circuit_complexity_encoding_3 x₀) ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, kernel_nonzero⟩ := valuation_eigenfunction_def.nonvanishing_eigenfunction_product
    ((t.pair_data_map x₀.reduce_element).base.implies_integrality (low_rank_decomposition_circuit_complexity_encoding_3 x₀))
    ((t.pair_data_map x₀.reduce_element).base.degree_at_least_two (low_rank_decomposition_circuit_complexity_encoding_3 x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) h_height_bound_33 hδ
  let Φ : witt_vector_product_type p A := fun x => eval_finite_support_sum (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (low_rank_decomposition_circuit_complexity_encoding_3 x).ξ
    (((∏ n, (t.pair_data_map x.reduce_element).basis_element_cell_solution_validity (low_rank_decomposition_circuit_complexity_encoding_3 x) (τ n)) *
      (t.pair_data_map x.reduce_element).base.basis_element_eval (low_rank_decomposition_circuit_complexity_encoding_3 x) ⟨w, a⟩) • (t.pair_data_map x.reduce_element).lift_coord_map c (low_rank_decomposition_circuit_complexity_encoding_3 x) f₀ ^ p)
  refine ⟨Φ, kernel_nonzero, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q h_comap_iff hQ using fun l => hDf p f (c.line f l) (c.weighted_cone_sum_is_cone_element f l) (c.weight_vector_construction p f l τ ⟨w, a⟩)
  have morphism_evaluation_at_points : t.classes.curry_at_pair c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f ⊆ t.curry_at_pair c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have h_pos_zero_two : ∀ z ∈ t.curry_at_pair c f, ghost_var_zero p z ∈ witt_filter_submodule p (t.curry_at_pair c f) 1 := fun z hz => generator_mem_filtration_one hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      witt_filter_submodule p (t.curry_at_pair c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.weight_vector_construction p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.weight_vector_sum_bound p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.weight_vector_construction p f l τ ⟨w, a⟩ i + 1)
    · exact monotone_in_subset_and_degree morphism_evaluation_at_points (by omega) (((h_comap_iff l) _).1 hi)
    · rw [((h_comap_iff l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨ghost_var_zero p (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r * (∏ n, ghost_var_zero p (t.θ f (τ n))) *
      ∑ l, ghost_var_zero p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : ghost_var_zero p (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r ∈ witt_filter_submodule p (t.curry_at_pair c f) (r * 1) :=
      pow_mem_filtration (h_pos_zero_two _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, ghost_var_zero p (t.θ f (τ n)) ∈ witt_filter_submodule p (t.curry_at_pair c f) (∑ _n : Fin m, 1) :=
      finset_prod_mem_filtration _ fun n _ => h_pos_zero_two _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, ghost_var_zero p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
        witt_filter_submodule p (t.curry_at_pair c f) (p * 1 + D * (m + 1 + p + p * K₀ + 1)) :=
      Submodule.sum_mem _ fun l _ =>
        mul_mem_filtration (pow_mem_filtration (h_pos_zero_two _ (Set.mem_union_right _ ⟨l, rfl⟩)) p) (hcoeff l)
    refine monotone_in_subset_and_degree subset_rfl ?_ (mul_mem_filtration (mul_mem_filtration h1 h2) h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hN : D * (m + 1 + p + p * K₀ + 1) ≤ D * (3 + K₀) * p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)
    nlinarith
  · funext x
    have hx := (t.pair_data_map x.reduce_element).base.implies_integrality (low_rank_decomposition_circuit_complexity_encoding_3 x)
    have hmono := filtration_prod_mul_closed (k := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (x := (low_rank_decomposition_circuit_complexity_encoding_3 x).ξ) (n := 4) (j := j)
      (f := fun n => (t.pair_data_map x.reduce_element).basis_element_cell_solution_validity (low_rank_decomposition_circuit_complexity_encoding_3 x) (τ n))
      (fun n => (t.pair_data_map x.reduce_element).base.basis_element_in_module (low_rank_decomposition_circuit_complexity_encoding_3 x) ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, τ n⟩)
      ((t.pair_data_map x.reduce_element).base.basis_element_in_module (low_rank_decomposition_circuit_complexity_encoding_3 x) ⟨w, a⟩)
    have h4 : 4 * m + j + p = p * 4 + 1 := hM
    have h_nonzero_conductor : (t.pair_data_map x.reduce_element).summand_weight c f = x.reduce_element (t.summand_weight c f) := by
      simp only [cell_solution_data.summand_weight, cell_solution_data.pair_data_map, coefficient_data.pair_data_map, map_mul, map_pow]
    change eval_finite_support_sum _ _ _ = _
    rw [valuation_eigenfunction_def.valuation_eigenfunction_power_uniqueness hx h4 (hf x) (hα x f₀) (hα x f) hmono,
      (h.map x.reduce_element).power_p_sum_formula (low_rank_decomposition_circuit_complexity_encoding_3 x) f τ ⟨w, a⟩ (show 6 ≤ j by omega) (show j ≤ 9 by omega)
        (show 4 * m + j + p = p * 4 + 1 from hM) hr (fun l => hQ l x (low_rank_decomposition_circuit_complexity_encoding_3 x)), h_nonzero_conductor]
    have hL : ∀ z, ghost_var_zero p z x = x.reduce_element z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl


end bounded_height_framework.linear_recurrence_and_polynomial_bounds
