module
public import Proofs.weight_vector_bounds
public import Proofs.p_adic_filter_trace_bound

@[expose] public section

noncomputable section

open entropy_decomposition_determinant valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem cell_solution_data.validity_conditions_ring_homomorphism_compatibility.coefficient_valuation_property {s : graph_data_with_weight_condition} {φ A : Type} [Finite φ] [CommRing A] {t : cell_solution_data s φ A}
    {c : cell_data s φ} (h : t.validity_conditions_ring_homomorphism_compatibility c) : def_approximation_property_linear_recurrence_and_polynomial_bounds (t.curry_at_pair c) (t.summand_weight c) := by
  classical
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact ⟨0, fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩⟩
  have := Fintype.ofFinite φ
  obtain ⟨D, hD⟩ := h.classes.recurrence_universal_solution h.base
  set K₀ := Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types with hK₀
  refine ⟨s.σ.degree_param_map_ring_hom_group + c.A + 13 + D * (3 + K₀), fun p _ hp x₀ => ?_⟩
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
  have h_height_bound_34 := (t.pair_data_map x₀.reduce_element).base.basis_element_in_module (low_rank_decomposition_circuit_complexity_encoding_3 x₀) ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, kernel_nonzero⟩ := valuation_eigenfunction_def.nonvanishing_eigenfunction_product
    ((t.pair_data_map x₀.reduce_element).base.implies_integrality (low_rank_decomposition_circuit_complexity_encoding_3 x₀))
    ((t.pair_data_map x₀.reduce_element).base.degree_at_least_two (low_rank_decomposition_circuit_complexity_encoding_3 x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) h_height_bound_34 hδ
  let Φ : witt_vector_product_type p A := fun x => eval_finite_support_sum (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (low_rank_decomposition_circuit_complexity_encoding_3 x).ξ
    (((∏ n, (t.pair_data_map x.reduce_element).basis_element_cell_solution_validity (low_rank_decomposition_circuit_complexity_encoding_3 x) (τ n)) *
      (t.pair_data_map x.reduce_element).base.basis_element_eval (low_rank_decomposition_circuit_complexity_encoding_3 x) ⟨w, a⟩) • (t.pair_data_map x.reduce_element).lift_coord_map c (low_rank_decomposition_circuit_complexity_encoding_3 x) f₀ ^ p)
  refine ⟨Φ, kernel_nonzero, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q h_comap_iff hQ using fun l => hD p f (c.line f l) (c.perturbation_in_ball f l) (c.weight_vector_construction p f l τ ⟨w, a⟩)
  have morphism_evaluation_at_points : t.classes.curry_at_pair c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f ⊆ t.curry_at_pair c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have h_pos_zero_two : ∀ z ∈ t.curry_at_pair c f, lift_to_power_ring p z ∈ witt_filter_submodule p (t.curry_at_pair c f) 1 := fun z hz => generator_mem_filtration_one hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      witt_filter_submodule p (t.curry_at_pair c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.weight_vector_construction p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.weight_vector_sum_bound p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.weight_vector_construction p f l τ ⟨w, a⟩ i + 1)
    · exact monotone_in_subset_and_degree morphism_evaluation_at_points (by omega) (((h_comap_iff l) _).1 hi)
    · rw [((h_comap_iff l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨lift_to_power_ring p (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r * (∏ n, lift_to_power_ring p (t.θ f (τ n))) *
      ∑ l, lift_to_power_ring p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : lift_to_power_ring p (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r ∈ witt_filter_submodule p (t.curry_at_pair c f) (r * 1) :=
      pow_mem_filtration (h_pos_zero_two _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, lift_to_power_ring p (t.θ f (τ n)) ∈ witt_filter_submodule p (t.curry_at_pair c f) (∑ _n : Fin m, 1) :=
      finset_prod_mem_filtration _ fun n _ => h_pos_zero_two _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, lift_to_power_ring p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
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
    have hL : ∀ z, lift_to_power_ring p z x = x.reduce_element z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
