module
public import Proofs.fiber_graph_weight_data
public import Proofs.lattice_map_fundamentals
public import Proofs.polynomial_degree_bounds

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {R S : Type} [CommRing R] [CommRing S]

theorem graph_data_with_weight_condition.weight_positive_linear_recurrence_and_polynomial_bounds (s : graph_data_with_weight_condition) (η : s.extended_vertex_type) : 0 < s.weight_map_extended_vertex_fiber_types η := by
  rcases η with c | v
  · simp [graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types]
  · simpa [graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types] using s.β.d_pos

theorem graph_data_with_weight_condition.s_eta_bound (s : graph_data_with_weight_condition) (η : s.extended_vertex_type) : s.σ.degree_param_map_ring_hom_group * s.weight_map_extended_vertex_fiber_types η < s.degree_bound_extended_vertex_fiber_types := by
  have hd := s.β.d_pos
  rcases η with c | v
  · simp only [graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types, graph_data_with_weight_condition.degree_bound_extended_vertex_fiber_types, Sum.elim_inl, mul_one]
    have := Nat.mul_le_mul_left s.σ.degree_param_map_ring_hom_group hd
    omega
  · simp [graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types, graph_data_with_weight_condition.degree_bound_extended_vertex_fiber_types]

namespace coefficient_data

variable (b : coefficient_data s R) (f : R →+* S)

theorem map_compatible_with_ring_homomorphism_compatibility_2 (c : s.σ.Γ) : (b.pair_data_map f).eqn_poly c = (b.eqn_poly c).map (mapRingHom f) :=
  hyperbolic_graph_data.poly_c_map_ring_hom f b.core c

theorem map_compatible_with_ring_homomorphism_compatibility_3 (c : s.σ.Γ) (t : s.σ.poly_degree_bound_structure) : (b.pair_data_map f).index_zero_index_type_constructors_3 c t = (b.index_zero_index_type_constructors_3 c t).map (mapRingHom f) :=
  hyperbolic_graph_data.poly_cs_map_ring_hom f b.core c t

theorem map_compatible_with_ring_homomorphism_compatibility_4 (i : Fin s.β.r) : (b.pair_data_map f).gen_element_of_index_schanuel_main_existence i = f (b.gen_element_of_index_schanuel_main_existence i) := rfl

theorem map_compatible_with_ring_homomorphism_compatibility_5 (q : gowers_sphere_energy_bounds (Fin s.β.r)) : (b.pair_data_map f).ratio_def q = f (b.ratio_def q) := by
  simp only [ratio_def, map_compatible_with_ring_homomorphism_compatibility_4, map_mul, map_sub]
  rfl

theorem map_compatible_with_ring_homomorphism_compatibility_6 (η : s.extended_vertex_type) : (b.pair_data_map f).branch_polynomial_map η = (b.branch_polynomial_map η).map f := by
  rcases η with c | v
  · simp [branch_polynomial_map]
  · simp only [branch_polynomial_map, Sum.elim_inr]
    exact tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2 f b.branch

theorem map_compatible_with_ring_homomorphism_compatibility_7 (η : s.extended_vertex_type) : (b.pair_data_map f).sequence_term η = f (b.sequence_term η) := by
  rcases η with c | v
  · simp [sequence_term]
  · rfl

theorem map_num_eq (η : s.extended_vertex_type) : (b.pair_data_map f).aux_diameter_fn η = f (b.aux_diameter_fn η) := by
  rcases η with c | v
  · simp [aux_diameter_fn]
  · simp only [aux_diameter_fn, Sum.elim_inr, map_compatible_with_ring_homomorphism_compatibility_4, map_sub]

theorem map_denom_eq (η : s.extended_vertex_type) : (b.pair_data_map f).branch_inverse_value η = f (b.branch_inverse_value η) := by
  rcases η with c | v
  · simp [branch_inverse_value]
  · rfl

theorem map_embedding_eq (η : s.extended_vertex_type) : (b.pair_data_map f).shifted_branch_polynomial η = (b.shifted_branch_polynomial η).map f := by
  simp only [shifted_branch_polynomial, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, map_denom_eq,
    map_compatible_with_ring_homomorphism_compatibility_6, map_compatible_with_ring_homomorphism_compatibility_7]

theorem map_poly_eq (η : s.extended_vertex_type) :
    (b.pair_data_map f).auxiliary_polynomial_pair η = (b.auxiliary_polynomial_pair η).map (mapRingHom f) := by
  rcases η with c | v
  · simp only [auxiliary_polynomial_pair, map_compatible_with_ring_homomorphism_compatibility_2, derivative_map, Polynomial.map_pow]
  · have hr : (b.pair_data_map f).ratio_def = fun q => f (b.ratio_def q) := funext (map_compatible_with_ring_homomorphism_compatibility_5 b f)
    simp only [auxiliary_polynomial_pair, hr, pair_polynomial_map_ring_hom, map_embedding_eq, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_comp]

theorem map_scaled_eq (sc : extended_fiber_index s.σ.g → R) (η : s.extended_vertex_type) :
    (b.pair_data_map f).build_frame (fun i => f (sc i)) η = (b.build_frame sc η).pair_data_map f := by
  simp only [build_frame, hilbert_iancu_data.pair_data_map, map_compatible_with_ring_homomorphism_compatibility_2, map_compatible_with_ring_homomorphism_compatibility_6, map_compatible_with_ring_homomorphism_compatibility_7, map_num_eq,
    map_denom_eq, hilbert_iancu_data.mk.injEq, true_and]
  refine ⟨rfl, funext fun c => ?_, trivial⟩
  rcases c with i | _ | _
  · simp [map_compatible_with_ring_homomorphism_compatibility_3, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rfl
  · simp [Polynomial.map_mul, Polynomial.map_C]
  · simp [map_poly_eq, Polynomial.map_mul, Polynomial.map_C]

theorem scaled_embedding_invariant (sc : extended_fiber_index s.σ.g → R) (η : s.extended_vertex_type) : (b.build_frame sc η).shifted_branch_polynomial = b.shifted_branch_polynomial η := rfl

theorem map_map_eq_comp {T : Type} [CommRing T] (g : S →+* T) : (b.pair_data_map f).pair_data_map g = b.pair_data_map (g.comp f) := by
  simp only [pair_data_map, RingHom.comp_apply, Polynomial.map_map, mapRingHom_comp]

theorem core_satisfies_condition (c : s.σ.Γ) : coeff_one_and_degree_le s.σ.degree_param_map_ring_hom_group (b.eqn_poly c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.eqn_poly c) 0]⟩
  · exact monic_degree_eq_implies_coeff_one (hyperbolic_graph_data.poly_c_is_monic _ _) (hyperbolic_graph_data.poly_c_nat_degree _ _)

theorem branch_satisfies_condition (η : s.extended_vertex_type) : coeff_one_and_degree_le (s.weight_map_extended_vertex_fiber_types η) (b.branch_polynomial_map η) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.branch_polynomial_map η) 0]⟩
  rcases η with c | v
  · exact monic_degree_eq_implies_coeff_one monic_X (by simp [branch_polynomial_map, graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types])
  · exact monic_degree_eq_implies_coeff_one (tower_data_linear_recurrence_and_polynomial_bounds.monic_tree_polynomial_construction _) (tower_data_linear_recurrence_and_polynomial_bounds.nat_degree_eq _)

theorem exists_finite_set_lifting : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ b' : coefficient_data s A, b'.pair_data_map A.subtype = b := by
  refine ⟨Set.range b.core ∪ Set.range b.branch ∪
      Set.range (fun p : Σ k : valuation_subring_structure s.σ.g, Fin (fiber_dim_formula s.σ.g k.1) × bounded_degree_index (k.1 * s.σ.degree_param_map_ring_hom_group ^ 2) =>
        b.left p.1 p.2.1 p.2.2) ∪ {b.U, b.h_coefficient_2, b.q, b.computable_inv_computable_function_closure_2} ∪
      ⋃ η, bivariate_coeff_range (b.product_except_index η) ∪ coeff_range (b.denom η) ∪ coeff_range (b.poly_coeff_map η), ?_, fun A hA => ?_⟩
  · exact ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.toFinite _)).union (Set.finite_iUnion fun η =>
        ((finite_zero_set_bivariate _).union (finite_zero_set_univariate _)).union (finite_zero_set_univariate _))
  choose cof h_product_bound_3 using fun η => coefficients_in_subring_lift_bivariate (A := A) (q := b.product_except_index η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩))
  choose den hden using fun η => lattice_lift_subring (A := A) (q := b.denom η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩))
  choose leaf_2 hwit using fun η => lattice_lift_subring (A := A) (q := b.poly_coeff_map η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩))
  refine ⟨⟨fun l => ⟨b.core l, hA (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))⟩,
    fun l => ⟨b.branch l, hA (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))⟩,
    fun k a c => ⟨b.left k a c, hA (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))⟩,
    ⟨b.U, hA (Or.inl (Or.inr (Or.inl rfl)))⟩, ⟨b.h_coefficient_2, hA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩,
    ⟨b.q, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    ⟨b.computable_inv_computable_function_closure_2, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, cof, den, leaf_2, b.degree_bound_3⟩, ?_⟩
  simp only [pair_data_map, h_product_bound_3, hden, hwit]
  rfl

variable {b}

theorem scaled_branch_condition (h : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution b.branch b.core) (sc : extended_fiber_index s.σ.g → R) (η : s.extended_vertex_type) :
    (b.build_frame sc η).good_pair_condition_lattice_auxiliary_polynomial s.σ.degree_param_map_ring_hom_group (s.weight_map_extended_vertex_fiber_types η) := by
  refine ⟨b.core_satisfies_condition _, b.branch_satisfies_condition η, ?_⟩
  rcases η with c | v
  · simp [build_frame, aux_diameter_fn, branch_inverse_value]
  · exact h.inverse _ _ (Ne.symm v.2.1)

private theorem map_wiedemann_expression (η : s.extended_vertex_type) :
    (b.product_except_index η * (derivative (b.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group * C (derivative (b.branch_polynomial_map η))) -
      C (C (b.aux_diameter_fn η)) * b.auxiliary_polynomial_pair η * C ((b.denom η).comp (b.shifted_branch_polynomial η))).map (mapRingHom f) =
    (b.pair_data_map f).product_except_index η * (derivative ((b.pair_data_map f).eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group *
      C (derivative ((b.pair_data_map f).branch_polynomial_map η))) - C (C ((b.pair_data_map f).aux_diameter_fn η)) * (b.pair_data_map f).auxiliary_polynomial_pair η *
      C (((b.pair_data_map f).denom η).comp ((b.pair_data_map f).shifted_branch_polynomial η)) := by
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, coe_mapRingHom,
    derivative_map, map_compatible_with_ring_homomorphism_compatibility_2, map_compatible_with_ring_homomorphism_compatibility_6, map_num_eq, map_poly_eq, map_embedding_eq,
    Polynomial.map_comp]
  rfl

theorem validity_conditions_ring_homomorphism_compatibility.map (h : b.validity_conditions_ring_homomorphism_compatibility) : (b.pair_data_map f).validity_conditions_ring_homomorphism_compatibility := by
  refine ⟨h.core.map f, h.branch.map f, fun k => (h.independent k).map f, ?_, ?_, fun η => (h.nonzero η).map f,
    fun η => ?_⟩
  · change f b.U * f b.h_coefficient_2 = 1
    rw [← map_mul, h.h_inv_2, map_one]
  · change f b.q * f b.computable_inv_computable_function_closure_2 = 1
    rw [← map_mul, h.q_mul_inv_eq_one, map_one]
  · have := Polynomial.map_dvd (mapRingHom f) (h.product_except_index η)
    rw [map_wiedemann_expression, ← map_compatible_with_ring_homomorphism_compatibility_2] at this
    exact this

private theorem injective_family_exists {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)]
    {f : ∀ o, R →+* T o} (hf : jointly_injective_family f) :
    ∃ o : {r : R // r ≠ 0} → Ω, jointly_injective_family fun r => f (o r) := by
  have hex : ∀ r : {r : R // r ≠ 0}, ∃ o, f o r.1 ≠ 0 := fun r =>
    not_forall.1 fun hr => r.2 (hf _ hr)
  choose o ho using hex
  refine ⟨o, fun r hr => ?_⟩
  by_contra h0
  exact ho ⟨r, h0⟩ (hr ⟨r, h0⟩)

theorem validity_conditions_ring_homomorphism_compatibility.t_condition_local_global {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : jointly_injective_family f) (h : ∀ o, (b.pair_data_map (f o)).validity_conditions_ring_homomorphism_compatibility) : b.validity_conditions_ring_homomorphism_compatibility := by
  obtain ⟨o, ho⟩ := injective_family_exists hf
  refine ⟨?_, ?_, fun k => ?_, ?_, ?_, fun η => ?_, fun η => ?_⟩
  · exact (hyperbolic_graph_data.core_is_poly_family (ι := s.σ.constraint_type_map_ring_hom_group) id).t_condition_local_global _ ho (x := b.core) fun r => (h (o r)).core
  · exact (tower_data_linear_recurrence_and_polynomial_bounds.compose_tree_polynomial_construction (ι := s.σ.constraint_type_map_ring_hom_group ⊕ s.β.tower_index) Sum.inl Sum.inr).t_condition_local_global _ ho
      (x := Sum.elim b.core b.branch) fun r => (h (o r)).branch
  · exact (hyperbolic_graph_data.is_poly_family (ι := s.σ.constraint_type_map_ring_hom_group ⊕ Fin (fiber_dim_formula s.σ.g k.1) × bounded_degree_index (k.1 * s.σ.degree_param_map_ring_hom_group ^ 2))
      (fun a => s.basis ⟨k, a⟩) Sum.inl fun a q => Sum.inr (a, q)).t_condition_local_global _ ho
      (x := Sum.elim b.core fun p => b.left k p.1 p.2) fun r => (h (o r)).independent k
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).h_inv_2
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).q_mul_inv_eq_one
  · exact hf.divisibility_by_family fun o => (h o).nonzero η
  · refine hf.polynomial.int_div_coe_div (hyperbolic_graph_data.poly_c_is_monic _ _) fun o => ?_
    rw [map_wiedemann_expression, ← map_compatible_with_ring_homomorphism_compatibility_2]
    exact (h o).product_except_index η

end coefficient_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
