module
public import Proofs.polynomial_divisibility_lift_2
public import Proofs.tree_poly_construction

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, transcendental_extension_class_valuation_derivation_degree (k o) (K o)] {σ : hyperbolic_graph_data}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.poly_degree_bound_structure → B[X][Y]}

namespace tower_data_linear_recurrence_and_polynomial_bounds

abbrev index_type_tree_polynomial_construction (β : tower_data_linear_recurrence_and_polynomial_bounds σ) : Type :=
  Fin 2 ⊕ Unit ⊕ Fin β.r ⊕ Fin 3 × Fin β.r × Fin (σ.degree_param_map_ring_hom_group * β.d)

def index_to_element_map (β : tower_data_linear_recurrence_and_polynomial_bounds σ) : β.index_type_tree_polynomial_construction → σ.poly_degree_bound_structure
  | .inl j => σ.inf j
  | .inr (.inl _) => β.eta
  | .inr (.inr (.inl i)) => β.poly_degree_bound_3 i
  | .inr (.inr (.inr (j, i, e))) => ![β.top i e, β.bot i e, β.poly_degree_bound_2 i e] j

structure injective_avoidance_condition (β : tower_data_linear_recurrence_and_polynomial_bounds σ) : Prop where
  injective : Function.Injective β.index_to_element_map
  ne : ∀ c j l, β.index_to_element_map l ≠ σ.s c j

theorem main_classification (β : tower_data_linear_recurrence_and_polynomial_bounds σ) (hβ : β.tree_data_validity) (approximation_bound : β.injective_avoidance_condition) (h : σ.cone_specialization_condition ev ξ υ G N)
    (hB : has_effective_solution_property ev) (hN : ∀ s, poly_degree_le (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2) (N s)) {π : B[X]} (hπ : π.coeff β.d = 1)
    (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : separated_polynomial_condition ev ξ π a) :
    ∃ (x : σ.constraint_type_map_ring_hom_group → B) (y : β.tower_index → B), hyperbolic_graph_data.Core x ∧ tower_solution y x ∧ hyperbolic_graph_data.eqn_poly x = G ∧
      (∀ s, s ∉ Set.range β.index_to_element_map → hyperbolic_graph_data.num_poly_base x s = N s) ∧ tower_polynomial_pi y = π ∧ tower_value_map y = a ∧
      σ.cone_specialization_condition ev ξ υ (hyperbolic_graph_data.eqn_poly x) (hyperbolic_graph_data.num_poly_base x) := by
  classical
  obtain ⟨u, hu, exists_upper_inf_2⟩ := h.exists_upper_inf hB
  obtain ⟨η, T, D, E, A, hη, hT, hD, hE, hA, inv_log_sq_bound, hfac, h_bezout⟩ := β.tree_construction_main hβ h hB hπ hd ha
  let val : β.index_type_tree_polynomial_construction → B[X][Y] := fun
    | .inl j => u j
    | .inr (.inl _) => η
    | .inr (.inr (.inl i)) => A i
    | .inr (.inr (.inr (j, i, e))) => ![T i e, D i e, E i e] j
  have complex_sign_to_zmod2 : ∀ l, σ.cone_weight_membership ev ξ υ G (σ.wt (β.index_to_element_map l)) (val l) := by
    rintro (j | _ | i | ⟨j, i, e⟩)
    · rw [index_to_element_map, σ.wt_inf_eq j]
      exact hu j
    · exact hη
    · exact hA i
    · fin_cases j
      exacts [hT i e, hD i e, hE i e]
  set N' := Function.extend β.index_to_element_map val N with hN'
  have n_prime_eq_val : ∀ l, N' (β.index_to_element_map l) = val l := fun l => approximation_bound.injective.extend_apply _ _ l
  have n_eq_outside_range : ∀ s, s ∉ Set.range β.index_to_element_map → N' s = N s := fun s hs => Function.extend_apply' _ _ _ hs
  have h_family_bound_2 : ∀ c j, N' (σ.s c j) = N (σ.s c j) := fun c j =>
    n_eq_outside_range _ fun ⟨l, hl⟩ => approximation_bound.ne c j l hl
  have witness_second_sep : σ.cone_specialization_condition ev ξ υ G N' := by
    intro o
    refine (h o).congr (fun c j => by rw [h_family_bound_2]) fun s => ?_
    by_cases hs : s ∈ Set.range β.index_to_element_map
    · obtain ⟨l, rfl⟩ := hs
      simp only [hyperbolic_graph_data.section_aeval_ratio, n_prime_eq_val]
      exact (complex_sign_to_zmod2 l).2 o
    · simp only [hyperbolic_graph_data.section_aeval_ratio, n_eq_outside_range s hs]
      exact (h o).mem s
  have total_coeff_degree : ∀ s, poly_degree_le (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2) (N' s) := by
    intro s
    by_cases hs : s ∈ Set.range β.index_to_element_map
    · obtain ⟨l, rfl⟩ := hs
      rw [n_prime_eq_val]
      exact (complex_sign_to_zmod2 l).1
    · rw [n_eq_outside_range s hs]
      exact hN s
  have h_n_sigma_eq_u : ∀ j, N' (σ.inf j) = u j := fun j => n_prime_eq_val (.inl j)
  have hinf : σ.inf_condition G N' := by
    simp only [hyperbolic_graph_data.inf_condition, h_family_bound_2, h_n_sigma_eq_u]
    exact exists_upper_inf_2
  obtain ⟨x, hx, h_g_def, h_alpha_coord_eq⟩ := witness_second_sep.existence_of_core_element hB total_coeff_degree hinf
  have hinv : ∀ i j, i ≠ j → ∃ b', (a i - a j) * b' = 1 := fun i j hij =>
    hB.nonzero_elem_is_unit fun o => by
      rw [map_sub]
      exact sub_ne_zero.2 fun e => hij ((ha o).1 e)
  choose! inv hinv using hinv
  let y : β.tower_index → B := fun
    | .coeff j => π.coeff j
    | .value i => a i
    | .inverse i j => inv i j
  have coefficients_realizable_as_mvpolynomials : tower_polynomial_pi y = π := by
    change X ^ β.d + ∑ j : Fin β.d, monomial j.val (π.coeff j) = π
    conv_rhs => rw [π.as_sum_range' (β.d + 1) (Nat.lt_succ_of_le hd)]
    rw [Finset.sum_range_succ, hπ, ← X_pow_eq_monomial, add_comm,
      Fin.sum_univ_eq_sum_range (fun j => monomial j (π.coeff j))]
  have forall_symmetric_matrix : tower_value_map y = a := rfl
  have h_eta_eq_2 : N' β.eta = η := n_prime_eq_val (.inr (.inl ()))
  have htop : ∀ i e, N' (β.top i e) = T i e := fun i e => n_prime_eq_val (.inr (.inr (.inr (0, i, e))))
  have hbot : ∀ i e, N' (β.bot i e) = D i e := fun i e => n_prime_eq_val (.inr (.inr (.inr (1, i, e))))
  have h_pres : ∀ i e, N' (β.poly_degree_bound_2 i e) = E i e := fun i e => n_prime_eq_val (.inr (.inr (.inr (2, i, e))))
  have h_nprime_eq_a : ∀ i, N' (β.poly_degree_bound_3 i) = A i := fun i => n_prime_eq_val (.inr (.inr (.inl i)))
  refine ⟨x, y, hx, ⟨?_, fun i j hij => hinv i j hij⟩, h_g_def, fun s hs => ?_, coefficients_realizable_as_mvpolynomials, forall_symmetric_matrix, ?_⟩
  · change β.tower_divisibility_conditions (hyperbolic_graph_data.eqn_poly x σ.base_point_of_sigma) (hyperbolic_graph_data.num_poly_base x) (tower_polynomial_pi y) (tower_value_map y)
    rw [h_g_def, h_alpha_coord_eq, coefficients_realizable_as_mvpolynomials, forall_symmetric_matrix]
    refine ⟨?_, fun i e => ?_, fun i => ?_⟩
    · rw [h_family_bound_2, h_eta_eq_2]
      exact inv_log_sq_bound
    · rw [htop, hbot, h_eta_eq_2]
      exact hfac i e
    · simp only [h_family_bound_2, h_nprime_eq_a, h_pres, htop, hbot]
      exact h_bezout i
  · rw [h_alpha_coord_eq]
    exact n_eq_outside_range s hs
  · rw [h_g_def, h_alpha_coord_eq]
    exact witness_second_sep

end tower_data_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
