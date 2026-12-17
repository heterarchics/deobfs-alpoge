module
public import Proofs.reduction_submodule_setup
public import Proofs.galois_twist_invariance
public import Proofs.auxiliary_polynomial_cover
public import Proofs.bivariate_poly_reconstruction

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d : ℕ} (X : geometric_setup_linear_recurrence_and_polynomial_bounds g d) {c : ℕ}

abbrev scaled_generator_x : derivation_structure_standard_etale_charts X.convex_closure X.L := ((4 : ℕ) : ℤ) • finsupp_valuation X.convex_closure (algebraMap X.K X.L X.x)

def good_polynomial_condition_diophantine_approximation_bounds_5 {α : Type} [Fintype α] (e : α → X.K) (la : Fin 3 → α → Fin (c + 1)) (G : X.F[X][Y]) : Prop :=
  full_triple_polynomial_structure X.scaled_generator_x (fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i))
    (G.map (mapRingHom (algebraMap X.F X.convex_closure)))

def locally_factorable {α : Type} [Fintype α] (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) : Prop :=
  ∀ P : place_type_measure_minkowski_constructions X.convex_closure X.L,
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) (algebraMap X.K X.L (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)))
      (G.map (mapRingHom (algebraMap X.F X.convex_closure))) P ∨
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (algebraMap X.K X.L (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la'))) (algebraMap X.K X.L (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')))
      (G'.map (mapRingHom (algebraMap X.F X.convex_closure))) P

structure auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (u v : X.K) (G : X.F[X][Y]) (k : ℕ) (s : X.K) (N : X.F[X][Y]) : Prop where
  degree_lt : N.degree < (8 * g - 8 : ℕ)
  good_polynomial_divisibility : poly_degree_le (k * (8 * g - 8) ^ 2) N
  eq : aevalAeval u v N * dual_derivation X.F X.x u ^ k = s * aevalAeval u v (derivative G) ^ (k * (8 * g - 8))

variable {X} {α : Type} [Fintype α] {e : α → X.K} {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

private theorem map_polynomial_injective :
    Function.Injective fun G : X.F[X][Y] => G.map (mapRingHom (algebraMap X.F X.convex_closure)) :=
  map_injective _ (map_injective _ (algebraMap X.F X.convex_closure).injective)

private theorem aeval_aeval_map_ring_hom_compat (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.convex_closure))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n p =>
    simp [← C_mul_X_pow_eq_monomial, aeval_map_algebraMap, aeval_algebraMap_apply]

private theorem commutes_with_algebra_map_diophantine_approximation_bounds_5_2 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (ratio_first_second s) = ratio_first_second fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem commutes_with_algebra_map_diophantine_approximation_bounds_5_3 (s : Fin 3 → X.K) :
    algebraMap X.K X.L (ratio_first_third s) = ratio_first_third fun i => algebraMap X.K X.L (s i) :=
  map_div₀ _ _ _

private theorem x_maps_to_separable_element : dual_separation_condition X.convex_closure (algebraMap X.K X.L X.x) :=
  transcendental_implies_valuation_condition X.convex_closure X.L X.transcendental

theorem generator_degree_formula (hg : 2 ≤ g) : X.scaled_generator_x.degree = (8 * g - 8 : ℕ) := by
  have hd := (minimal_polynomial_degree_and_separability (x_maps_to_separable_element (X := X))).1
  rw [X.different_exponent_formula] at hd
  rw [scaled_generator_x, map_zsmul, hd, smul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem commutes_with_algebra_map_diophantine_approximation_bounds_5_4 (i : Fin 3) :
    algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i) = triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a)) la i := by
  simp [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds, map_sum]

theorem good_polynomial_lifting {G₁ : X.convex_closure[X][Y]}
    (h : full_triple_polynomial_structure X.scaled_generator_x (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a)) la) G₁) :
    ∃ G : X.F[X][Y], G.map (mapRingHom (algebraMap X.F X.convex_closure)) = G₁ ∧ X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G := by
  have hm : triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a)) la = fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i) :=
    funext fun i => (commutes_with_algebra_map_diophantine_approximation_bounds_5_4 i).symm
  rw [hm] at h
  have hp := h.half_module
  rw [← commutes_with_algebra_map_diophantine_approximation_bounds_5_2, ← commutes_with_algebra_map_diophantine_approximation_bounds_5_3] at hp
  obtain ⟨G₀, hG₀, -⟩ := hp.reduce_to_single_pivot (F := X.F)
  exact ⟨G₀, hG₀, by rw [good_polynomial_condition_diophantine_approximation_bounds_5, hG₀]; exact h⟩

theorem good_polynomial_condition_diophantine_approximation_bounds_5.poly_c_g_satisfies_condition (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) :
    transcendental_pair_structure (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G := by
  have hc : full_triple_polynomial_structure _ _ _ := h
  have hp := hc.half_module
  rw [← commutes_with_algebra_map_diophantine_approximation_bounds_5_2, ← commutes_with_algebra_map_diophantine_approximation_bounds_5_3] at hp
  obtain ⟨G₀, hG₀, h₀⟩ := hp.reduce_to_single_pivot (F := X.F)
  rwa [map_polynomial_injective hG₀] at h₀

theorem good_polynomial_condition_diophantine_approximation_bounds_5.nat_degree_equals_A_degree (hg : 2 ≤ g) (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) : G.natDegree = 8 * g - 8 := by
  have hc : full_triple_polynomial_structure _ _ _ := h
  have := hc.nat_degree_equals_A_degree
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_closure).injective),
    generator_degree_formula hg] at this
  exact_mod_cast this

theorem good_polynomial_condition_diophantine_approximation_bounds_5.good_polynomial_divisibility (hg : 2 ≤ g) (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) : poly_degree_le (8 * g - 8) G := by
  have hc : full_triple_polynomial_structure _ _ _ := h
  have ht := hc.poly_degree_le_2
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_closure).injective),
    h.nat_degree_equals_A_degree hg] at ht
  exact ht.map_of_injective_2 (algebraMap X.F X.convex_closure).injective

theorem good_polynomial_condition_diophantine_approximation_bounds_5.ne_zero_of_equiv (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) : triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ≠ 0 ∧
    aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (derivative G) ≠ 0 ∧
    dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ≠ 0 := by
  have hc : full_triple_polynomial_structure _ _ _ := h
  have hy := hc.half_module.minimal_poly_derivative_nonzero_iff.2 hc.coordinate_field_transcendental_separable
  rw [← commutes_with_algebra_map_diophantine_approximation_bounds_5_2, ← commutes_with_algebra_map_diophantine_approximation_bounds_5_3, derivative_map, aeval_aeval_map_ring_hom_compat] at hy
  have hx := (tangent_vector_iff_differential_nonzero x_maps_to_separable_element).1 hc.coordinate_field_transcendental_separable
  rw [← commutes_with_algebra_map_diophantine_approximation_bounds_5_2, ← commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds X.convex_closure X.L X.transcendental] at hx
  refine ⟨fun h0 => hc.ne_zero_of_equiv.1 (by rw [h0, map_zero]), fun h0 => hy (by rw [h0, map_zero]),
    fun h0 => hx (by rw [h0, map_zero])⟩

theorem existence_of_two_polynomials_with_bounded_height (hg : 2 ≤ g) (hc : 8 * (8 * g - 8) ^ 4 ≤ c)
    (he : Submodule.span X.F (Set.range e) = X.core_K_indexed 4) :
    ∃ (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]), X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G ∧ X.good_polynomial_condition_diophantine_approximation_bounds_5 e la' G' ∧
      X.locally_factorable e la la' G G' ∧
      ∀ P : place_type_measure_minkowski_constructions X.convex_closure X.L, P.valuation_log_val (algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0)) + X.scaled_generator_x P ≤ 1 := by
  have hm (la : Fin 3 → α → Fin (c + 1)) : triple_weighted_sum_linear_recurrence_and_polynomial_bounds (fun a => algebraMap X.K X.L (e a)) la =
      fun i => algebraMap X.K X.L (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la i) := funext fun i => (commutes_with_algebra_map_diophantine_approximation_bounds_5_4 i).symm
  have coroot_commutes_with_other_e : Submodule.span X.convex_closure (Set.range fun a => algebraMap X.K X.L (e a)) = bounded_element_submodule X.scaled_generator_x :=
    span_transfer_over_algebra_map X.transcendental he
  have hg' : 2 * genus_2 X.convex_closure X.L + 1 ≤ 8 * g - 8 := by rw [X.different_exponent_formula]; omega
  obtain ⟨la, la', G₁, galois_group_eq, h₁, h₁', degree_bound_eq_2, -, hcov⟩ :=
    two_auxiliary_polynomials_cover_all (generator_degree_formula hg) hg' (char_zero_implies_all_bounds _ c) hc coroot_commutes_with_other_e
  obtain ⟨G, hG, h_continuous_on_2⟩ := good_polynomial_lifting h₁
  obtain ⟨G', hG', h_approx_comap⟩ := good_polynomial_lifting h₁'
  refine ⟨la, la', G, G', h_continuous_on_2, h_approx_comap, fun P => ?_, fun P => ?_⟩
  · simpa only [hG, hG', hm, commutes_with_algebra_map_diophantine_approximation_bounds_5_2, commutes_with_algebra_map_diophantine_approximation_bounds_5_3] using hcov P
  · rw [commutes_with_algebra_map_diophantine_approximation_bounds_5_4]
    exact degree_bound_eq_2 P

theorem good_polynomial_condition_diophantine_approximation_bounds_5.exists_r_mu_bound (hg : 2 ≤ g) (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) {s : X.K} (hs : s ∈ X.core_K_indexed 4) :
    ∃ A : X.F[X][Y], A.degree < (8 * g - 8 : ℕ) ∧ poly_degree_le (8 * g - 8) A ∧
      s / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 * aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (derivative G) =
        aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) A := by
  have hc : full_triple_polynomial_structure _ _ _ := h
  have hinj := map_injective _ (algebraMap X.F X.convex_closure).injective
  have hs' : algebraMap X.K X.L s ∈ bounded_element_submodule (((1 : ℕ) : ℤ) • X.scaled_generator_x) := by
    rw [Nat.cast_one, one_smul]
    exact hs
  obtain ⟨q, h_fourth_component_3, hqt, hq⟩ :=
    hc.half_module.frame_derivative_decomposition hc.poly_degree_le_2 hc.coordinate_field_transcendental_separable ((hc.membership_scaled_division 1 _).1 hs')
  have hp := hc.half_module
  rw [natDegree_map_eq_of_injective hinj, h.nat_degree_equals_A_degree hg, Nat.add_sub_cancel_left] at hqt
  rw [← commutes_with_algebra_map_diophantine_approximation_bounds_5_2, ← commutes_with_algebra_map_diophantine_approximation_bounds_5_3] at hp hq
  rw [derivative_map, aeval_aeval_map_ring_hom_compat, pow_one, ← map_div₀, ← map_mul] at hq
  obtain ⟨A, hA, h_submodule_le⟩ := hp.coeffs_in_range_implies_lift (F := X.F) h_fourth_component_3 hq.symm
  subst hA
  refine ⟨A, ?_, hqt.map_of_injective_2 (algebraMap X.F X.convex_closure).injective, h_submodule_le.symm⟩
  rw [degree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, h.nat_degree_equals_A_degree hg] at h_fourth_component_3
  exact h_fourth_component_3

end geometric_setup_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
