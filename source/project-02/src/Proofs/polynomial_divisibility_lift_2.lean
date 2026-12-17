module
public import Proofs.cone_polynomial_divisibility
public import Proofs.coeff_divisibility_unique

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, transcendence_cone_data (k o) (K o)] {σ : hyperbolic_graph_data}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.poly_degree_bound_structure → B[X][Y]}

namespace hyperbolic_graph_data

omit [∀ o, CharZero (k o)] in
private theorem double_sum_reindex_map_ring_hom_group {R : Type} [CommRing R] (N' : σ.poly_degree_bound_structure → R[X][Y]) (M : Fin 2 → R[X][Y]) {d : ℕ}
    (T : Fin 2 × bounded_degree_index d → R) :
    ∑ l : Fin 2 × bounded_degree_index d, T l • (σ.transition_poly N' (σ.base l.1) d
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) * M l.1) =
      ∑ b, σ.transition_poly N' (σ.base b) d (sum_monomial_from_coefficients fun q => T (b, q)) * M b := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [polynomial_as_linear_combination, transition_poly, aeval_triple_linear, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc]
  rfl

omit [∀ o, CharZero (k o)] in
private theorem ratio_equality {F L : Type} [Field F] [Field L] [Algebra F L] {x y : L}
    {G' : σ.Γ → F[X][Y]} {N' : σ.poly_degree_bound_structure → F[X][Y]} (h : σ.good_polynomial_conditions_map_ring_hom_group x y G' N') (c : σ.Γ) (j : Fin 3) :
    σ.triple_section_aeval_ratio x y G' N' c j / σ.triple_section_aeval_ratio x y G' N' c 0 * aevalAeval x y (N' (σ.s c 0)) =
      aevalAeval x y (N' (σ.s c j)) := by
  have h1 := h.consequences_map_ring_hom_group.2.2
  have h2 : aevalAeval x y (N' (σ.s c 0)) ≠ 0 := by
    intro e
    apply h.ne_zero c
    simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power, e, zero_div]
  simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power]
  field_simp

omit [∀ o, CharZero (k o)] in
private theorem ring_hom_map_preserves_relation {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G' : σ.Γ → R[X][Y]}
    {N' : σ.poly_degree_bound_structure → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.auxiliary_structure_neighborhood_homogeneous_units G' N' c w u u') :
    σ.auxiliary_structure_neighborhood_homogeneous_units (fun c => (G' c).map (mapRingHom f)) (fun s => (N' s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  have := Polynomial.map_dvd (mapRingHom f) hT
  simpa only [auxiliary_structure_neighborhood_homogeneous_units, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    map_ring_hom_map_ring_hom_group_2, map_ring_hom_map_ring_hom_group_3, map_ring_hom_map_ring_hom_group_4] using this

omit [∀ o, CharZero (k o)] [∀ o, IsAlgClosed (k o)] in
private theorem evaluation_lift (hB : has_effective_solution_property ev) {G' : σ.Γ → B[X][Y]} {N' : σ.poly_degree_bound_structure → B[X][Y]} {c : σ.Γ}
    {w : ℕ} {u u' : B[X][Y]} (hG : (G' σ.base_point_of_sigma).Monic)
    (h : ∀ o, σ.auxiliary_structure_neighborhood_homogeneous_units (fun c => (G' c).map (mapRingHom (ev o))) (fun s => (N' s).map (mapRingHom (ev o))) c
      w (u.map (mapRingHom (ev o))) (u'.map (mapRingHom (ev o)))) :
    σ.auxiliary_structure_neighborhood_homogeneous_units G' N' c w u u' := by
  refine hB.int_div_coe_div hG fun o => ?_
  have := h o
  simpa only [auxiliary_structure_neighborhood_homogeneous_units, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, derivative_map,
    map_ring_hom_map_ring_hom_group_2, map_ring_hom_map_ring_hom_group_3, map_ring_hom_map_ring_hom_group_4] using this

omit [∀ o, CharZero (k o)] in
private theorem map_commutes_with_construction_map_ring_hom_group {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : Fin (n + 1) × Fin (n - 1)) : (specific_monomial_is_polynomial R n a).map (mapRingHom f) = specific_monomial_is_polynomial S n a := by
  simp [specific_monomial_is_polynomial]

theorem cone_specialization_condition.exists_upper_inf (h : σ.cone_specialization_condition ev ξ υ G N) (hB : has_effective_solution_property ev) :
    ∃ u : Fin 2 → B[X][Y], (∀ j, σ.cone_weight_membership ev ξ υ G 40 (u j)) ∧
      G σ.base_point_of_sigma ∣ N (σ.s (σ.base 1) 0) ^ 19 - (u 0 * N (σ.s σ.base_point_of_sigma 0) ^ 9 +
        u 1 * (N (σ.s σ.base_point_of_sigma 0) ^ 8 * derivative (G σ.base_point_of_sigma) ^ (4 * σ.degree_param_map_ring_hom_group))) := by
  obtain ⟨u, hu, hdvd⟩ := h.divided_power_module_end_realization hB (J := Fin 2) (w := fun _ => 40) (fun _ => by norm_num)
    (N (σ.s (σ.base 1) 0) ^ 19)
    ![N (σ.s σ.base_point_of_sigma 0) ^ 9, N (σ.s σ.base_point_of_sigma 0) ^ 8 * derivative (G σ.base_point_of_sigma) ^ (4 * σ.degree_param_map_ring_hom_group)]
    fun o => by
      obtain ⟨α, hα, γ, hγ, e⟩ := (h o).exists_upper_inf
      refine ⟨![α, γ], fun j => by fin_cases j <;> assumption, ?_⟩
      have hy := (h o).core_evaluation_step.consequences_map_ring_hom_group.2.2
      simp only [triple_section_aeval_ratio, specialized_aeval_ratio, aeval_ratio_derivative_power] at e hy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Polynomial.map_pow, Polynomial.map_mul, map_pow, map_mul, derivative_map] at e hy ⊢
      set y := aevalAeval (ξ o) (υ o) ((derivative (G σ.base_point_of_sigma)).map (mapRingHom (ev o)))
      have e2 : aevalAeval (ξ o) (υ o) ((N (σ.s (σ.base 1) 0)).map (mapRingHom (ev o))) ^ 19 =
          (y ^ (4 * σ.degree_param_map_ring_hom_group)) ^ 19 * (α * (aevalAeval (ξ o) (υ o) ((N (σ.s σ.base_point_of_sigma 0)).map
            (mapRingHom (ev o))) / y ^ (4 * σ.degree_param_map_ring_hom_group)) ^ 9 + γ * (aevalAeval (ξ o) (υ o)
            ((N (σ.s σ.base_point_of_sigma 0)).map (mapRingHom (ev o))) / y ^ (4 * σ.degree_param_map_ring_hom_group)) ^ 8) := by
        rw [← e, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hy))]
      rw [e2]
      field_simp
      ring
  refine ⟨u, hu, ?_⟩
  convert hdvd using 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem cone_specialization_condition.existence_of_core_element (h : σ.cone_specialization_condition ev ξ υ G N) (hB : has_effective_solution_property ev)
    (hN : ∀ s, poly_degree_le (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2) (N s)) (hinf : σ.inf_condition G N) :
    ∃ x : σ.constraint_type_map_ring_hom_group → B, Core x ∧ eqn_poly x = G ∧ num_poly_base x = N := by
  classical
  have h_nat_degree_bound_3 := fun c => h.pad_with_N hB c
  have hreg : ∀ s, σ.cone_weight_membership ev ξ υ G (σ.wt s) (N s) := fun s => ⟨hN s, fun o => (h o).mem s⟩
  choose h_jacobian_witness h_jacobian_choice using fun c s => h.chart_transition_jacobian_nonempty hB c (σ.weight_function_positive_frame_weight_bounds_and_trilinear_estimates s) (hreg s)
  let discriminant_like_polynomial_taylor_shift_ideal_variety : ∀ c s, bounded_degree_index (σ.wt s * σ.degree_param_map_ring_hom_group ^ 2) → B := fun c s =>
    if c = σ.base_point_of_sigma then coefficient_extraction_linear_recurrence_and_polynomial_bounds _ (N s) else h_jacobian_witness c s
  have h_monomial_sum : ∀ s, sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety σ.base_point_of_sigma s) = N s := fun s => by
    simp only [discriminant_like_polynomial_taylor_shift_ideal_variety, ↓reduceIte]
    exact polynomial_of_coeff_roundtrip (hN s)
  have hT : ∀ c s, σ.auxiliary_structure_neighborhood_homogeneous_units G N c (σ.wt s) (N s) (sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety c s)) := by
    intro c s
    by_cases hc : c = σ.base_point_of_sigma
    · rw [hc, h_monomial_sum]
      exact evaluation_lift hB (h_nat_degree_bound_3 _).1 fun o => ((h o).core_evaluation_step.evaluation_equivalence σ.base_point_of_sigma _
        ((hN s).map _)).2 ((h o).core_evaluation_step.base_evaluation_equality _ _).symm
    · simp only [discriminant_like_polynomial_taylor_shift_ideal_variety, hc, ↓reduceIte]
      exact h_jacobian_choice c s
  have complex_sign_to_zmod2 : ∀ o c s, σ.specialized_aeval_ratio (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (σ.wt s)
      ((N s).map (mapRingHom (ev o))) = σ.evaluate_polynomial_at_point (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
        (fun s => (N s).map (mapRingHom (ev o))) c (σ.wt s) ((sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety c s)).map (mapRingHom (ev o))) :=
    fun o c s => ((h o).core_evaluation_step.evaluation_equivalence c _ ((has_property_linear_recurrence_and_polynomial_bounds_2 _).map _)).1 (ring_hom_map_preserves_relation _ (hT c s))
  have hunit : ∀ c, ∃ A : bounded_degree_index (σ.degree_param_map_ring_hom_group + 8) → B, G c ∣ derivative (G c) ^ (4 * σ.degree_param_map_ring_hom_group + 1) -
      sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety c (σ.s c 0)) * sum_monomial_from_coefficients A := by
    intro c
    refine hB.linear_map_divisibility_lift (h_nat_degree_bound_3 c).1 (LinearMap.mulLeft B (sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety c (σ.s c 0))))
      (fun o => LinearMap.mulLeft (k o) ((sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety c (σ.s c 0))).map (mapRingHom (ev o))))
      (fun o q => by simp [Polynomial.map_mul]) fun o => ?_
    have e1 := complex_sign_to_zmod2 o c (σ.s c 0)
    have e2 := congrArg (fun w => σ.evaluate_polynomial_at_point (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) c w ((sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety c (σ.s c 0))).map (mapRingHom (ev o))))
      (σ.weight_eq_four c 0)
    have eval_one_neg_three_sum_twelve := congrArg (fun w => σ.specialized_aeval_ratio (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w
      ((N (σ.s c 0)).map (mapRingHom (ev o)))) (σ.weight_eq_four c 0)
    obtain ⟨V, hV, h_forall_k_j⟩ := (h o).divisibility_derivative_remainder c
      (u := (sum_monomial_from_coefficients (discriminant_like_polynomial_taylor_shift_ideal_variety c (σ.s c 0))).map (mapRingHom (ev o))) (by
        simp only [triple_section_aeval_ratio]
        rw [← eval_one_neg_three_sum_twelve, e1, e2])
    refine ⟨V, hV, ?_⟩
    simpa [Polynomial.map_pow, derivative_map] using h_forall_k_j
  have hirr : ∀ c, ∃ L : Fin (σ.degree_param_map_ring_hom_group + 1) × Fin (σ.degree_param_map_ring_hom_group - 1) → bounded_degree_index (4 * σ.degree_param_map_ring_hom_group) → B,
      dual_basis_condition_linear_recurrence_and_polynomial_bounds L fun a => ternary_op (G c) (derivative (G c)) (specific_monomial_is_polynomial B σ.degree_param_map_ring_hom_group a) %ₘ G c := by
    intro c
    obtain ⟨hm, -, hG, hG'⟩ := h_nat_degree_bound_3 c
    refine hB.remainder_system_existence hm hG'
      (fun a => (hG.ternary_op hG.bounded_complexity_derivative (has_property_linear_recurrence_and_polynomial_bounds_4 a)).mono ?_) fun o t ht => ?_
    · have := σ.sigma_field_degree_at_least_eight
      omega
    · simp only [← map_commute_linear_recurrence_and_polynomial_bounds_3, map_commutes_with_construction_map_ring_hom_group, ← derivative_map] at ht
      exact ((h o).local_deriv_bound c).half_module.coefficients_unique_from_divisibility ((h o).natDegree_eq c) t ht
  have hnz : ∀ c, ∃ L : Unit → bounded_degree_index (4 * σ.degree_param_map_ring_hom_group ^ 3) → B,
      dual_basis_condition_linear_recurrence_and_polynomial_bounds L fun _ => (N (σ.s c 0) * σ.aux_poly G N c) %ₘ G σ.base_point_of_sigma := by
    intro c
    obtain ⟨hm, -, -, hG'⟩ := h_nat_degree_bound_3 σ.base_point_of_sigma
    have h4 : ∀ j, poly_degree_le (4 * σ.degree_param_map_ring_hom_group ^ 2) (N (σ.s c j)) := fun j => by
      have := hN (σ.s c j)
      rwa [σ.weight_eq_four] at this
    refine hB.remainder_system_existence hm hG'
      (fun _ => ((h4 0).mul (poly_degree_le.poly_homogeneous_eval (h4 0) (h4 1) (h4 2) (σ.degree_param_map_ring_hom_group - 1)
        (derivative (G c)))).mono ?_) fun o t ht => ?_
    · obtain ⟨m, hm'⟩ : ∃ m, σ.degree_param_map_ring_hom_group = m + 1 := ⟨σ.degree_param_map_ring_hom_group - 1, by have := σ.sigma_field_degree_at_least_eight; omega⟩
      rw [hm', Nat.add_sub_cancel]
      exact le_of_eq (by ring)
    · have hp := (h o).core_evaluation_step
      have h0 := hp.consequences_map_ring_hom_group.1.aeval_eq_zero_iff_fixed_point.2 ht
      simp only [Finset.univ_unique, Finset.sum_singleton, map_smul] at h0
      funext a
      rcases smul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exfalso
        apply ((h o).local_deriv_bound c).resultant_nonzero_linear_recurrence_and_polynomial_bounds
        rw [← hp.eval_degree_four_identity c]
        simp only [specialized_aeval_ratio, aeval_ratio_derivative_power, map_ring_hom_map_ring_hom_group_3, ← Polynomial.map_mul, h1, zero_div]
  have hcov : ∀ b j, ∃ T : Fin 2 × bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1) → B,
      G σ.base_point_of_sigma ∣ N (σ.s (σ.base b) j) ^ (4 * σ.degree_param_map_ring_hom_group + 1) - ∑ b', σ.transition_poly N (σ.base b')
        (3 * σ.degree_param_map_ring_hom_group + 1) (sum_monomial_from_coefficients fun q => T (b', q)) *
          (N (σ.s (σ.base b') 0) * σ.aux_poly G N (σ.base b')) := by
    intro b j
    refine (hB.pointwise_divisibility_lift (κ := Unit) (fun _ => (h_nat_degree_bound_3 σ.base_point_of_sigma).1)
      (c := fun _ => N (σ.s (σ.base b) j) ^ (4 * σ.degree_param_map_ring_hom_group + 1))
      (fun _ (l : Fin 2 × bounded_degree_index (3 * σ.degree_param_map_ring_hom_group + 1)) => σ.transition_poly N (σ.base l.1) (3 * σ.degree_param_map_ring_hom_group + 1)
        (monomial l.2.1.2.val (monomial l.2.1.1.val 1)) *
        (N (σ.s (σ.base l.1) 0) * σ.aux_poly G N (σ.base l.1))) fun o => ?_).imp fun T hT' => ?_
    · obtain ⟨A, hA, h_forall_k_j⟩ := (h o).finite_sum_divisibility (σ.base b) j
      refine ⟨fun l => coefficient_extraction_linear_recurrence_and_polynomial_bounds _ (A l.1) l.2, fun _ => ?_⟩
      have e := double_sum_reindex_map_ring_hom_group (d := 3 * σ.degree_param_map_ring_hom_group + 1) (fun s => (N s).map (mapRingHom (ev o)))
        (fun b' => (N (σ.s (σ.base b') 0)).map (mapRingHom (ev o)) *
          σ.aux_poly (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) (σ.base b'))
        fun l => coefficient_extraction_linear_recurrence_and_polynomial_bounds _ (A l.1) l.2
      simp only [polynomial_of_coeff_roundtrip (hA _)] at e
      simp only [Polynomial.map_mul, Polynomial.map_pow, ← map_ring_hom_map_ring_hom_group_2, ← map_ring_hom_map_ring_hom_group_3, Polynomial.map_monomial,
        coe_mapRingHom, map_one]
      rw [e]
      exact h_forall_k_j
    · have := hT' ()
      rwa [double_sum_reindex_map_ring_hom_group N (fun b' => N (σ.s (σ.base b') 0) * σ.aux_poly G N (σ.base b'))] at this
  have hbase : ∀ o, σ.good_polynomial_conditions_map_ring_hom_group (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) := fun o => (h o).core_evaluation_step
  have b_bound : G σ.base_point_of_sigma ∣ N (σ.s σ.base_point_of_sigma 1) - C X * N (σ.s σ.base_point_of_sigma 0) := by
    refine hB.int_div_coe_div (h_nat_degree_bound_3 _).1 fun o => ?_
    apply (hbase o).consequences_map_ring_hom_group.1.aeval_eq_zero_iff_fixed_point.1
    have e := ratio_equality (hbase o) σ.base_point_of_sigma 1
    have hx := (hbase o).eval_at_gamma_eq
    simp only [eval_at_gamma, ratio_first_second] at hx
    rw [hx] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_X, aevalAeval_X]
    rw [← e, sub_self]
  have h_abs_le : G σ.base_point_of_sigma ∣ N (σ.s σ.base_point_of_sigma 2) - Y * N (σ.s σ.base_point_of_sigma 0) := by
    refine hB.int_div_coe_div (h_nat_degree_bound_3 _).1 fun o => ?_
    apply (hbase o).consequences_map_ring_hom_group.1.aeval_eq_zero_iff_fixed_point.1
    have e := ratio_equality (hbase o) σ.base_point_of_sigma 2
    have hy := (hbase o).eval2_at_gamma_eq
    simp only [eval2_at_gamma, ratio_first_third] at hy
    rw [hy] at e
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, Polynomial.map_X, aevalAeval_Y]
    rw [← e, sub_self]
  have h_separation_5 : ∀ c, G σ.base_point_of_sigma ∣ σ.transition_poly N c σ.degree_param_map_ring_hom_group (G c) := by
    intro c
    refine hB.int_div_coe_div (h_nat_degree_bound_3 _).1 fun o => ?_
    apply (hbase o).consequences_map_ring_hom_group.1.aeval_eq_zero_iff_fixed_point.1
    rw [← map_ring_hom_map_ring_hom_group_2, eval_sigma_transform (ratio_equality (hbase o) c 1) (ratio_equality (hbase o) c 2)
      ((h_nat_degree_bound_3 c).2.2.1.map _)]
    have := ((h o).local_deriv_bound c).half_module.aeval_eq_zero
    simp only [ratio_first_second, ratio_first_third] at this
    rw [this, mul_zero]
  choose U hU using hunit
  choose substitution_bezout_degree h_one_le_pow_8 using hirr
  choose index_pair_type_circuit_complexity_encoding struct_factor_bound_def using hnz
  choose theta_shifted_by_characteristic h_continuous_4 using hcov
  let x : σ.constraint_type_map_ring_hom_group → B := fun v => match v with
    | .eqn c q => coefficient_extraction_linear_recurrence_and_polynomial_bounds σ.degree_param_map_ring_hom_group (G c) q
    | .num c s q => discriminant_like_polynomial_taylor_shift_ideal_variety c s q
    | .unit c q => U c q
    | .cover b j b' q => theta_shifted_by_characteristic b j (b', q)
    | .irred c a q => substitution_bezout_degree c a q
    | .nonzero c q => index_pair_type_circuit_complexity_encoding c () q
  have hE : eqn_poly x = G :=
    funext fun c => monic_of_coeff_roundtrip (h_nat_degree_bound_3 c).2.1 (h_nat_degree_bound_3 c).2.2.1
  have h_sc_reaches : num_poly_base x = N := funext h_monomial_sum
  have h_sum_elim_comp : eqn_poly_base x = G σ.base_point_of_sigma := congrFun hE _
  refine ⟨x, ⟨fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, fun c => ?_, fun c s => ?_, fun b j => ?_, ?_⟩,
    hE, h_sc_reaches⟩
  · rw [hE]
    exact h_one_le_pow_8 c
  · rw [hE]
    exact dvd_sub_comm.1 (hU c)
  · rw [hE, h_sc_reaches, h_sum_elim_comp]
    exact struct_factor_bound_def c
  · rw [h_sc_reaches, h_sum_elim_comp]
    exact b_bound
  · rw [h_sc_reaches, h_sum_elim_comp]
    exact h_abs_le
  · rw [hE, h_sc_reaches, h_sum_elim_comp]
    exact h_separation_5 c
  · rw [hE, h_sc_reaches]
    exact hT c s
  · rw [hE, h_sc_reaches, h_sum_elim_comp]
    exact h_continuous_4 b j
  · rw [hE, h_sc_reaches]
    exact hinf

omit [∀ o, IsAlgClosed (k o)] [∀ o, transcendence_cone_data (k o) (K o)] [∀ o, CharZero (k o)] in
theorem cone_specialization_condition.existence_of_linear_independent_family {x : σ.constraint_type_map_ring_hom_group → B} (h : σ.cone_specialization_condition ev ξ υ (eqn_poly x) (num_poly_base x))
    (hB : has_effective_solution_property ev) {α : Type} [Fintype α] [DecidableEq α] {w d : ℕ} {f : α → σ.poly_degree_bound_structure} (hf : ∀ a, σ.wt (f a) = w)
    (hd : w * σ.degree_param_map_ring_hom_group ^ 2 ≤ d)
    (hind : ∀ o, LinearIndependent (k o) fun a => σ.cone_evaluation_at_point ev ξ υ (eqn_poly x) o w (num_poly_base x (f a))) :
    ∃ L : α → bounded_degree_index d → B, modular_pairing_condition x f L := by
  obtain ⟨hm, -, -, hd'⟩ := h.pad_with_N hB σ.base_point_of_sigma
  refine hB.remainder_system_existence hm hd' (fun a => (poly_cs_degree_le x _ _).mono (by rw [hf a]; exact hd))
    fun o t ht => ?_
  have hp := (h o).core_evaluation_step.consequences_map_ring_hom_group
  have key := (hp.1.eval_eq_iff_divisibility hp.2.1 σ.degree_param_map_ring_hom_group w
    (∑ a, t a • (num_poly_base x (f a)).map (mapRingHom (ev o))) 0).2 (by simpa using ht)
  rw [eval_linear_combination_linear_recurrence_and_polynomial_bounds] at key
  funext a
  refine Fintype.linearIndependent_iff.1 (hind o) t ?_ a
  simpa [cone_evaluation_at_point, specialized_aeval_ratio, aeval_ratio_derivative_power] using key

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
