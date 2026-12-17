import Proofs.bivariate_wronskian_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem derivative_coeff_root_height_bounds_3_2 (u : K[X][X]) (i : ℕ) : (formal_derivative_coeffwise u).coeff i = derivative (u.coeff i) := by
  unfold formal_derivative_coeffwise
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem formal_derivative_add_root_height_bounds_3 (u v : K[X][X]) : formal_derivative_coeffwise (u + v) = formal_derivative_coeffwise u + formal_derivative_coeffwise v := by
  ext1 i; simp only [derivative_coeff_root_height_bounds_3_2, coeff_add, derivative_add]

private theorem formal_derivative_mul (u v : K[X][X]) : formal_derivative_coeffwise (u * v) = formal_derivative_coeffwise u * v + u * formal_derivative_coeffwise v := by
  ext1 i
  simp only [derivative_coeff_root_height_bounds_3_2, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem resultant_const_is_zero (c : K) : formal_derivative_coeffwise (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [derivative_coeff_root_height_bounds_3_2, coeff_C, coeff_zero]; split_ifs <;> simp

theorem resultant_commutes_with_ring_hom_root_height_bounds_3 {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (formal_derivative_coeffwise u).map (mapRingHom f) = formal_derivative_coeffwise (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, derivative_coeff_root_height_bounds_3_2, coe_mapRingHom, derivative_map]

private theorem derivative_G_mul (G u v : K[X][X]) : wronskian_like_expression_root_height_bounds_3_2 G (u * v) = wronskian_like_expression_root_height_bounds_3_2 G u * v + u * wronskian_like_expression_root_height_bounds_3_2 G v := by
  simp only [wronskian_like_expression_root_height_bounds_3_2, formal_derivative_mul, derivative_mul]; ring

theorem differential_operator_constant_scalar (G u : K[X][X]) (c : K) : wronskian_like_expression_root_height_bounds_3_2 G (C (C c) * u) = C (C c) * wronskian_like_expression_root_height_bounds_3_2 G u := by
  rw [derivative_G_mul]; simp only [wronskian_like_expression_root_height_bounds_3_2, resultant_const_is_zero, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem differential_operator_commutes_with_ring_hom {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (wronskian_like_expression_root_height_bounds_3_2 G u).map (mapRingHom f) = wronskian_like_expression_root_height_bounds_3_2 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [wronskian_like_expression_root_height_bounds_3_2, Polynomial.map_sub, Polynomial.map_mul, resultant_commutes_with_ring_hom_root_height_bounds_3, derivative_map]

theorem relation_preserved_under_ring_hom_root_height_bounds_3 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : wronskian_equation G u w) :
    wronskian_equation (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold wronskian_equation at h ⊢
  rw [derivative_map, ← differential_operator_commutes_with_ring_hom, ← differential_operator_commutes_with_ring_hom, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem product_relation_formula (G₁ G₂ : K[X][X]) :
    wronskian_equation (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * formal_derivative_coeffwise G₁ - formal_derivative_coeffwise G₂ * derivative G₁))) +
        derivative G₂ * wronskian_like_expression_root_height_bounds_3_2 (G₁ * G₂) (derivative G₁) - derivative G₁ * wronskian_like_expression_root_height_bounds_3_2 (G₁ * G₂) (derivative G₂)) := by
  unfold wronskian_equation
  simp only [wronskian_like_expression_root_height_bounds_3_2, formal_derivative_mul, formal_derivative_add_root_height_bounds_3, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem degree_bound_root_height_bounds_3.mono {A A' T T' : ℕ} {u : K[X][X]} (h : degree_bound_root_height_bounds_3 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    degree_bound_root_height_bounds_3 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem degree_bound_root_height_bounds_3.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : degree_bound_root_height_bounds_3 A₁ T₁ u) (boolean_component_weight : degree_bound_root_height_bounds_3 A₂ T₂ v) :
    degree_bound_root_height_bounds_3 (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 boolean_component_weight.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (boolean_component_weight.2 _))⟩

private theorem degree_bound_root_height_bounds_3.add {A T : ℕ} {u v : K[X][X]} (hu : degree_bound_root_height_bounds_3 A T u) (boolean_component_weight : degree_bound_root_height_bounds_3 A T v) : degree_bound_root_height_bounds_3 A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 boolean_component_weight.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (boolean_component_weight.2 i))⟩

private theorem degree_bound_root_height_bounds_3.neg_2 {A T : ℕ} {u : K[X][X]} (hu : degree_bound_root_height_bounds_3 A T u) : degree_bound_root_height_bounds_3 A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem degree_bound_root_height_bounds_3.sub_2 {A T : ℕ} {u v : K[X][X]} (hu : degree_bound_root_height_bounds_3 A T u) (boolean_component_weight : degree_bound_root_height_bounds_3 A T v) : degree_bound_root_height_bounds_3 A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add boolean_component_weight.neg_2

theorem degree_bound_root_height_bounds_3.bounded_complexity_scalar_mul {A T : ℕ} {u : K[X][X]} (c : K) (hu : degree_bound_root_height_bounds_3 A T u) : degree_bound_root_height_bounds_3 A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem degree_bound_root_height_bounds_3.bounded_complexity_derivative {A T : ℕ} {u : K[X][X]} (hu : degree_bound_root_height_bounds_3 A T u) : degree_bound_root_height_bounds_3 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem degree_bound_root_height_bounds_3.formal_derivative_coeffwise {A T : ℕ} {u : K[X][X]} (hu : degree_bound_root_height_bounds_3 A T u) : degree_bound_root_height_bounds_3 A T (formal_derivative_coeffwise u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [derivative_coeff_root_height_bounds_3_2, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [derivative_coeff_root_height_bounds_3_2]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem degree_bound_implies_complexity_bound {a A n : ℕ} {u : K[X][X]} (hw : p_adic_condition a (n : ℕ) u) (hA : u.natDegree ≤ A) : degree_bound_root_height_bounds_3 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem monic_poly_derivative_nonzero_root_height_bounds_3 {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem factorization_derivative_nonvanishing : factorization_derivative_condition := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 from_membership transfer_prop_a hN h_intro_44 hwt
  have total_coeff_degree : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have bound_iterated : degree_bound_root_height_bounds_3 G₁.natDegree (a * G₁.natDegree) G₁ := degree_bound_implies_complexity_bound w_of_EE_identity le_rfl
  have k_leq_R_bound : degree_bound_root_height_bounds_3 G₂.natDegree (a * G₂.natDegree) G₂ := degree_bound_implies_complexity_bound w_of_WEx_identity le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, total_coeff_degree]
  have hg : derivative G ≠ 0 :=
    monic_poly_derivative_nonzero_root_height_bounds_3 (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) h_intro_44)
  refine ⟨hg, ?_⟩
  have modular_difference_expression_derivative : derivative G₂ ≠ 0 := monic_poly_derivative_nonzero_root_height_bounds_3 h2 transfer_prop_a (hcast _ transfer_prop_a (by omega))
  have bG : degree_bound_root_height_bounds_3 N (a * N) G := by rw [hG, ← total_coeff_degree, mul_add]; exact bound_iterated.mul k_leq_R_bound
  have f_preserves_bound := bG.bounded_complexity_derivative
  have h_formal_deriv_coeff := bG.formal_derivative_coeffwise
  have modular_product_norm_decay_bound := bound_iterated.bounded_complexity_derivative
  have extract_witness_from_exists_bounded_complexity_and_field_extension := k_leq_R_bound.bounded_complexity_derivative
  have bu : degree_bound_root_height_bounds_3 (N - 1) (a * N) (derivative G₁ * G₂) := (modular_product_norm_decay_bound.mul k_leq_R_bound).mono (by omega) (by omega)
  have modular_j_invariant_p_integrality_derivatives : degree_bound_root_height_bounds_3 N (a * N) (derivative G₂ * formal_derivative_coeffwise G₁ - formal_derivative_coeffwise G₂ * derivative G₁) :=
    ((extract_witness_from_exists_bounded_complexity_and_field_extension.mul bound_iterated.formal_derivative_coeffwise).mono (by omega) (by omega)).sub_2 ((k_leq_R_bound.formal_derivative_coeffwise.mul modular_product_norm_decay_bound).mono (by omega) (by omega))
  have h_degree_bound_49 : degree_bound_root_height_bounds_3 (N + G₁.natDegree) (a * N + a * G₁.natDegree) (wronskian_like_expression_root_height_bounds_3_2 G (derivative G₁)) :=
    ((f_preserves_bound.mul modular_product_norm_decay_bound.formal_derivative_coeffwise).mono (by omega) (by omega)).sub_2 ((h_formal_deriv_coeff.mul modular_product_norm_decay_bound.bounded_complexity_derivative).mono (by omega) (by omega))
  have h_degree_bound_42 : degree_bound_root_height_bounds_3 (N + G₂.natDegree) (a * N + a * G₂.natDegree) (wronskian_like_expression_root_height_bounds_3_2 G (derivative G₂)) :=
    ((f_preserves_bound.mul extract_witness_from_exists_bounded_complexity_and_field_extension.formal_derivative_coeffwise).mono (by omega) (by omega)).sub_2 ((h_formal_deriv_coeff.mul extract_witness_from_exists_bounded_complexity_and_field_extension.bounded_complexity_derivative).mono (by omega) (by omega))
  have double_add : 2 * a * N = a * N + a * N := by ring
  have t1 : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * formal_derivative_coeffwise G₁ - formal_derivative_coeffwise G₂ * derivative G₁)) := ((modular_product_norm_decay_bound.mul extract_witness_from_exists_bounded_complexity_and_field_extension).mul modular_j_invariant_p_integrality_derivatives).mono (by omega) (by omega)
  have t2 : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) (derivative G₂ * wronskian_like_expression_root_height_bounds_3_2 G (derivative G₁)) :=
    (extract_witness_from_exists_bounded_complexity_and_field_extension.mul h_degree_bound_49).mono (by omega) (by omega)
  have sum_bounded_by_next_growth : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) (derivative G₁ * wronskian_like_expression_root_height_bounds_3_2 G (derivative G₂)) :=
    (modular_product_norm_decay_bound.mul h_degree_bound_42).mono (by omega) (by omega)
  have place_log_bound : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * formal_derivative_coeffwise G₁ - formal_derivative_coeffwise G₂ * derivative G₁))) + derivative G₂ * wronskian_like_expression_root_height_bounds_3_2 G (derivative G₁) -
        derivative G₁ * wronskian_like_expression_root_height_bounds_3_2 G (derivative G₂)) := by
    have nz_witness := t1.add t1
    rw [← two_mul] at nz_witness
    exact (nz_witness.neg_2.add t2).sub_2 sum_bounded_by_next_growth
  have hR := product_relation_formula G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, extract_witness_from_exists_bounded_complexity_and_field_extension.neg_2.mono (by omega) (by omega),
      (k_leq_R_bound.bounded_complexity_scalar_mul _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr modular_difference_expression_derivative)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, place_log_bound, hR, Or.inr hex⟩

end CharP

section CharZero

theorem irreducible_wronskian_coprimality : irreducible_specialization := by
  intro hk L _ _ N G h_nat_degree_bound_3 hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_nat_degree_bound_3.map _
  have h_sc_reaches : (G.map (mapRingHom ι)).natDegree = N := by rw [h_nat_degree_bound_3.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    monic_poly_derivative_nonzero_root_height_bounds_3 hmb (by omega) (by rw [h_sc_reaches]; exact_mod_cast (by omega : N ≠ 0))
  have eigenvalue_equation_for_P_e : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_sc_reaches])
  constructor
  · intro u w hu hR
    have hRb := relation_preserved_under_ring_hom_root_height_bounds_3 ι hR
    obtain ⟨tuple_x, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have house_zero_eq_zero_house_function_and_theta_polynomials : u.map (mapRingHom ι) - C (C tuple_x) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [h_sc_reaches]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans eigenvalue_equation_for_P_e))) (by omega)
    have g_in_closure : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_nat_degree_bound_3.coeff_natDegree, one_mul]
    have co_intertwining := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, g_in_closure, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at co_intertwining
    have valuation_bound_submodule_2 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_coeff_bound_13 : tuple_x = ι c := by
      rw [map_div₀, co_intertwining, map_natCast]
      exact (mul_div_cancel_right₀ tuple_x (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← h_coeff_bound_13, ← derivative_map]
      exact sub_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials
    refine ⟨?_, c, hu'⟩
    unfold wronskian_equation at hR
    rw [hu', differential_operator_constant_scalar] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_nat_degree_bound_3.ne_zero
  · intro x y hy hxy
    have mapped_x_times_g : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination mapped_x_times_g⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [h_sc_reaches]; exact lt_of_le_of_lt natDegree_map_le hy)
      have h_valued_nonzero : y = 0 := hinj (by simpa using hy0)
      rw [h_valued_nonzero, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_nat_degree_bound_3.ne_zero, h_valued_nonzero⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end bounded_height_framework.D
