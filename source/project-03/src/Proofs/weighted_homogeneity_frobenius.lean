module
public import Proofs.frobenius_weighted_homogeneity
public import Auxiliary.mv_poly_weight_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial valuation_weight_filtration.weighted_grading_homomorphism

private theorem weight_of_wt_finsupp (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) u = u 0 * a + u 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]

private theorem weighted_homogeneous_factor {σ K : Type*} [Field K] {w : σ → ℕ}
    {P Q : MvPolynomial σ K} {n : ℕ} (h : (P * Q).IsWeightedHomogeneous w n) (h0 : P * Q ≠ 0) :
    ∃ k, P.IsWeightedHomogeneous w k := by
  classical
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have element_in_b : weighted_total_degree_alg_hom w P ≠ 0 := fun e => hP (weighted_total_degree_alg_hom_injective e)
  have h_eventually_eq_2 : weighted_total_degree_alg_hom w Q ≠ 0 := fun e => hQ (weighted_total_degree_alg_hom_injective e)
  have h_nat_degree_bound_3 : weighted_total_degree_alg_hom w P * weighted_total_degree_alg_hom w Q = Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    refine Polynomial.ext fun j => ?_
    rw [weighted_total_degree_alg_hom_coeff, Polynomial.coeff_monomial]
    split_ifs with hj
    · subst hj
      exact h.weightedHomogeneousComponent_same
    · exact h.weightedHomogeneousComponent_ne j (fun e => hj e.symm)
  have total_coeff_degree : (weighted_total_degree_alg_hom w P).natDegree + (weighted_total_degree_alg_hom w Q).natDegree = n := by
    rw [← Polynomial.natDegree_mul element_in_b h_eventually_eq_2, h_nat_degree_bound_3, Polynomial.natDegree_monomial, if_neg h0]
  have pred_trace : (weighted_total_degree_alg_hom w P).natTrailingDegree + (weighted_total_degree_alg_hom w Q).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul element_in_b h_eventually_eq_2, h_nat_degree_bound_3, Polynomial.natTrailingDegree_monomial h0]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := weighted_total_degree_alg_hom w P)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := weighted_total_degree_alg_hom w Q)
  refine ⟨(weighted_total_degree_alg_hom w P).natDegree, fun d hd => ?_⟩
  have hc : (weighted_total_degree_alg_hom w P).coeff (Finsupp.weight w d) ≠ 0 := by
    rw [weighted_total_degree_alg_hom_coeff]
    intro e
    have e' := valuation_weight_filtration.mvpoly_coeff_congr d e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, valuation_weight_filtration.mvpoly_zero_coeff_valuation_weight_filtration] at e'
    exact hd e'
  have h3 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h4 := Polynomial.le_natDegree_of_ne_zero hc
  omega

private theorem zero_weight_homogeneous_is_constant {K : Type*} [CommRing K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 0) :
    P = C (P.coeff 0) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu]
  · by_contra kernel_nonzero
    have hw := hP kernel_nonzero
    rw [weight_of_wt_finsupp] at hw
    have h0 : u 0 = 0 := by
      rcases Nat.eq_zero_or_pos (u 0) with h | h
      · exact h
      · have := Nat.mul_pos h ha
        omega
    have h1 : u 1 = 0 := by
      rcases Nat.eq_zero_or_pos (u 1) with h | h
      · exact h
      · have := Nat.mul_pos h hb
        omega
    exact hu (Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩))

private theorem eval_commutes_with_int_cast_weighted_homogeneity_frobenius_approximation {K : Type*} [CommRing K] (x : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    eval (fun i => (x i : K)) (map (Int.castRingHom K) P) = ((eval x P : ℤ) : K) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem relative_prime_eval_2 : relative_prime_eval := by
  intro p _ a b δ Φ x hD _ _ hx
  classical
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hxK : ((x 0 : base_ring_p p) * (x 1 : base_ring_p p)) * ((eval x Φ : ℤ) : base_ring_p p) ≠ 0 := by
    intro h0
    apply hx
    rw [← CharP.intCast_eq_zero_iff (base_ring_p p) p]
    push_cast
    exact h0
  have h_x_nonzero := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hxK).1
  have h_diff_at_2 := (mul_ne_zero_iff.1 hxK).2
  have c1 : ((x 1 : base_ring_p p)) ^ a ≠ 0 := pow_ne_zero _ h_x_nonzero.2
  have c2 : ((x 0 : base_ring_p p)) ^ b ≠ 0 := pow_ne_zero _ h_x_nonzero.1
  obtain ⟨L, hessian_def⟩ : ∃ L, L = reduce_phi_mod_p p (binomial_gap_polynomial a b x) := ⟨_, rfl⟩
  rw [← hessian_def]
  have hL : L = C ((x 1 : base_ring_p p) ^ a) * X 0 ^ b - C ((x 0 : base_ring_p p) ^ b) * X 1 ^ a := by
    rw [hessian_def]
    first
      | (simp only [reduce_phi_mod_p, binomial_gap_polynomial, map_sub, map_mul, map_pow, map_C, map_X, eq_intCast]; done)
      | simp [reduce_phi_mod_p, binomial_gap_polynomial]
  have kernel_nonzero : (Finsupp.single (1 : Fin 2) a) ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hcoeff : ∀ u, L.coeff u =
      (x 1 : base_ring_p p) ^ a * (if Finsupp.single 0 b = u then 1 else 0) -
        (x 0 : base_ring_p p) ^ b * (if Finsupp.single 1 a = u then 1 else 0) := by
    intro u
    rw [hL, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  have hcb : L.coeff (Finsupp.single 0 b) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg kernel_nonzero]
    simpa using c1
  have hca : L.coeff (Finsupp.single 1 a) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg (Ne.symm kernel_nonzero)]
    simpa using c2
  have h_weighted_homog : L.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (a * b) := by
    intro u hu
    rw [hcoeff] at hu
    by_cases h1 : Finsupp.single 0 b = u
    · subst h1
      rw [weight_of_wt_finsupp]
      simp
      ring
    · by_cases h2 : Finsupp.single 1 a = u
      · subst h2
        rw [weight_of_wt_finsupp]
        simp
      · rw [if_neg h1, if_neg h2] at hu
        simp at hu
  have h_eval_zero_18 : eval (fun i => (x i : base_ring_p p)) L = 0 := by
    rw [hL]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
    ring
  have l_pos : L ≠ 0 := by
    intro h
    rw [h, valuation_weight_filtration.mvpoly_zero_coeff_valuation_weight_filtration] at hcb
    exact hcb rfl
  intro d tower_degree_lower_bound h_mem_tangent_cone
  obtain ⟨e, he⟩ := tower_degree_lower_bound
  have h_rat_between_2 : d * e ≠ 0 := he ▸ l_pos
  have hiso : (d * e).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (a * b) := he ▸ h_weighted_homog
  obtain ⟨k, hk⟩ := weighted_homogeneous_factor hiso h_rat_between_2
  obtain ⟨k', hk'⟩ := weighted_homogeneous_factor (P := e) (Q := d)
    (by rw [mul_comm]; exact hiso) (by rw [mul_comm]; exact h_rat_between_2)
  have hsum : k + k' = a * b := by
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 h_rat_between_2
    rw [← (hk.mul hk') hu, hiso hu]
  have h_coeff_bound_22 : (d * e).coeff (Finsupp.single 0 b) ≠ 0 := he ▸ hcb
  rw [coeff_mul] at h_coeff_bound_22
  obtain ⟨q, hq, h_q_ne_zero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_coeff_bound_22
  have integral_valued_implies_bounded_denominator : q.1 1 = 0 ∧ q.2 1 = 0 := by
    have hq' : q.1 + q.2 = Finsupp.single 0 b := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | exact Finset.mem_antidiagonal.1 hq | simpa using hq
    have := congrArg (fun f => f 1) hq'
    simp at this
    omega
  have hak : a ∣ k := ⟨q.1 0, by
    have hw := hk (left_ne_zero_of_mul h_q_ne_zero_2)
    rw [weight_of_wt_finsupp, integral_valued_implies_bounded_denominator.1] at hw
    rw [← hw]
    ring⟩
  have h_a_le_k : a ∣ k' := ⟨q.2 0, by
    have hw := hk' (right_ne_zero_of_mul h_q_ne_zero_2)
    rw [weight_of_wt_finsupp, integral_valued_implies_bounded_denominator.2] at hw
    rw [← hw]
    ring⟩
  have h_bound_55 : (d * e).coeff (Finsupp.single 1 a) ≠ 0 := he ▸ hca
  rw [coeff_mul] at h_bound_55
  obtain ⟨r, hr, h_r_ne_zero_2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_bound_55
  have hr0 : r.1 0 = 0 ∧ r.2 0 = 0 := by
    have hr' : r.1 + r.2 = Finsupp.single 1 a := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hr | exact Finset.mem_antidiagonal.1 hr | simpa using hr
    have := congrArg (fun f => f 0) hr'
    simp at this
    omega
  have h_dim_bound : b ∣ k := ⟨r.1 1, by
    have hw := hk (left_ne_zero_of_mul h_r_ne_zero_2)
    rw [weight_of_wt_finsupp, hr0.1] at hw
    rw [← hw]
    ring⟩
  have h_b_dvd_k : b ∣ k' := ⟨r.2 1, by
    have hw := hk' (right_ne_zero_of_mul h_r_ne_zero_2)
    rw [weight_of_wt_finsupp, hr0.2] at hw
    rw [← hw]
    ring⟩
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.frobenius_composition hak h_dim_bound
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.frobenius_composition h_a_le_k h_b_dvd_k
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hij : i + j = 1 := by
    have h' : a * b * (i + j) = a * b * 1 := by rw [mul_add, ← hi, ← hj, hsum, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hpos h'
  have moller_character_formula : d ≠ 0 := left_ne_zero_of_mul h_rat_between_2
  have he0 : e ≠ 0 := right_ne_zero_of_mul h_rat_between_2
  rcases Nat.eq_zero_or_pos i with kernel_preservation_bounded_height_polynomials_and_eigenform_exi | kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  ·
    have transition_matrix_existence : k = 0 := by rw [hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, mul_zero]
    rw [transition_matrix_existence] at hk
    have h_bound_40 := zero_weight_homogeneous_is_constant ha hb hk
    have hc : d.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at h_bound_40
      exact moller_character_formula h_bound_40
    rw [h_bound_40]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 hc)
  ·
    exfalso
    have transition_matrix_existence : k' = 0 := by
      have : j = 0 := by omega
      rw [hj, this, mul_zero]
    rw [transition_matrix_existence] at hk'
    have heC := zero_weight_homogeneous_is_constant ha hb hk'
    have hc : e.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at heC
      exact he0 heC
    have tendsto_eventually : eval (fun i => (x i : base_ring_p p)) d = 0 := by
      have h' := h_eval_zero_18
      rw [he, map_mul, heC, eval_C] at h'
      exact (mul_eq_zero.1 h').resolve_right hc
    obtain ⟨g, hg⟩ := h_mem_tangent_cone
    have h' := congrArg (eval (fun i => (x i : base_ring_p p))) hg
    rw [map_mul, tendsto_eventually, zero_mul, reduce_phi_mod_p, eval_commutes_with_int_cast_weighted_homogeneity_frobenius_approximation] at h'
    exact h_diff_at_2 h'

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
