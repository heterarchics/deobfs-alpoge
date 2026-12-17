import Proofs.weighted_homogeneous_degree

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial
open D (complex_p_adic_instances rename_to_fin3_fin2_root_height_bounds_3 nnreal_weighted_index eval_polynomial_at_pair coeff_derivative_sum)

namespace ideal_membership_statement

section
variable {K : Type} [Field K]

theorem weighted_homogeneous_constant (a : ℕ) (h : K[X]) : nnreal_weighted_index a (h.natDegree : ℤ) (C h : K[X][X]) := by
  intro i hi
  rcases i with _ | i
  · simp
  · simp at hi

theorem weighted_homogeneous_pow_root_height_bounds_3 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : nnreal_weighted_index a n u) (k : ℕ) : nnreal_weighted_index a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using weighted_homogeneous_constant a (1 : K[X])
  | succ k ih =>
    rw [pow_succ]
    have := (D.auxiliary_weight_bounds_hold K a).1 _ _ _ _ ih hu
    push_cast
    convert this using 1
    ring

theorem lead_is_weighted_homogeneous (a N p n : ℕ) (v : Fin 3) :
    (lead (K := K) p n v).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (p * (weight_vector_irreducibility_height_bounds_3 a N v + 1)) := by
  unfold lead
  have hX : ∀ (u : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X u : complex_p_adic_instances K) ^ k).IsWeightedHomogeneous
      (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (k * tag_of (weight_vector_irreducibility_height_bounds_3 a N) p u) := fun u k => (MvPolynomial.isWeightedHomogeneous_X K _ u).pow k
  have wt : ∀ {φ : complex_p_adic_instances K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) m →
      φ.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) m' := fun h hφ => h ▸ hφ
  rw [← map_natCast (MvPolynomial.C : K →+* complex_p_adic_instances K) n, ← pow_one (MvPolynomial.X (v, 1) : complex_p_adic_instances K),
    ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : complex_p_adic_instances K)]
  exact (wt (by simp [tag_of, weight_vector_irreducibility_height_bounds_3]; ring) ((hX (2, 0) p).mul (hX (v, 1) 1))).sub
    (wt (by simp [tag_of, weight_vector_irreducibility_height_bounds_3]; ring) (((MvPolynomial.isWeightedHomogeneous_C _ _).mul (hX (v, 0) p)).mul (hX (2, 1) 1)))

theorem weighted_homogeneous_division {a N : ℕ} {n : ℤ} {G u h : K[X][X]} (hG : G.Monic) (hd : G.natDegree = N) (hw : nnreal_weighted_index a (a * N) G)
    (hu : nnreal_weighted_index a n u) (hh : u = G * h) : nnreal_weighted_index a (n - a * N) h := by
  have := ((D.auxiliary_weight_bounds_hold K a).2.2.2.2.2.1 N n G u hG hd hw hu).2
  rwa [hh, Polynomial.mul_divByMonic_cancel_left _ hG] at this

end

end ideal_membership_statement

open ideal_membership_statement in
set_option maxHeartbeats 1000000 in
theorem ideal_membership_statement_holds : ideal_membership_statement := by
  intro p _ K _ _ a N G b Δ C0 hA hC hp q qs vanishing_of_t_entries ρ R R' local_smoothness hq hqs hqt hρ h1 h2 h3
  obtain ⟨hR, hR'⟩ := local_smoothness
  have imaginary_part_inequality := hA.a1
  have hmonic := hA.monic
  have total_coeff_degree := hA.deg
  have hwG := hA.coeff_of_eval2_result
  have hwc := hA.omega_matrix_def
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by have := hA.N2; omega⟩
  set δ := Δ.natDegree with hδ
  set k := ceiling_quotient_formula p (n + 2) with hk
  set o := degree_shift_bound_irreducibility_height_bounds p (n + 2) with ho
  have h_bound_18 : D.arithmetic_expression_p_a_N p a (n + 2) = p * (a * (n + 2) + 2) := rfl
  have h_denominator_bound : arithmetic_expression_p_a_N p a (n + 2) = p * (a * (n + 2) * (n + 1) + a + 2) := by simp [arithmetic_expression_p_a_N]
  have hom' : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by
    have h5 := Nat.div_add_mod (p + 2 * (n + 2) - 1) (2 * (n + 2))
    have reduction_coordinate_height_dichotomy := Nat.mod_lt (p + 2 * (n + 2) - 1) (show 2 * (n + 2) > 0 by omega)
    have h7 : o = p + (p + 2 * (n + 2) - 1) / (2 * (n + 2)) := rfl
    have z_sub_x_ne_zero : p + 2 * (n + 2) - 1 = p + 2 * n + 3 := by omega
    rw [h7]
    rw [z_sub_x_ne_zero] at h5 reduction_coordinate_height_dichotomy ⊢
    generalize (p + 2 * n + 3) / (2 * (n + 2)) = q0 at h5 ⊢
    generalize (p + 2 * n + 3) % (2 * (n + 2)) = poly_f at h5 reduction_coordinate_height_dichotomy
    nlinarith
  have hap : a * (n + 2) ≤ p := by nlinarith
  set analytic_bound_2 := arithmetic_expression_p_a_N p a (n + 2) with h_comap_eq_w
  set E := 2 * (n + 2) * (a * (n + 2)) with hE
  set M := 2 * (n + 2) * (p * δ) + 2 * (n + 2) * analytic_bound_2 with hM
  have valuation_subring_transfer_4 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * analytic_bound_2 := by rw [h_denominator_bound]; ring_nf; omega
  have p_mul_le_bound : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * analytic_bound_2 := by rw [h_denominator_bound]; ring_nf; omega
  have hh := Nat.mul_le_mul_right (a * (n + 2) * (n + 2)) hp1
  have h_upper_bound_10 : E + p * (2 * (n + 2) * a + 1) ≤ M := by rw [hM, hE, h_denominator_bound]; ring_nf at hh ⊢; omega
  have epq_le_m : E + p * (2 * (n + 2) + 1) ≤ M := by rw [hM, hE, h_denominator_bound]; ring_nf at hh ⊢; omega
  have h_sum_le_m : p + p * E ≤ M := by rw [hM, hE, h_denominator_bound]; ring_nf; omega
  have graded_implies_main : 2 * (n + 2) * a ≤ E := by rw [hE]; nlinarith
  have fg_top_transitive : 2 * (n + 2) ≤ E := by rw [hE]; nlinarith
  have hpz : (1 : ℤ) ≤ p := by exact_mod_cast hp1
  have h_z_prop : (1 : ℤ) ≤ a := by exact_mod_cast imaginary_part_inequality
  have hnz : (0 : ℤ) ≤ n := by positivity
  have hij_result : (0 : ℤ) ≤ δ := by positivity
  have h_k_lt_z : (0 : ℤ) ≤ k := by positivity
  have h_intro_var_30 : (p : ℤ) * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * o := by exact_mod_cast hom'
  have a_n_plus_two_le_p : (a : ℤ) * (n + 2) ≤ p := by exact_mod_cast hap
  have h_poly_degree_eq : ((D.arithmetic_expression_p_a_N p a (n + 2) : ℕ) : ℤ) = p * (a * (n + 2) + 2) := by rw [h_bound_18]; push_cast; ring
  have h_nat_int_eq : ((analytic_bound_2 : ℕ) : ℤ) = p * (a * (n + 2) * (n + 1) + a + 2) := by rw [h_denominator_bound]; push_cast; ring
  have hpa : (0 : ℤ) ≤ p * a * n := by positivity
  have h_nonneg_product_20 : (0 : ℤ) ≤ p * δ := by positivity
  have m1 : (0 : ℤ) ≤ p * a * (n + 2) * n := by positivity
  have double_poly_map : (0 : ℤ) ≤ p * a := by positivity
  have galois_division_valuation : (0 : ℤ) ≤ p * a * (n + 2) * (n + 1) := by positivity
  have h_o_nonneg_2 : (0 : ℤ) ≤ o := by positivity
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, hmono, hdt, homogeneous_poly_deriv_at_zero, -, -, -⟩ := D.auxiliary_weight_bounds_hold K a
  have h_aeval_eq_eval : nnreal_weighted_index a ((p * δ : ℕ) : ℤ) (C (Δ ^ p)) := by
    have := weighted_homogeneous_constant a (Δ ^ p)
    rwa [natDegree_pow] at this
  have hg : nnreal_weighted_index a (a * (n + 2 : ℕ) - a) (derivative G) := homogeneous_poly_deriv_at_zero _ _ hwG
  have hgt : nnreal_weighted_index a (a * (n + 2 : ℕ) - 1) (coeff_derivative_sum G) := hdt _ _ hwG
  obtain ⟨k1', from_membership⟩ := h1
  obtain ⟨action_intertwines_real, transfer_prop_a⟩ := h2
  obtain ⟨h3_left, k_at_least_three⟩ := h3
  have period_matrix_col0 : nnreal_weighted_index a (((p * δ : ℕ) : ℤ) + analytic_bound_2 - a * (n + 2 : ℕ)) k1' := by
    refine weighted_homogeneous_division hmonic total_coeff_degree hwG (bound_add_diophantine_approximation_bounds_7 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_aeval_eq_eval hq))
      (bound_add_diophantine_approximation_bounds_7 _ _ _ (hmono _ _ _ ?_ hR) (hmono _ _ _ ?_ (hmul _ _ _ _ hwc hρ))).1).2 from_membership
    · rw [h_poly_degree_eq, h_nat_int_eq]; push_cast; linarith
    · rw [h_nat_int_eq]; push_cast; linarith
    · rw [h_nat_int_eq]; push_cast; linarith
  have between_points_inequality : nnreal_weighted_index a (((p * δ : ℕ) : ℤ) + analytic_bound_2 - (a + 1) * p - a * (n + 2 : ℕ)) action_intertwines_real := by
    refine weighted_homogeneous_division hmonic total_coeff_degree hwG (bound_add_diophantine_approximation_bounds_7 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_aeval_eq_eval hqs))
      (hmono _ _ _ ?_ (hmul _ _ _ _ (weighted_homogeneous_pow_root_height_bounds_3 hg p) hρ))).2 transfer_prop_a
    · rw [h_poly_degree_eq, h_nat_int_eq]; push_cast; linarith
    · rw [h_nat_int_eq]; push_cast; linarith
  have weight_vector_root_height_bounds_3_3 : nnreal_weighted_index a (((p * δ : ℕ) : ℤ) + analytic_bound_2 - 2 * p - a * (n + 2 : ℕ)) h3_left := by
    refine weighted_homogeneous_division hmonic total_coeff_degree hwG (bound_add_diophantine_approximation_bounds_7 _ _ _ (hmono _ _ _ ?_ (hmul _ _ _ _ h_aeval_eq_eval hqt))
      (bound_add_diophantine_approximation_bounds_7 _ _ _ (hmono _ _ _ ?_ hR') (hmono _ _ _ ?_ (hmul _ _ _ _ (weighted_homogeneous_pow_root_height_bounds_3 hgt p) hρ))).1).2 k_at_least_three
    · rw [h_poly_degree_eq, h_nat_int_eq]; push_cast; linarith
    · rw [h_nat_int_eq]; push_cast; linarith
    · rw [h_nat_int_eq]; push_cast; linarith
  have h_analytic_bound_2 : D.arithmetic_expression_p_a_N p a (n + 2) ≤ analytic_bound_2 := by rw [h_bound_18, h_denominator_bound]; ring_nf; omega
  have h_degree_bound : (2 : ℤ) * (n + 2) * (D.arithmetic_expression_p_a_N p a (n + 2) : ℕ) ≤ 2 * (n + 2) * (analytic_bound_2 : ℕ) := by
    have := Nat.mul_le_mul_left (2 * (n + 2)) h_analytic_bound_2
    exact_mod_cast this
  have hnp : (0 : ℤ) ≤ n * p := by positivity
  set ι := algebraMap (complex_p_adic_instances K) (fraction_ring_of_poly_ring K) with hι
  set W := ι (MvPolynomial.X (2, 0)) with h_span_2
  have hW : W ≠ 0 := variable_nonzero_in_fraction_ring_weighted_homogeneous_hom_properties (2, 0)
  set τ := ι (MvPolynomial.X (0, 0)) / W ^ (2 * (n + 2)) with hτ
  set σ := ι (MvPolynomial.X (1, 0)) / W ^ (2 * (n + 2) * a) with hσ
  obtain ⟨χ, w_def_x⟩ : ∃ χ : K[X][X] →+* fraction_ring_of_poly_ring K, χ = (Polynomial.evalRingHom τ).comp
      ((Polynomial.evalRingHom (Polynomial.C σ)).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom (ι.comp MvPolynomial.C)))) := ⟨_, rfl⟩
  have hχ : ∀ {e : ℕ} {m : ℤ} {u : K[X][X]}, nnreal_weighted_index a m u → 2 * ((n + 2 : ℕ) : ℤ) * m ≤ e →
      ι (hom a (n + 2) e u) = W ^ e * χ u := fun hu he => by
    rw [w_def_x]
    exact hom_ring_hom_eval_formula ι hu he hW
  have r1 : χ (C Δ) ^ p * χ q - (χ R + χ (eval_C0 C0) * χ ρ) = χ G * χ k1' := by
    have := congrArg χ from_membership
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have r2 : χ (C Δ) ^ p * χ qs - χ (derivative G) ^ p * χ ρ = χ G * χ action_intertwines_real := by
    have := congrArg χ transfer_prop_a
    simp only [map_sub, map_mul, map_pow] at this
    exact this
  have real_inequality_convexity : χ (C Δ) ^ p * χ vanishing_of_t_entries - (χ R' + χ (coeff_derivative_sum G) ^ p * χ ρ) = χ G * χ h3_left := by
    have := congrArg χ k_at_least_three
    simp only [map_sub, map_add, map_mul, map_pow] at this
    exact this
  have h_w_nonneg : ι (rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a (n + 2) G)) = W ^ E * χ G := by
    rw [identity_weighted_homogeneous_hom_properties]
    exact hχ hwG (le_of_eq (by push_cast [hE]; ring))
  set L1 := lead (K := K) p (2 * (n + 2) * a) 1 with h_l1_def
  set h_zero_smul := lead (K := K) p (2 * (n + 2)) 0 with set_max_bound
  set S1 := ι L1 / W ^ (p * (2 * (n + 2) * a + 1)) with hS1
  set T1 := ι h_zero_smul / W ^ (p * (2 * (n + 2) + 1)) with analytic_approx
  set eval_subst_valuation := ι (tree_eval_degree_bound p a (n + 2) G C0) / W ^ (p * E) with hV1
  set v1 := ι (MvPolynomial.X (2, 1)) / W ^ p with hv1
  have iota_l1_eq : ι L1 = W ^ (p * (2 * (n + 2) * a + 1)) * S1 := by rw [hS1]; field_simp
  have h_eq_6 : ι h_zero_smul = W ^ (p * (2 * (n + 2) + 1)) * T1 := by rw [analytic_approx]; field_simp
  have ideal_coeff_eq : ι (tree_eval_degree_bound p a (n + 2) G C0) = W ^ (p * E) * eval_subst_valuation := by rw [hV1]; field_simp
  have eval_fst_map : ι (MvPolynomial.X (2, 1)) = W ^ p * v1 := by rw [hv1]; field_simp
  have trunc_error_bound_2 : MvPolynomial.X (2, 0) ^ p * tree_eval_degree_bound p a (n + 2) G C0 - (E : complex_p_adic_instances K) * MvPolynomial.X (2, 1) *
      rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a (n + 2) G) ^ p = MvPolynomial.X (2, 0) ^ p * rename_to_fin3_fin2_root_height_bounds_3 K C0 +
        rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 1 (weighted_homogenization_irreducibility_height_bounds a (n + 2) G)) ^ p * L1 +
        rename_to_fin3_fin2_root_height_bounds_3 K (MvPolynomial.pderiv 0 (weighted_homogenization_irreducibility_height_bounds a (n + 2) G)) ^ p * h_zero_smul :=
    frobenius_like_identity_weighted_homogeneous_root_height_bounds_3 C0 (constructed_poly_weighted_homogeneous (by exact_mod_cast hwG))
  have valuation_compat_3 : rename_to_fin3_fin2_root_height_bounds_3 K C0 = hom a (n + 2) (p * E) (eval_C0 C0) :=
    hom_of_weighted_homogeneous_dehom hC.hom hwc (le_of_eq (by push_cast [hE]; ring))
  rw [valuation_compat_3, pderiv_identity, pderiv_zero_homogeneous_hom_eval] at trunc_error_bound_2
  have h_congr_arg := congrArg ι trunc_error_bound_2
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at h_congr_arg
  have h_graded_bound : 2 * (n + 2) * a ≤ 2 * (n + 2) * (a * (n + 2)) := graded_implies_main
  have ineq_two_n_plus_two : 2 * (n + 2) ≤ 2 * (n + 2) * (a * (n + 2)) := fg_top_transitive
  rw [h_w_nonneg, hχ (e := p * E) hwc (le_of_eq (by push_cast [hE]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a) hg (le_of_eq (by push_cast [Nat.cast_sub h_graded_bound]; ring)),
    hχ (e := 2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2)) hgt (le_of_eq (by push_cast [Nat.cast_sub ineq_two_n_plus_two]; ring)),
    iota_l1_eq, h_eq_6, ideal_coeff_eq, eval_fst_map] at h_congr_arg
  have h_power_eq_3 : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2) * a)) ^ p * W ^ (p * (2 * (n + 2) * a + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) * a + r := ⟨_, (Nat.add_sub_cancel' h_graded_bound).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have h_power_identity : (W ^ (2 * (n + 2) * (a * (n + 2)) - 2 * (n + 2))) ^ p * W ^ (p * (2 * (n + 2) + 1)) =
      W ^ (p + p * E) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * (n + 2) * (a * (n + 2)) = 2 * (n + 2) + r := ⟨_, (Nat.add_sub_cancel' ineq_two_n_plus_two).symm⟩
    rw [hE, ← pow_mul, ← pow_add, hr, Nat.add_sub_cancel_left]
    ring_nf
  have eval_subst_eq : eval_subst_valuation - (E : fraction_ring_of_poly_ring K) * v1 * χ G ^ p =
      χ (eval_C0 C0) + χ (derivative G) ^ p * S1 + χ (coeff_derivative_sum G) ^ p * T1 := by
    apply mul_left_cancel₀ (pow_ne_zero (p + p * E) hW)
    linear_combination h_congr_arg + χ (derivative G) ^ p * S1 * h_power_eq_3 + χ (coeff_derivative_sum G) ^ p * T1 * h_power_identity
  have h_e_le_m : E ≤ M := by omega
  have p_linear_bound : p * (2 * (n + 2) * a + 1) ≤ M - E := by omega
  have p_bound_le_m_minus_e : p * (2 * (n + 2) + 1) ≤ M - E := by omega
  have h_bound_product : p * (2 * (n + 2) + 1) ≤ M := by omega
  have h_pe_le_m : p * E ≤ M := by omega
  have poly_analytic_bound_2 : p * (2 * (n + 2) * a + 1) ≤ 2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) := valuation_subring_transfer_4
  have poly_analytic_bound : p * (2 * (n + 2) + 1) ≤ 2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) := p_mul_le_bound
  have h_int_cast_eq : (2 : ℤ) * (n + 2) * (D.arithmetic_expression_p_a_N p a (n + 2) : ℕ) ≤ 2 * (n + 2) * ((arithmetic_expression_p_a_N p a (n + 2) : ℕ) : ℤ) := h_degree_bound
  have hnk : (0 : ℤ) ≤ n * k := by positivity
  have frame_deriv_k : (0 : ℤ) ≤ (analytic_bound_2 : ℕ) := by positivity
  have product_nonneg : (0 : ℤ) ≤ n * (analytic_bound_2 : ℕ) := by positivity
  have hb1 : (0 : ℤ) ≤ 2 * (n + 2) * (p * a * (n + 2) * n + p * a + p - a * (n + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have int_to_rat_coe : 2 * ((n + 2 : ℕ) : ℤ) * (D.arithmetic_expression_p_a_N p a (n + 2) : ℕ) ≤ ((2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) : ℕ) : ℤ) := by
    push_cast; linarith
  have h_degree_ineq : 2 * ((n + 2 : ℕ) : ℤ) * (((D.arithmetic_expression_p_a_N p a (n + 2) : ℕ) : ℤ) - (a + 1) * p) ≤
      ((2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub poly_analytic_bound_2]; linarith
  have h_degree_bound_37 : 2 * ((n + 2 : ℕ) : ℤ) * (((D.arithmetic_expression_p_a_N p a (n + 2) : ℕ) : ℤ) - 2 * p) ≤
      ((2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub poly_analytic_bound]; linarith
  have nat_matrix_to_real : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) ≤ (M : ℕ) := by
    rw [hM]; push_cast; linarith
  have nat_matrix_to_real_fwd : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) ≤ ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_bound_product]; rw [hM]; push_cast; linarith
  have c1 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + analytic_bound_2 - a * (n + 2 : ℕ)) ≤ ((M - E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_e_le_m]; rw [hM, hE]; push_cast; linarith
  have c2 : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + analytic_bound_2 - (a + 1) * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) * a + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_e_le_m, Nat.cast_sub p_linear_bound]; rw [hM, hE]; push_cast; linarith
  have matrix_divisibility_implies_subspace_preservation : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + analytic_bound_2 - 2 * p - a * (n + 2 : ℕ)) ≤
      ((M - E - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_e_le_m, Nat.cast_sub p_bound_le_m_minus_e]; rw [hM, hE]; push_cast; linarith
  have integer_inequality : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤ ((M - p * E : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h_pe_le_m]; rw [hM, hE, h_denominator_bound]; push_cast; linarith
  have bound_expression_le : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) + a * (((n + 2 : ℕ) : ℤ) - 1)) ≤
      ((M - p - p * E : ℕ) : ℤ) := by
    rw [Nat.sub_sub]; push_cast [Nat.cast_sub h_sum_le_m]; rw [hM, hE, h_denominator_bound]; push_cast; linarith
  set eisenstein_series_bounds_2 := rename_to_fin3_fin2_root_height_bounds_3 K (weighted_homogenization_irreducibility_height_bounds a (n + 2) G) with h_eisenstein_bounds
  set ideal_coeffs := tree_eval_degree_bound p a (n + 2) G C0 with coeff_sum_equals_one
  have h_convex_comb_2 : ι (hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * combined_expression p a (n + 2) q qs vanishing_of_t_entries) =
      W ^ M * (χ (C Δ) ^ p * (χ q + χ qs * S1 + χ vanishing_of_t_entries * T1)) := by
    simp only [combined_expression, map_mul, map_add, map_pow]
    rw [hχ (e := 2 * (n + 2) * δ) (weighted_homogeneous_constant a Δ) (le_of_eq (by push_cast; ring)),
      hχ (e := 2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2)) hq int_to_rat_coe,
      hχ (e := 2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) - p * (2 * (n + 2) * a + 1)) hqs h_degree_ineq,
      hχ (e := 2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) - p * (2 * (n + 2) + 1)) hqt h_degree_bound_37, iota_l1_eq, h_eq_6]
    have quadratic_form_expr : (W ^ (2 * (n + 2) * δ)) ^ p * W ^ (2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2)) = W ^ M := by
      rw [hM, h_comap_eq_w, ← pow_mul, ← pow_add]; ring_nf
    have scale_integer_matrix := pow_sub_mul_pow W poly_analytic_bound_2
    have amf_construction := pow_sub_mul_pow W poly_analytic_bound
    linear_combination χ (C Δ) ^ p * (χ q + χ qs * S1 + χ vanishing_of_t_entries * T1) * quadratic_form_expr +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ qs * S1 * scale_integer_matrix +
      (W ^ (2 * (n + 2) * δ)) ^ p * χ (C Δ) ^ p * χ vanishing_of_t_entries * T1 * amf_construction
  have int_to_real_matrix : ι (hom a (n + 2) M R) = W ^ M * χ R := hχ hR nat_matrix_to_real
  have hom_eval_eq : ι (hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_zero_smul) = W ^ M * (χ R' * T1) := by
    rw [map_mul, hχ hR' nat_matrix_to_real_fwd, h_eq_6]
    linear_combination χ R' * T1 * pow_sub_mul_pow W h_bound_product
  have t1 : ι (eisenstein_series_bounds_2 * hom a (n + 2) (M - E) k1') = W ^ M * (χ G * χ k1') := by
    rw [map_mul, h_w_nonneg, hχ period_matrix_col0 c1]
    linear_combination χ G * χ k1' * pow_sub_mul_pow W h_e_le_m
  have t2 : ι (eisenstein_series_bounds_2 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) action_intertwines_real * L1) =
      W ^ M * (χ G * χ action_intertwines_real * S1) := by
    rw [map_mul, map_mul, h_w_nonneg, hχ between_points_inequality c2, iota_l1_eq]
    linear_combination χ G * χ action_intertwines_real * S1 * (W ^ E * pow_sub_mul_pow W p_linear_bound + pow_sub_mul_pow W h_e_le_m)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ι (eisenstein_series_bounds_2 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h3_left * h_zero_smul) =
      W ^ M * (χ G * χ h3_left * T1) := by
    rw [map_mul, map_mul, h_w_nonneg, hχ weight_vector_root_height_bounds_3_3 matrix_divisibility_implies_subspace_preservation, h_eq_6]
    linear_combination χ G * χ h3_left * T1 * (W ^ E * pow_sub_mul_pow W p_bound_le_m_minus_e + pow_sub_mul_pow W h_e_le_m)
  have h_eval_hom_eq : ι (ideal_coeffs * hom a (n + 2) (M - p * E) ρ) = W ^ M * (eval_subst_valuation * χ ρ) := by
    rw [map_mul, ideal_coeff_eq, hχ hρ integer_inequality]
    linear_combination eval_subst_valuation * χ ρ * pow_sub_mul_pow W h_pe_le_m
  have h_eisenstein_img : ι (eisenstein_series_bounds_2 ^ p * ((E : complex_p_adic_instances K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ)) =
      W ^ M * (χ G ^ p * (E : fraction_ring_of_poly_ring K) * v1 * χ ρ) := by
    rw [map_mul, map_pow, h_w_nonneg, map_mul, map_mul, map_natCast, eval_fst_map, hχ hρ bound_expression_le]
    have f : W ^ (M - p - p * E) * W ^ (p + p * E) = W ^ M := by rw [Nat.sub_sub]; exact pow_sub_mul_pow W h_sum_le_m
    linear_combination χ G ^ p * (E : fraction_ring_of_poly_ring K) * v1 * χ ρ * f
  have key : hom a (n + 2) (2 * (n + 2) * δ) (C Δ) ^ p * combined_expression p a (n + 2) q qs vanishing_of_t_entries =
      hom a (n + 2) M R + hom a (n + 2) (M - p * (2 * (n + 2) + 1)) R' * h_zero_smul +
        eisenstein_series_bounds_2 * hom a (n + 2) (M - E) k1' + eisenstein_series_bounds_2 * hom a (n + 2) (M - E - p * (2 * (n + 2) * a + 1)) action_intertwines_real * L1 +
        eisenstein_series_bounds_2 * hom a (n + 2) (M - E - p * (2 * (n + 2) + 1)) h3_left * h_zero_smul + ideal_coeffs * hom a (n + 2) (M - p * E) ρ -
        eisenstein_series_bounds_2 ^ p * ((E : complex_p_adic_instances K) * MvPolynomial.X (2, 1) * hom a (n + 2) (M - p - p * E) ρ) := by
    apply algebra_map_poly_to_fraction_ring_injective
    rw [h_convex_comb_2]
    simp only [map_add, map_sub]
    rw [int_to_real_matrix, hom_eval_eq, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, h_eval_hom_eq, h_eisenstein_img]
    linear_combination W ^ M * (r1 + S1 * r2 + T1 * real_inequality_convexity - χ ρ * eval_subst_eq)
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : complex_p_adic_instances K} {m m' : ℕ}, m = m' → φ.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a (n + 2)) p) m →
        φ.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a (n + 2)) p) m' := fun h hφ => h ▸ hφ
    have e1 := hom_is_weighted_homogeneous (K := K) p hq int_to_rat_coe
    have e2 := (hom_is_weighted_homogeneous (K := K) p hqs h_degree_ineq).mul
      (lead_is_weighted_homogeneous (K := K) a (n + 2) p (2 * (n + 2) * a) 1)
    have eval_rename_sum_inr_eq_aeval_map := (hom_is_weighted_homogeneous (K := K) p hqt h_degree_bound_37).mul
      (lead_is_weighted_homogeneous (K := K) a (n + 2) p (2 * (n + 2)) 0)
    unfold combined_expression
    exact (e1.add (wt (by simp [weight_vector_irreducibility_height_bounds_3]; omega) e2)).add (wt (by simp [weight_vector_irreducibility_height_bounds_3]; omega) eval_rename_sum_inr_eq_aeval_map)
  ·
    have derivative_of_twist_at_zero : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k) +
        ((2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) + 2 * (n + 2) * ceiling_quotient_formula p (n + 2) : ℕ) : ℤ) ≤ (M : ℕ) := by
      rw [hM, h_comap_eq_w, hk]; push_cast; linarith
    have bounded_bivariate_poly : 2 * ((n + 2 : ℕ) : ℤ) * (((p * δ : ℕ) : ℤ) - k - o) +
        ((2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) + 2 * (n + 2) * ceiling_quotient_formula p (n + 2) : ℕ) : ℤ) ≤
          ((M - p * (2 * (n + 2) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h_bound_product]; rw [hM, h_comap_eq_w, hk]; push_cast; linarith
    obtain ⟨A, hA'⟩ := x2_pow_d_divides_hom (K := K) hR derivative_of_twist_at_zero
    obtain ⟨B, hB⟩ := x2_pow_d_divides_hom (K := K) hR' bounded_bivariate_poly
    have m0 : (MvPolynomial.X (2, 0) : complex_p_adic_instances K) ^ (2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) + 2 * (n + 2) * ceiling_quotient_formula p (n + 2)) ∈
        Ideal.span {MvPolynomial.X (2, 0) ^ (2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) + 2 * (n + 2) * ceiling_quotient_formula p (n + 2)), eisenstein_series_bounds_2, ideal_coeffs} :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h_in_ideal_span : eisenstein_series_bounds_2 ∈ Ideal.span {(MvPolynomial.X (2, 0) : complex_p_adic_instances K) ^ (2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) +
        2 * (n + 2) * ceiling_quotient_formula p (n + 2)), eisenstein_series_bounds_2, ideal_coeffs} := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h_coeff_in_span : ideal_coeffs ∈ Ideal.span {(MvPolynomial.X (2, 0) : complex_p_adic_instances K) ^ (2 * (n + 2) * arithmetic_expression_p_a_N p a (n + 2) +
        2 * (n + 2) * ceiling_quotient_formula p (n + 2)), eisenstein_series_bounds_2, ideal_coeffs} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    rw [key, hA', hB]
    exact sub_mem (add_mem (add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ h_in_ideal_span))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_in_ideal_span))) (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h_in_ideal_span)))
      (Ideal.mul_mem_right _ _ h_coeff_in_span)) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h_in_ideal_span p (by omega)))
  ·
    intro ξ h0 h_coeff_eq_8 hw kernel_nonzero hQ
    apply kernel_nonzero
    have hk' := congrArg (MvPolynomial.eval ξ) key
    rw [set_max_bound] at hk'
    simp only [map_add, map_sub, map_mul, map_pow, hQ, h0, h_coeff_eq_8, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (show p ≠ 0 by omega)] at hk'
    rw [hom_eval_formula hR nat_matrix_to_real ξ hw, hom_eval_formula hR' nat_matrix_to_real_fwd ξ hw] at hk'
    have f := pow_sub_mul_pow (ξ (2, 0)) h_bound_product
    have reduction_coordinate_height_dichotomy : ξ (2, 0) ^ (p * (2 * (n + 2) + 1)) * eval_polynomial_at_pair R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) + eval_polynomial_at_pair R' (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2)))
        (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * MvPolynomial.eval ξ (lead p (2 * (n + 2)) 0) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero (M - p * (2 * (n + 2) + 1)) hw)
      linear_combination eval_polynomial_at_pair R (ξ (0, 0) / ξ (2, 0) ^ (2 * (n + 2))) (ξ (1, 0) / ξ (2, 0) ^ (2 * (n + 2) * a)) * f - hk'
    field_simp
    linear_combination reduction_coordinate_height_dichotomy

end bounded_height_framework.irreducibility_height_bounds
