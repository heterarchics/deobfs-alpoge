import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

private def weighted_coefficient_sum_teichmuller_lift_construction (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : ℝ :=
  ∑ m ∈ Δ.support, ((Δ.coeff m).natAbs : ℝ)

private lemma eval_delta_bound_by_coeff_norm {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} {d : ℕ} (hΔ : Δ.IsHomogeneous d)
    (G : quotient_etale_pderiv_vanishing ℂ) {K : ℝ} (hG : ∀ m, ‖G.coeff m‖ ≤ K) :
    ‖gen_element_of_index_schanuel_main_existence Δ G‖ ≤ weighted_coefficient_sum_teichmuller_lift_construction Δ * K ^ d := by
  unfold gen_element_of_index_schanuel_main_existence
  rw [aeval_def, eval₂_eq, weighted_coefficient_sum_teichmuller_lift_construction, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  have total_coeff_degree : ∑ n ∈ m.support, m n = d := by
    have h := hΔ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  refine mul_le_mul (le_of_eq ?_) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  · simp [Nat.cast_natAbs]
  · calc ∏ n ∈ m.support, ‖G.coeff n ^ m n‖ ≤ ∏ n ∈ m.support, K ^ m n := by
          gcongr with n hn
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hG n) _
      _ = K ^ d := by rw [Finset.prod_pow_eq_pow_sum, total_coeff_degree]

private lemma inverse_series_map_injective {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : quotient_etale_pderiv_vanishing R) : gen_element_of_index_schanuel_main_existence Δ (map φ G) = φ (gen_element_of_index_schanuel_main_existence Δ G) := by
  simp only [gen_element_of_index_schanuel_main_existence, aeval_def, hom_eval₂, coeff_map]
  congr 1
  exact RingHom.ext_int _ _

private lemma eval_map_commutes_discriminant_ring_map_commute {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : quotient_etale_pderiv_vanishing R)
    (y : Fin 3 → R) : eval (φ ∘ y) (map φ P) = φ (eval y P) := by
  rw [eval_map]
  change _ = φ (eval₂ (RingHom.id R) y P)
  rw [hom_eval₂, RingHom.comp_id]
  rfl

private lemma homogeneous_form_scaling {P : quotient_etale_pderiv_vanishing ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (c : ℂ)
    (y : Fin 3 → ℂ) : eval (c • y) P = c ^ n * eval y P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : ∑ j, m j = n := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    total_coeff_degree]
  ring

private lemma delta_eval_double_bound {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (h_bilinear_bound_3 : gradient_vanishing_mod_ideal)
    (hδ : 3 ≤ δ) (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) {G : quotient_etale_pderiv_vanishing ℂ} (hG : G.IsHomogeneous δ)
    (hc : ∀ m, ‖G.coeff m‖ ≤ 1) {x : Fin 3 → ℂ} {i : Fin 3} (hxi : x i = 1) (hx : eval x G = 0)
    (hg : ‖braid_vector G x‖ ≤ 1) :
    ‖gen_element_of_index_schanuel_main_existence Δ G‖ ≤ 7 ^ (3 * (δ - 1) ^ 2) * weighted_coefficient_sum_teichmuller_lift_construction Δ * ‖braid_vector G x‖ ^ 2 := by
  set g := braid_vector G x with g_def_2
  have hS0 : 0 ≤ weighted_coefficient_sum_teichmuller_lift_construction Δ := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases (norm_nonneg g).eq_or_lt with h0 | hpos
  · have hg0 : g = 0 := norm_eq_zero.mp h0.symm
    have h := (h_bilinear_bound_3 δ Δ hδ hΔ ℂ G x i ⊥ hG hxi (fun j => by simp [← g_def_2, hg0])).1 hx
    rw [pow_two, Ideal.bot_mul, Ideal.mem_bot] at h
    rw [h, norm_zero]
    positivity
  set r : ℝ := ‖g‖⁻¹ with h_def_4
  have hr1 : 1 ≤ r := (one_le_inv₀ hpos).mpr hg
  have hr0 : 0 < r := one_pos.trans_le hr1
  have place_log_norm_eq : r * ‖g‖ = 1 := inv_mul_cancel₀ hpos.ne'
  set L : quotient_etale_pderiv_vanishing ℂ := ∑ j, C (g j) * X j with hessian_def
  set B : quotient_etale_pderiv_vanishing ℂ := L * X i ^ (δ - 1) with b_def
  set tower_fixed_subgroup : quotient_etale_pderiv_vanishing (Polynomial ℂ) :=
    map Polynomial.C G - C (1 - Polynomial.X) * map Polynomial.C B with h_map_expr
  set y : Fin 3 → Polynomial ℂ := Polynomial.C ∘ x with h_y_def_2
  have hL : eval x L = 0 := by
    have h := congrArg (eval x) hG.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, map_nsmul, hx, nsmul_zero] at h
    rw [← h]
    simp only [hessian_def, map_sum, map_mul, eval_C, eval_X, g_def_2, braid_vector]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hB : eval x B = 0 := by simp [b_def, hL]
  have h_l1_norm_height : ∀ j, eval x (pderiv j B) = g j := by
    intro j
    rw [b_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hL, zero_mul,
      zero_add, map_pow, eval_X, hxi, one_pow, one_mul, hessian_def]
    simp [pderiv_X, Pi.single_apply]
  have h_l_bound_2 : L.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin 3) (g j)).mul (isHomogeneous_X ℂ j)
  have h_m_bound : B.IsHomogeneous δ := by
    have h := h_l_bound_2.mul (isHomogeneous_X_pow i (δ - 1))
    rwa [show 1 + (δ - 1) = δ by omega] at h
  have h_aeval_ne_zero_3 : tower_fixed_subgroup.IsHomogeneous δ := by
    have h := (isHomogeneous_C (Fin 3) (1 - Polynomial.X : Polynomial ℂ)).mul (h_m_bound.map Polynomial.C)
    rw [zero_add] at h
    exact (hG.map Polynomial.C).sub h
  have is_unit_preserved_under_ring_map : ∀ z : ℂ, map (Polynomial.evalRingHom z) tower_fixed_subgroup = G - C (1 - z) * B := by
    intro z
    have hcomp : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ := by ext; simp
    simp [h_map_expr, map_map, hcomp, map_id]
  have complex_sign_to_zmod2 : ∀ z : ℂ, (gen_element_of_index_schanuel_main_existence Δ tower_fixed_subgroup).eval z = gen_element_of_index_schanuel_main_existence Δ (G - C (1 - z) * B) := by
    intro z
    rw [← is_unit_preserved_under_ring_map, inverse_series_map_injective]
    rfl
  have hyi : y i = 1 := by simp [h_y_def_2, hxi]
  have homogeneous_form_eval_diophantine_approximation_main_2 : eval y tower_fixed_subgroup = 0 := by
    simp only [h_map_expr, map_sub, map_mul, eval_C, h_y_def_2, eval_map_commutes_discriminant_ring_map_commute, hx, hB, map_zero, mul_zero,
      sub_zero]
  have hgr : ∀ j, braid_vector tower_fixed_subgroup y j ∈ Ideal.span {(Polynomial.X : Polynomial ℂ)} := by
    intro j
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    have h : Polynomial.eval 0 (braid_vector tower_fixed_subgroup y j) = eval x (pderiv j (G - C (1 - 0) * B)) := by
      have hy0 : (Polynomial.evalRingHom 0) ∘ y = x := by funext k; simp [h_y_def_2]
      rw [← is_unit_preserved_under_ring_map 0, pderiv_map]
      change Polynomial.evalRingHom 0 (eval y (pderiv j tower_fixed_subgroup)) = _
      rw [← eval_map_commutes_discriminant_ring_map_commute, hy0]
    rw [h, sub_zero, map_one, one_mul, map_sub, map_sub, h_l1_norm_height]
    change eval x (pderiv j G) - g j = 0
    rw [g_def_2]
    exact sub_self _
  obtain ⟨Q, hQ⟩ : (Polynomial.X ^ 2 : Polynomial ℂ) ∣ gen_element_of_index_schanuel_main_existence Δ tower_fixed_subgroup := by
    have h := (h_bilinear_bound_3 δ Δ hδ hΔ (Polynomial ℂ) tower_fixed_subgroup y i _ h_aeval_ne_zero_3 hyi hgr).1 homogeneous_form_eval_diophantine_approximation_main_2
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  have hBc : ∀ n, ‖B.coeff n‖ ≤ 3 * ‖g‖ := by
    intro n
    have hB' : B = ∑ j, monomial (Finsupp.single j 1 + Finsupp.single i (δ - 1)) (g j) := by
      rw [b_def, hessian_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [X_pow_eq_monomial, X, C_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
    rw [hB', coeff_sum]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j : Fin 3, ‖g‖ := Finset.sum_le_sum fun j _ => by
          rw [coeff_monomial]
          split_ifs
          exacts [norm_le_pi_norm g j, by simp]
      _ = 3 * ‖g‖ := by simp
  have hPz : ∀ z : ℂ, ‖z‖ ≤ r → ‖(gen_element_of_index_schanuel_main_existence Δ tower_fixed_subgroup).eval z‖ ≤ weighted_coefficient_sum_teichmuller_lift_construction Δ * 7 ^ (3 * (δ - 1) ^ 2) := by
    intro z hz
    rw [complex_sign_to_zmod2]
    refine eval_delta_bound_by_coeff_norm hΔ.1 _ fun n => ?_
    rw [coeff_sub, coeff_C_mul]
    have coordinate_satisfies_H : ‖1 - z‖ ≤ 1 + r := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖G.coeff n - (1 - z) * B.coeff n‖ ≤ ‖G.coeff n‖ + ‖1 - z‖ * ‖B.coeff n‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 1 + (1 + r) * (3 * ‖g‖) :=
          add_le_add (hc n) (mul_le_mul coordinate_satisfies_H (hBc n) (norm_nonneg _) (by positivity))
      _ ≤ 7 := by nlinarith
  have hQb : ‖Q.eval 1‖ ≤ weighted_coefficient_sum_teichmuller_lift_construction Δ * 7 ^ (3 * (δ - 1) ^ 2) / r ^ 2 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 r) Metric.isBounded_ball
      Q.differentiable.diffContOnCl (fun z hz => ?_) ?_
    · rw [frontier_ball _ hr0.ne'] at hz
      have hzr : ‖z‖ = r := by simpa using hz
      have h := hPz z hzr.le
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow, hzr] at h
      rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [closure_ball _ hr0.ne']
      simpa using hr1
  have house_one_le_one_house_function_and_theta_polynomials : gen_element_of_index_schanuel_main_existence Δ G = Q.eval 1 := by
    have h := complex_sign_to_zmod2 1
    simp only [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
      sub_self, map_zero, zero_mul, sub_zero] at h
    exact h.symm
  rw [house_one_le_one_house_function_and_theta_polynomials]
  refine hQb.trans (le_of_eq ?_)
  rw [h_def_4, inv_pow, div_inv_eq_mul]
  ring

private lemma g_prime_lower_bound {δ : ℕ} (hδ : 3 ≤ δ) : 3 * (3 * (δ - 1) ^ 2) + (3 * δ) ^ 5 ≤ (3 * δ) ^ 7 := by
  have h1 : (δ - 1) ^ 2 ≤ δ ^ 2 := Nat.pow_le_pow_left (Nat.sub_le δ 1) 2
  have h2 : (3 * δ) ^ 2 ≤ (3 * δ) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 2 ≤ (3 * δ) ^ 2 := by nlinarith
  have h3 : 2 * (3 * δ) ^ 5 ≤ (3 * δ) ^ 7 :=
    calc 2 * (3 * δ) ^ 5 ≤ (3 * δ) ^ 2 * (3 * δ) ^ 5 := Nat.mul_le_mul_right _ h4
      _ = (3 * δ) ^ 7 := by ring
  have h5 : (3 * δ) ^ 2 = 9 * δ ^ 2 := by ring
  linarith

theorem quadratic_plus_monotone_satisfies_parametrization_bound : growth_condition_quadratic_plus_monotone := by
  intro h_bilinear_bound_3 δ Δ hδ hΔ G x hG hc
  have hS : weighted_coefficient_sum_teichmuller_lift_construction Δ ≤ 2 ^ (3 * δ) ^ 5 := by
    unfold weighted_coefficient_sum_teichmuller_lift_construction; exact_mod_cast hΔ.2.1
  have h1 : ‖gen_element_of_index_schanuel_main_existence Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 := by
    have h := eval_delta_bound_by_coeff_norm hΔ.1 G hc
    rw [one_pow, mul_one] at h
    exact h.trans hS
  refine ⟨h1, fun hx h0 => ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxk : ‖x k‖ = 1 := le_antisymm (hx ▸ norm_le_pi_norm x k)
    (hx ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hk j (Finset.mem_univ _))
  have hu : x k ≠ 0 := by
    intro h; rw [h, norm_zero] at hxk; exact zero_ne_one hxk
  set y := (x k)⁻¹ • x with h_y_def_2
  have hyk : y k = 1 := by simp [y, hu]
  have hy : eval y G = 0 := by rw [homogeneous_form_scaling hG, h0, mul_zero]
  have hcomp : ∀ j, ‖braid_vector G y j‖ = ‖braid_vector G x j‖ := by
    intro j
    change ‖eval y (pderiv j G)‖ = ‖eval x (pderiv j G)‖
    rw [homogeneous_form_scaling hG.pderiv, norm_mul, norm_pow, norm_inv, hxk]
    simp
  have hnorm : ‖braid_vector G y‖ = ‖braid_vector G x‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hcomp j).le.trans (norm_le_pi_norm _ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (hcomp j).ge.trans (norm_le_pi_norm _ j))
  have v_le_bound_expr : (7 : ℝ) ^ (3 * (δ - 1) ^ 2) * weighted_coefficient_sum_teichmuller_lift_construction Δ ≤ 2 ^ (3 * δ) ^ 7 := by
    have h7 : (7 : ℝ) ^ (3 * (δ - 1) ^ 2) ≤ 2 ^ (3 * (3 * (δ - 1) ^ 2)) := by
      rw [pow_mul (2 : ℝ) 3]
      exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (7 : ℝ) ≤ 2 ^ 3) _
    calc (7 : ℝ) ^ (3 * (δ - 1) ^ 2) * weighted_coefficient_sum_teichmuller_lift_construction Δ
        ≤ 2 ^ (3 * (3 * (δ - 1) ^ 2)) * 2 ^ (3 * δ) ^ 5 := mul_le_mul h7 hS (by
          exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 2 ^ (3 * (3 * (δ - 1) ^ 2) + (3 * δ) ^ 5) := by rw [pow_add]
      _ ≤ 2 ^ (3 * δ) ^ 7 := pow_le_pow_right₀ (by norm_num) (g_prime_lower_bound hδ)
  rcases le_or_gt ‖braid_vector G x‖ 1 with hle | hgt
  · have h := delta_eval_double_bound h_bilinear_bound_3 hδ hΔ hG hc hyk hy (hnorm ▸ hle)
    rw [hnorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right v_le_bound_expr (sq_nonneg _))
  · calc ‖gen_element_of_index_schanuel_main_existence Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 := h1
      _ ≤ 2 ^ (3 * δ) ^ 7 := pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ ≤ 2 ^ (3 * δ) ^ 7 * ‖braid_vector G x‖ ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
