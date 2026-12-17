module
public import Proofs.weierstrass_p_lattice_3

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem elliptic_curve_coefficient_identity {xa weighted_assignment_eval n0_cubed_le_n lam nu α β : K}
    (hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2)
    (hq : 4 * (xa ^ 2 + xa * weighted_assignment_eval + weighted_assignment_eval ^ 2) - lam ^ 2 * (xa + weighted_assignment_eval) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : 4 * (xa + weighted_assignment_eval + n0_cubed_le_n) = lam ^ 2) (hαβ : α + β * lam = 0) (h_degree_varpi_bound : β * nu = 1) :
    4 - g₂ * α ^ 2 - g₃ * α ^ 3 =
        4 * (β * (lam * xa + nu)) * (β * (lam * weighted_assignment_eval + nu)) * (β * (lam * n0_cubed_le_n + nu)) ∧
      -2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β =
        -4 * β * (xa * (β * (lam * weighted_assignment_eval + nu)) * (β * (lam * n0_cubed_le_n + nu)) +
          (β * (lam * xa + nu)) * weighted_assignment_eval * (β * (lam * n0_cubed_le_n + nu)) +
          (β * (lam * xa + nu)) * (β * (lam * weighted_assignment_eval + nu)) * n0_cubed_le_n) := by
  have h2 : g₂ + 2 * lam * nu = -4 * (xa * weighted_assignment_eval + xa * n0_cubed_le_n + weighted_assignment_eval * n0_cubed_le_n) := by
    linear_combination (-1) * hq + (xa + weighted_assignment_eval) * hx3
  have h3 : g₃ + nu ^ 2 = 4 * xa * weighted_assignment_eval * n0_cubed_le_n := by linear_combination xa ^ 2 * hx3 - xa * h2 - hQ
  have hl : lam + nu * α = 0 := by linear_combination nu * hαβ - lam * h_degree_varpi_bound
  have hy : ∀ x, β * (lam * x + nu) = 1 - α * x := fun x => by linear_combination x * hαβ + h_degree_varpi_bound
  rw [hy, hy, hy]
  constructor
  · linear_combination α * hx3 - α ^ 2 * h2 - α ^ 3 * h3 + α * (lam + nu * α) * hl
  · linear_combination β * hx3 - 2 * α * β * h2 - 3 * α ^ 2 * β * h3 + β * (lam + 3 * nu * α) * hl

private theorem valuation_ratio_bound_elliptic (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {x y : K} (hc : y ^ 2 = 4 * x ^ 3 - g₂ * x - g₃)
    (hx : 1 < v x) : y ≠ 0 ∧ 0 < v (x / y) ∧ v (x / y) < 1 ∧ v (1 / y) = v (x / y) ^ 3 := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hx3 : v x < v x ^ 3 := lt_self_pow₀ hx (by norm_num)
  have h_j_bound_5 : v (g₂ * x + g₃) < v (4 * x ^ 3) := by
    rw [map_mul, map_pow, h4, one_mul]
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hx3
    · rw [map_mul]; exact mul_le_of_le_one_left (by positivity) hg₂
    · exact hg₃.trans hx.le
  have hy2 : v y ^ 2 = v x ^ 3 := by
    rw [← map_pow, hc, show 4 * x ^ 3 - g₂ * x - g₃ = 4 * x ^ 3 - (g₂ * x + g₃) by ring,
      v.map_sub_eq_of_lt_left h_j_bound_5, map_mul, map_pow, h4, one_mul]
  have hx0 : 0 < v x := zero_lt_one.trans hx
  have hw : 0 < v y := by
    rcases (show (0 : ℝ≥0) ≤ v y by positivity).lt_or_eq with h | h
    · exact h
    · rw [← h] at hy2; rw [zero_pow two_ne_zero] at hy2; exact absurd hy2.symm (pow_pos hx0 3).ne'
  have hy0 : y ≠ 0 := (v.ne_zero_iff).1 hw.ne'
  refine ⟨hy0, ?_, ?_, ?_⟩
  · rw [map_div₀]; exact div_pos hx0 hw
  · rw [map_div₀, div_lt_one hw]
    have : v x ^ 2 < v y ^ 2 := by rw [hy2]; exact pow_lt_pow_right₀ hx (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  · rw [map_div₀, map_div₀, map_one, div_pow, ← hy2]
    field_simp

private theorem valuation_bound_elliptic_expression (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {sum_derivations_apply_distributes twisted_action_on_triple eval_sum_poly ub : K} {m : ℝ≥0} (hm : m < 1)
    (hsa : v sum_derivations_apply_distributes ≤ m) (quadratic_form_bound_by_rank : v eval_sum_poly ≤ m) (hua : v twisted_action_on_triple ≤ m ^ 3) (select_local_pick_structure : v ub ≤ m ^ 3) :
    v (1 + g₂ * eval_sum_poly * (twisted_action_on_triple + ub) + g₃ * (twisted_action_on_triple ^ 2 + twisted_action_on_triple * ub + ub ^ 2)) = 1 ∧
      v (4 * (sum_derivations_apply_distributes ^ 2 + sum_derivations_apply_distributes * eval_sum_poly + eval_sum_poly ^ 2) - g₂ * twisted_action_on_triple ^ 2) ≤ m ^ 2 := by
  have hm1 : m ≤ 1 := hm.le
  have m_ge_three : m ^ 3 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have w_prime_exists : v twisted_action_on_triple ≤ m := hua.trans m_ge_three
  have h_eventually_ne : v ub ≤ m := select_local_pick_structure.trans m_ge_three
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have hmm : m * m ≤ m := mul_le_of_le_one_left (by positivity) hm1
  have prod : ∀ x y, v x ≤ m → v y ≤ m → v (x * y) ≤ m * m := fun x y hx hy => by
    rw [map_mul]; exact mul_le_mul' hx hy
  constructor
  · rw [add_assoc]
    apply v.map_one_add_of_lt
    refine lt_of_le_of_lt (v.map_add_le ?_ ?_) hm
    · rw [map_mul, map_mul]
      calc v g₂ * v eval_sum_poly * v (twisted_action_on_triple + ub) ≤ 1 * m * m := by
            gcongr
            exact v.map_add_le w_prime_exists h_eventually_ne
        _ ≤ m := by rw [one_mul]; exact hmm
    · rw [map_mul]
      calc v g₃ * v (twisted_action_on_triple ^ 2 + twisted_action_on_triple * ub + ub ^ 2) ≤ 1 * m := by
            gcongr
            rw [sq, sq]
            exact v.map_add_le (v.map_add_le ((prod _ _ w_prime_exists w_prime_exists).trans hmm)
              ((prod _ _ w_prime_exists h_eventually_ne).trans hmm)) ((prod _ _ h_eventually_ne h_eventually_ne).trans hmm)
        _ = m := one_mul m
  · refine v.map_sub_le ?_ ?_
    · rw [map_mul, h4, one_mul, sq sum_derivations_apply_distributes, sq eval_sum_poly, sq m]
      exact v.map_add_le (v.map_add_le (prod _ _ hsa hsa) (prod _ _ hsa quadratic_form_bound_by_rank)) (prod _ _ quadratic_form_bound_by_rank quadratic_form_bound_by_rank)
    · rw [map_mul, map_pow]
      calc v g₂ * v twisted_action_on_triple ^ 2 ≤ 1 * (m ^ 3) ^ 2 := by gcongr
        _ ≤ m ^ 2 := by
          rw [one_mul, ← pow_mul]
          exact pow_le_pow_of_le_one (by positivity)     hm1 (by norm_num)

private theorem valuation_isogeny_ratio_bound (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa def_delta_applied_term weighted_assignment_eval yb n0_cubed_le_n h_zero_set_cover lam nu α β : K} {m : ℝ≥0} (hm0 : 0 < m)
    (hm : m < 1) (hα : v α ≤ m ^ 2) (hβ : v β ≤ m ^ 3) (hya : def_delta_applied_term ≠ 0) (hyb : yb ≠ 0)
    (hca : def_delta_applied_term ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃) (hc3 : h_zero_set_cover ^ 2 = 4 * n0_cubed_le_n ^ 3 - g₂ * n0_cubed_le_n - g₃)
    (h_decomp_10 : def_delta_applied_term = lam * xa + nu) (h_kappa_prop : yb = lam * weighted_assignment_eval + nu) (h_pow_le_pow_three : h_zero_set_cover = -(lam * n0_cubed_le_n + nu))
    (hq : 4 * (xa ^ 2 + xa * weighted_assignment_eval + weighted_assignment_eval ^ 2) - lam ^ 2 * (xa + weighted_assignment_eval) - (g₂ + 2 * lam * nu) = 0)
    (hx3 : n0_cubed_le_n = lam ^ 2 / 4 - xa - weighted_assignment_eval) (hαβ : α + β * lam = 0) (h_degree_varpi_bound : β * nu = 1) :
    1 < v n0_cubed_le_n ∧ v (n0_cubed_le_n / h_zero_set_cover - xa / def_delta_applied_term - weighted_assignment_eval / yb) < m := by
  have h4 : v 4 = 1 := by
    rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  have h_bound_63 : (4 : K) ≠ 0 := fun h => by rw [h, map_zero] at h4; exact zero_ne_one h4
  have hQ : 4 * xa ^ 3 - g₂ * xa - g₃ = (lam * xa + nu) ^ 2 := by rw [← h_decomp_10, hca]
  have v_sub_eq_v_x : 4 * (xa + weighted_assignment_eval + n0_cubed_le_n) = lam ^ 2 := by rw [hx3]; field_simp; ring
  obtain ⟨hA, hB⟩ := elliptic_curve_coefficient_identity hQ hq v_sub_eq_v_x hαβ h_degree_varpi_bound
  rw [← h_decomp_10, ← h_kappa_prop] at hA hB
  have hm1 : m ≤ 1 := hm.le
  have hα1 : v α < 1 := hα.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have one_le_exp_beta : v β < 1 := hβ.trans_lt (pow_lt_one₀ (by positivity) hm (by norm_num))
  have h_exists_poly : v (4 - g₂ * α ^ 2 - g₃ * α ^ 3) = 1 := by
    rw [show 4 - g₂ * α ^ 2 - g₃ * α ^ 3 = 4 - (g₂ * α ^ 2 + g₃ * α ^ 3) by ring,
      v.map_sub_eq_of_lt_left, h4]
    rw [h4]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul, map_pow]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₂)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hg₃)
        (pow_lt_one₀ (by positivity) hα1 (by norm_num))
  have h_poly_coeff_nonneg : 4 - g₂ * α ^ 2 - g₃ * α ^ 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_exists_poly; exact zero_ne_one h_exists_poly
  have h_recursion_snd : lam * n0_cubed_le_n + nu ≠ 0 := fun h => by rw [h, mul_zero, mul_zero] at hA; exact h_poly_coeff_nonneg hA
  have beta_ne_zero_2 : β ≠ 0 := fun h => by rw [h, zero_mul] at h_degree_varpi_bound; exact zero_ne_one h_degree_varpi_bound
  have has_deriv_at_smul_single : β * (lam * n0_cubed_le_n + nu) = 1 - α * n0_cubed_le_n := by linear_combination n0_cubed_le_n * hαβ + h_degree_varpi_bound
  constructor
  · by_contra hle
    push Not at hle
    have hv1 : v (β * (lam * n0_cubed_le_n + nu)) = 1 := by
      rw [has_deriv_at_smul_single]
      apply v.map_one_sub_of_lt
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hle) hα1
    have hvy : v (lam * n0_cubed_le_n + nu) ≤ 1 := by
      rw [← sq_le_one_iff₀ (by positivity), ← map_pow, ← neg_sq, ← h_pow_le_pow_three, hc3]
      refine v.map_sub_le (v.map_sub_le ?_ ?_) hg₃
      · rw [map_mul, map_pow, h4, one_mul]; exact pow_le_one₀ (by positivity) hle
      · rw [map_mul]; exact mul_le_one' hg₂ hle
    rw [map_mul] at hv1
    have : v β * v (lam * n0_cubed_le_n + nu) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hvy) one_le_exp_beta
    exact this.ne hv1
  · have key : n0_cubed_le_n / h_zero_set_cover - xa / def_delta_applied_term - weighted_assignment_eval / yb = (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) /
        (4 - g₂ * α ^ 2 - g₃ * α ^ 3) := by
      rw [eq_div_iff h_poly_coeff_nonneg, hA, hB, h_pow_le_pow_three]
      generalize lam * n0_cubed_le_n + nu = y at h_recursion_snd ⊢
      field_simp
      ring
    rw [key, map_div₀, h_exists_poly, div_one]
    have h3 : v 3 ≤ 1 := by
      rw [show (3 : K) = 2 + 1 by norm_num]
      exact v.map_add_le h2.le (map_one v).le
    calc v (-2 * g₂ * α * β - 3 * g₃ * α ^ 2 * β) = v (β * α * (-(2 * g₂) - 3 * g₃ * α)) := by
          congr 1; ring
      _ ≤ m ^ 3 * m ^ 2 * 1 := by
          rw [map_mul, map_mul]
          gcongr
          refine v.map_sub_le ?_ ?_
          · rw [v.map_neg, map_mul, h2, one_mul]; exact hg₂
          · rw [map_mul, map_mul]
            exact mul_le_one' (mul_le_one' h3 hg₃) hα1.le
      _ = m ^ 5 := by ring
      _ < m := pow_lt_self_of_lt_one₀ hm0 hm (by norm_num)

private theorem existence_of_valuation_coefficients (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {xa def_delta_applied_term weighted_assignment_eval yb : K} {m : ℝ≥0} (hm : m < 1) (hya : def_delta_applied_term ≠ 0)
    (hyb : yb ≠ 0) (hca : def_delta_applied_term ^ 2 = 4 * xa ^ 3 - g₂ * xa - g₃)
    (hcb : yb ^ 2 = 4 * weighted_assignment_eval ^ 3 - g₂ * weighted_assignment_eval - g₃)
    (hsa : v (xa / def_delta_applied_term) ≤ m) (quadratic_form_bound_by_rank : v (weighted_assignment_eval / yb) ≤ m) (hua : v (1 / def_delta_applied_term) ≤ m ^ 3)
    (select_local_pick_structure : v (1 / yb) ≤ m ^ 3) :
    ∃ α β, v α ≤ m ^ 2 ∧ v β ≤ m ^ 3 ∧ α * xa + β * def_delta_applied_term = 1 ∧ α * weighted_assignment_eval + β * yb = 1 ∧
      (xa = weighted_assignment_eval → def_delta_applied_term = yb → α + β * ((12 * xa ^ 2 - g₂) / (2 * def_delta_applied_term)) = 0) := by
  obtain ⟨sum_derivations_apply_distributes, s_eq_ratio⟩ : ∃ s, s = xa / def_delta_applied_term := ⟨_, rfl⟩
  obtain ⟨eval_sum_poly, eval_sum_poly_eq⟩ : ∃ s, s = weighted_assignment_eval / yb := ⟨_, rfl⟩
  obtain ⟨twisted_action_on_triple, h_twisted_eq⟩ : ∃ u, u = 1 / def_delta_applied_term := ⟨_, rfl⟩
  obtain ⟨ub, u_eq_inv⟩ : ∃ u, u = 1 / yb := ⟨_, rfl⟩
  rw [← s_eq_ratio] at hsa
  rw [← eval_sum_poly_eq] at quadratic_form_bound_by_rank
  rw [← h_twisted_eq] at hua
  rw [← u_eq_inv] at select_local_pick_structure
  obtain ⟨hD, hN⟩ := valuation_bound_elliptic_expression v h2 hg₂ hg₃ hm hsa quadratic_form_bound_by_rank hua select_local_pick_structure
  obtain ⟨D, h_disc_eq⟩ : ∃ D, D = 1 + g₂ * eval_sum_poly * (twisted_action_on_triple + ub) + g₃ * (twisted_action_on_triple ^ 2 + twisted_action_on_triple * ub + ub ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨N, h_n_def⟩ : ∃ N, N = 4 * (sum_derivations_apply_distributes ^ 2 + sum_derivations_apply_distributes * eval_sum_poly + eval_sum_poly ^ 2) - g₂ * twisted_action_on_triple ^ 2 := ⟨_, rfl⟩
  rw [← h_disc_eq] at hD
  rw [← h_n_def] at hN
  have h_pow_le_pow_8 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hD0 : D ≠ 0 := fun h => by rw [h, map_zero] at hD; exact zero_ne_one hD
  have h_derivative_alpha : N / D * D = N := div_mul_cancel₀ N hD0
  have h_cubic_eq : twisted_action_on_triple = 4 * sum_derivations_apply_distributes ^ 3 - g₂ * sum_derivations_apply_distributes * twisted_action_on_triple ^ 2 - g₃ * twisted_action_on_triple ^ 3 := by
    subst s_eq_ratio h_twisted_eq
    field_simp
    linear_combination hca
  have hsub : ub = 4 * eval_sum_poly ^ 3 - g₂ * eval_sum_poly * ub ^ 2 - g₃ * ub ^ 3 := by
    subst eval_sum_poly_eq u_eq_inv
    field_simp
    linear_combination hcb
  have h_main_intro : (N / D * (sum_derivations_apply_distributes - eval_sum_poly) - (twisted_action_on_triple - ub)) * D = 0 := by
    rw [h_disc_eq, h_n_def] at h_derivative_alpha ⊢
    linear_combination (sum_derivations_apply_distributes - eval_sum_poly) * h_derivative_alpha - h_cubic_eq + hsub
  have hla : N / D * xa + (twisted_action_on_triple - N / D * sum_derivations_apply_distributes) * def_delta_applied_term = 1 := by
    subst s_eq_ratio h_twisted_eq
    field_simp
    ring
  refine ⟨N / D, twisted_action_on_triple - N / D * sum_derivations_apply_distributes, ?_, ?_, hla, ?_, ?_⟩
  · rw [map_div₀, hD, div_one]; exact hN
  · refine v.map_sub_le hua ?_
    rw [map_mul, map_div₀, hD, div_one]
    exact (mul_le_mul' hN hsa).trans_eq (by ring)
  · have hc := (mul_eq_zero.1 h_main_intro).resolve_right hD0
    have h_eventually_ne : ub = N / D * eval_sum_poly + (twisted_action_on_triple - N / D * sum_derivations_apply_distributes) := by linear_combination hc
    rw [eval_sum_poly_eq, u_eq_inv] at h_eventually_ne
    calc N / D * weighted_assignment_eval + (twisted_action_on_triple - N / D * sum_derivations_apply_distributes) * yb = (N / D * (weighted_assignment_eval / yb) + (twisted_action_on_triple - N / D * sum_derivations_apply_distributes)) * yb := by
          field_simp
      _ = 1 := by rw [← h_eventually_ne]; field_simp
  · intro hx hy
    subst hx hy
    have e1 : (N / D + (twisted_action_on_triple - N / D * sum_derivations_apply_distributes) * ((12 * xa ^ 2 - g₂) / (2 * def_delta_applied_term))) * D =
        N * (1 - sum_derivations_apply_distributes * ((12 * xa ^ 2 - g₂) / (2 * def_delta_applied_term))) +
          D * twisted_action_on_triple * ((12 * xa ^ 2 - g₂) / (2 * def_delta_applied_term)) := by
      linear_combination (1 - sum_derivations_apply_distributes * ((12 * xa ^ 2 - g₂) / (2 * def_delta_applied_term))) * h_derivative_alpha
    have e2 : N * (1 - sum_derivations_apply_distributes * ((12 * xa ^ 2 - g₂) / (2 * def_delta_applied_term))) +
        D * twisted_action_on_triple * ((12 * xa ^ 2 - g₂) / (2 * def_delta_applied_term)) = 0 := by
      subst h_n_def h_disc_eq s_eq_ratio eval_sum_poly_eq h_twisted_eq u_eq_inv
      field_simp
      linear_combination (36 * xa ^ 2 - 3 * g₂) * hca
    rw [e2] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD0

theorem elliptic_curve_addition_law.valuation_addition_formula_subadditivity (h : elliptic_curve_addition_law N g₂ g₃ X Y) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a b : A} (ha : a ∉ N) (hb : b ∉ N) (hab : a + b ∉ N)
    (h_analytic_at_2 : 1 < v (X a)) (h_witness_72 : 1 < v (X b)) :
    1 < v (X (a + b)) ∧ v (X (a + b) / Y (a + b) - X a / Y a - X b / Y b) <
      max (v (X a / Y a)) (v (X b / Y b)) := by
  have hca := h.to_multilinear_map a ha
  have hcb := h.to_multilinear_map b hb
  obtain ⟨hya, ratio_bound, h_iterate_bound_13, hua⟩ := valuation_ratio_bound_elliptic v h2 hg₂ hg₃ hca h_analytic_at_2
  obtain ⟨hyb, h_eval_sum_ne_zero, h_valuation_third, select_local_pick_structure⟩ := valuation_ratio_bound_elliptic v h2 hg₂ hg₃ hcb h_witness_72
  have hm0 : 0 < max (v (X a / Y a)) (v (X b / Y b)) := lt_max_of_lt_left ratio_bound
  have hm1 : max (v (X a / Y a)) (v (X b / Y b)) < 1 := max_lt h_iterate_bound_13 h_valuation_third
  have hsa := le_max_left (v (X a / Y a)) (v (X b / Y b))
  have quadratic_form_bound_by_rank := le_max_right (v (X a / Y a)) (v (X b / Y b))
  have w_prime_exists : v (1 / Y a) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [hua]; exact pow_le_pow_left₀ (by positivity) hsa 3
  have h_eventually_ne : v (1 / Y b) ≤ (max (v (X a / Y a)) (v (X b / Y b))) ^ 3 := by
    rw [select_local_pick_structure]; exact pow_le_pow_left₀ (by positivity) quadratic_form_bound_by_rank 3
  obtain ⟨α, β, hα, hβ, hla, hlb, htan⟩ :=
    existence_of_valuation_coefficients v h2 hg₂ hg₃ hm1 hya hyb hca hcb hsa quadratic_form_bound_by_rank w_prime_exists h_eventually_ne
  have h_pow_le_pow_8 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, nu, h_decomp_10, h_kappa_prop, h_pow_le_pow_three, hq, hx3, hαβ, h_degree_varpi_bound⟩ : ∃ lam nu, Y a = lam * X a + nu ∧
      Y b = lam * X b + nu ∧ Y (a + b) = -(lam * X (a + b) + nu) ∧
      4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) - (g₂ + 2 * lam * nu) = 0 ∧
      X (a + b) = lam ^ 2 / 4 - X a - X b ∧ α + β * lam = 0 ∧ β * nu = 1 := by
    by_cases hx : X a = X b
    · have hN := (h.fibre a b ha hb hx).resolve_right hab
      have hy := (h.periodic a b hN).2
      have h_idempotent_6 : a + a ∉ N := fun h' => hab (by
        have := N.sub_mem h' hN
        rwa [show a + a - (a - b) = a + b by abel] at this)
      obtain ⟨three_x_le_j, h_periodic_3⟩ := h.periodic (a + b) (a + a)
        (by rw [show a + b - (a + a) = -(a - b) by abel]; exact N.neg_mem hN)
      obtain ⟨hdx, hdy⟩ := h.double a ha h_idempotent_6
      have h_tangent_bound := htan hx hy
      refine ⟨(12 * X a ^ 2 - g₂) / (2 * Y a), Y a - (12 * X a ^ 2 - g₂) / (2 * Y a) * X a, by ring,
        by rw [← hy, ← hx]; ring, by rw [h_periodic_3, hdy, three_x_le_j]; ring, ?_,
        by rw [three_x_le_j, hdx, ← hx]; ring, h_tangent_bound, ?_⟩
      · rw [← hx]
        field_simp
        ring
      · linear_combination hla - X a * h_tangent_bound
    · obtain ⟨three_x_le_j, h_periodic_3⟩ := h.add a b ha hb hab hx
      have hxx : X a - X b ≠ 0 := sub_ne_zero.2 hx
      obtain ⟨lam, h_lam_def⟩ : ∃ l, l = (Y a - Y b) / (X a - X b) := ⟨_, rfl⟩
      rw [← h_lam_def] at three_x_le_j h_periodic_3
      have is_homogeneous_4 : lam * (X a - X b) = Y a - Y b := by rw [h_lam_def]; field_simp
      have h_kappa_prop : Y b = lam * X b + (Y a - lam * X a) := by linear_combination is_homogeneous_4
      have hαβ : α + β * lam = 0 := by
        have : (α + β * lam) * (X a - X b) = 0 := by
          linear_combination hla - hlb + β * h_kappa_prop
        exact (mul_eq_zero.1 this).resolve_right hxx
      refine ⟨lam, Y a - lam * X a, by ring, h_kappa_prop, by rw [h_periodic_3]; ring, ?_, three_x_le_j, hαβ,
        by linear_combination hla - X a * hαβ⟩
      have : (4 * (X a ^ 2 + X a * X b + X b ^ 2) - lam ^ 2 * (X a + X b) -
          (g₂ + 2 * lam * (Y a - lam * X a))) * (X a - X b) = 0 := by
        linear_combination (-1) * hca + hcb + ((lam * (X a - X b) - (Y a - Y b)) - 2 * Y b) * is_homogeneous_4
      exact (mul_eq_zero.1 this).resolve_right hxx
  exact valuation_isogeny_ratio_bound v h2 hg₂ hg₃ hm0 hm1 hα hβ hya hyb hca (h.to_multilinear_map _ hab) h_decomp_10 h_kappa_prop h_pow_le_pow_three hq hx3
    hαβ h_degree_varpi_bound

end valuation_height_bounds_4.entropy_structure
