import Proofs.sieve_step_density
import Proofs.adic_distance_bound
import Proofs.distance_approx_bound_transfer

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.density_approximation_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space multivariate_polynomial_homogeneous.lattice_approximation

def main_density_proposition : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ}
        (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    structure_main_hypotheses_multivariate_polynomial_homogeneous S b J t → growth_conditions n b C S.degree_bound_formula_smooth_frame_approximation_height_bounds J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.finite_step_range_condition y →
        divisibility_pair S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.valid_params_structure s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.height_bound_expression_translation_point_helpers S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.extract_z_component s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      divisibility_pair S (linear_combination_update_multivariate_polynomial_homogeneous Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.extract_z_component s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5)

private lemma real_pow_half_split {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul left_kernel_of_one_minus_eps]
  ring_nf

private lemma polynomial_bound_u30 {k D c P L u : ℝ} (hu : 20 ≤ u) (transition_matrix_existence : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (l_pos : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma sum_bound_u40 {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 30 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma ratio_bound {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma inverse_fifth_root_bound {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (is_homogeneous_2 : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have transition_matrix_existence : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ transition_matrix_existence]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq is_homogeneous_2]
  linarith

theorem main_density_proposition_placeholder : main_density_proposition := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs height_one_spectrum_of_maximal
  obtain ⟨transition_matrix_existence, theorem_implies⟩ := hk
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith [hB.j_lower_bound_2]
  have t_lower_bound_2 : (20 : ℝ) ≤ t := by linarith [hB.growth_bound.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg j_squared_eq_neg_one _
  have house_pow_le_pow_house (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := real_pow_half_split j_squared_eq_neg_one j
  have h_support_ne_univ : J = u ^ 20 := by rw [← house_pow_le_pow_house]; norm_num
  have h_det_norm_lower_bound : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← h_support_ne_univ]; exact hB.h_growth_bound_4
  have product_valuation_bound_relation_valuation_construction : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h_det_norm_lower_bound
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ height_eq_one_when_in_ring (by linarith [hB.b_lower_bound])
      _ ≤ (u ^ 2) ^ 10 := h_det_norm_lower_bound
      _ = u ^ 20 := by ring
  have h_norm_sq_nonneg (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ height_eq_one_when_in_ring hj).trans htu
  have u_lower_bound : (20 : ℝ) ≤ u := by linarith [h_norm_sq_nonneg 1 le_add_self, pow_one t]
  have left_kernel_of_one_minus_eps : u ≤ J := by rw [h_support_ne_univ]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := theorem_implies.trans (h_norm_sq_nonneg 9 (by norm_num))
  have h_h_le_u : (H : ℝ) ≤ u := hH.trans (h_norm_sq_nonneg 10 (by norm_num))
  have h_ceil_bound_4 : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ height_eq_one_when_in_ring (by omega)
    _ ≤ u ^ 2 := product_valuation_bound_relation_valuation_construction
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← house_pow_le_pow_house]; norm_num
  have hts' : ht s ≤ u ^ 30 := h32 ▸ height_one_spectrum_of_maximal
  have h_sum_bound_5 : F.height_bound_expression_translation_point_helpers S ≤ u ^ 30 := by
    refine polynomial_bound_u30 u_lower_bound (by positivity) hku ?_ (hN.degree_bound_formula_smooth_frame_approximation_height_bounds.trans (h_norm_sq_nonneg 2 (by norm_num)))
      (by positivity) h_ceil_bound_4 (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← house_pow_le_pow_house]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ h_sum_bound_5, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [h_support_ne_univ]; ring]
    exact (filter_preserves_height_and_degree_density_approximation_sieve_3 F S s hy hs).2.2.2.trans (sum_bound_u40 u_lower_bound h_sum_bound_5 (by positivity) h_ceil_bound_4 hts')
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← house_pow_le_pow_house]; norm_num]
    exact_mod_cast h_ceil_bound_4
  have h_above_cond : u ^ 200 ≤ S.s_bound :=
      by rw [show u ^ 200 = J ^ 10 by rw [h_support_ne_univ]; ring]; exact hN.s_bound
  have h_pow_bound_7 : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.s_bound ∧ 2 * H < S.s_bound := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.s_bound by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.s_bound by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_support_ne_univ, inv_pow, ← pow_mul]
  refine monotone_in_error_params_proof S _ _ _ _ _ _ _ _ _
    (sieve_step_proved F S s a e p m _ hn hαγ hL hy hR hI transition_matrix_existence hp hs hT).1 ?_ le_rfl ?_
  ·
    refine inverse_fifth_root_bound (Nat.one_le_cast.mpr transition_matrix_existence) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.expr_d_parameterized_by_k_and_s k _ (hku.trans left_kernel_of_one_minus_eps) (by positivity)
        (ha.trans ((h_norm_sq_nonneg 3 (by norm_num)).trans left_kernel_of_one_minus_eps))).2
      have top_val_eq := (difference_bounded_proof n S.κ _ _ S.kappa_nonneg hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.sqrt_three_tau_power_plus_tau_h
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg quadratic_form_real_part_nonnegativity (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [h_support_ne_univ]; ring]
    linarith [ratio_bound u_lower_bound hku (by positivity) h_ceil_bound_4 h_sum_bound_5 hη]

end multivariate_polynomial_homogeneous.density_approximation_sieve
