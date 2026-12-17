import Proofs.lattice_complexity_bound
import Proofs.sieve_data_framework

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.implication_chain_framework.polynomial_function_family.energy_bound_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m bounded_height_framework.E.implication_chain_framework

theorem power_split_real_exponent {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul left_kernel_of_one_minus_eps]; congr 1; ring

theorem monotone_energy_energy {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (S : chain_threshold_structure d n)
    {Z : σ → integer_valued_function} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : multiplicative_homomorphism_structure S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : multiplicative_homomorphism_structure S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP theta_in_nonunits E hE => (hq P hP theta_in_nonunits E hE).trans he⟩

theorem index_type_constructor {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : theta_structure_torus_fourier_theta_series Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ} (S : chain_threshold_structure d n) (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : automorphic_data_axioms S b J t) (hB : growth_param_conditions n b C S.c₀ J t) (h_log_height_nonneg_3 : 0 ≤ X) (fderiv_input : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (transition_matrix_existence : 0 < k) (k_le_x_pow_nine : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (height_one_spectrum_of_maximal : ht s ≤ J ^ (3 / 2 : ℝ))
    (top_val_eq : lift_sum_formula n S.κ (fun j => a (α, j)) - lift_sum_formula n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.box_sum_over_finite_set s) ≤ F.step_integral S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      multiplicative_homomorphism_structure S (unit_from_truncation Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k + √(2 * (lift_sum_formula n S.κ (fun j => a (α, j)) - lift_sum_formula n S.κ (fun j => a (γ, j))
          + S.threshold_function k (∑ x, (a x : ℝ))) / k)) (p - π') (m + 4 * (k * ρ) * F.step_integral S / S.η + 2 * (k + 1) * T)) :
    F.step_integral S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.box_sum_over_finite_set s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      multiplicative_homomorphism_structure S (unit_from_truncation Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.box_sum_over_finite_set s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5) := by
  have h_j_ge_twenty : (20 : ℝ) ≤ J := hB.U36_one_plus_U_bound
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := by linarith
  have t_lower_bound_4 : (20 : ℝ) ≤ t := by
    have h1 := hB.t_lower_bound.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have main_hypothesis_bundle_instance : (1 : ℝ) ≤ t := by linarith
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with h_u_exists_2
  have hu0 : 0 ≤ u := Real.rpow_nonneg j_squared_eq_neg_one _
  have house_pow_le_pow_house : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => power_split_real_exponent j_squared_eq_neg_one j
  have h_support_ne_univ : J = u ^ 20 := by rw [← house_pow_le_pow_house 20]; norm_num
  have root_decomposition_last : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← house_pow_le_pow_house 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← house_pow_le_pow_house 30]; norm_num
  have h_j_pow_eq_u_sq : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← house_pow_le_pow_house 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [h_support_ne_univ]; ring
  have h_pow_ineq_4 : J ^ 5 = u ^ 100 := by rw [h_support_ne_univ]; ring
  have h_j_pow_eq_u_pow : J ^ 10 = u ^ 200 := by rw [h_support_ne_univ]; ring
  have h_det_norm_lower_bound : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← h_support_ne_univ]; exact hB.growth_bound_ineq
  have product_valuation_bound_relation_valuation_construction : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := h_det_norm_lower_bound
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.b_lower_bound
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ main_hypothesis_bundle_instance (by omega)
        _ ≤ u ^ 20 := h_det_norm_lower_bound
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have h_norm_sq_nonneg : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ main_hypothesis_bundle_instance hj).trans htu
  have u_lower_bound : (20 : ℝ) ≤ u := by
    have := h_norm_sq_nonneg 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_u_le_pow13 : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have h_pow_bound_27 : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ h_log_height_nonneg_3 fderiv_input j
  have h_zero_ne_k : (0 : ℝ) ≤ k := k.cast_nonneg
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have h_alg_indep_apply : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := k_le_x_pow_nine.trans ((h_pow_bound_27 9).trans (h_norm_sq_nonneg 9 (by norm_num)))
  have h_h_le_u : (H : ℝ) ≤ u := hH.trans ((h_pow_bound_27 10).trans (h_norm_sq_nonneg 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((h_pow_bound_27 3).trans (h_norm_sq_nonneg 3 (by norm_num)))
  have h_ceil_bound_5 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (k_le_x_pow_nine.trans (h_pow_bound_27 9)) (hρ.trans (h_pow_bound_27 (b + 16))) h_delta_bound_3 (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ main_hypothesis_bundle_instance (by omega)
      _ ≤ u ^ 2 := product_valuation_bound_relation_valuation_construction
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have h_rank_nonneg : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) h_rank_nonneg)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤ u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact h_norm_sq_nonneg 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have h_degree_eq_4 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans root_decomposition_last.le) h_zero_ne_k
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have h_weighted_bound_2 : F.step_integral S ≤ u ^ 30 := by
    unfold theta_structure_torus_fourier_theta_series.step_integral
    have a1 := h_u_le_pow13 26 29 (by norm_num)
    have a2 := h_u_le_pow13 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_sum_bound_12 : F.step_integral S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ h_weighted_bound_2
  have hts' : ht s ≤ u ^ 30 := h32 ▸ height_one_spectrum_of_maximal
  have last_component_5 : d.D (F.box_sum_over_finite_set s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 := mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := h_u_le_pow13 30 39 (by norm_num)
    have a2 := h_u_le_pow13 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have k_rho_bound : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [h_j_pow_eq_u_sq]; push_cast; exact h_ceil_bound_5
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right u_lower_bound hu0
    have h2 := h_u_le_pow13 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have pm_intertwining : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← h_j_pow_eq_u_pow]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨h_sum_bound_12, last_component_5, k_rho_bound, monotone_energy_energy S hR ?_ ?_⟩
  ·
    have h_k_pos : (0 : ℝ) < k := Nat.cast_pos.mpr transition_matrix_existence
    have from_membership : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr transition_matrix_existence
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_support_ne_univ, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := h_u_le_pow13 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ h_k_pos]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, from_membership]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.entropy_bound_function
    obtain ⟨-, hcb⟩ := hN.threshold_function k (∑ x, (a x : ℝ)) (hku.trans (by rw [h_support_ne_univ]; simpa using h_u_le_pow13 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg) (hau.trans (by rw [h_support_ne_univ]; simpa using h_u_le_pow13 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
    have scaled_bound_lower : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg quadratic_form_real_part_nonnegativity hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [t_lower_bound_4]
    have norm_inv_two_complex_le_one : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hκκ'.trans hκ') quadratic_form_real_part_nonnegativity
    have hμ : 2 * (lift_sum_formula n S.κ (fun j => a (α, j)) - lift_sum_formula n S.κ (fun j => a (γ, j)) + S.threshold_function k (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [top_val_eq, hcb, hc1, norm_inv_two_complex_le_one, scaled_bound_lower]
    have hsq : √(2 * (lift_sum_formula n S.κ (fun j => a (α, j)) - lift_sum_formula n S.κ (fun j => a (γ, j))
          + S.threshold_function k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [h_pow_ineq_4]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_support_ne_univ, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.step_integral S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.step_integral S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have nonvanishing_log_representation : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := h_u_le_pow13 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', nonvanishing_log_representation, h_h_le_u]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := h_u_le_pow13 72 99 (by norm_num)
    have a2 := h_u_le_pow13 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [u_lower_bound]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end bounded_height_framework.E.implication_chain_framework.polynomial_function_family.energy_bound_estimates
