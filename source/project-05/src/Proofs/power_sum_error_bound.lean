module
public import Proofs.resultant_bezout_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

private lemma sum_power_bound_computable_height_bound_parameters {s : Finset ℕ} {Z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hs : s.card ≤ Z)
    (evaluation_property : ∀ d ∈ s, d ≤ Z) : ∑ d ∈ s, (d : ℝ) ^ ε ≤ (Z : ℝ) ^ (1 + ε) := by
  calc ∑ d ∈ s, (d : ℝ) ^ ε ≤ s.card • (Z : ℝ) ^ ε :=
        Finset.sum_le_card_nsmul _ _ _ fun d hd =>
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast evaluation_property d hd) hε
    _ ≤ (Z : ℝ) * (Z : ℝ) ^ ε := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = (Z : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add' (Nat.cast_nonneg _) (by linarith), Real.rpow_one]

private lemma floor_power_neg_exponent_bound {X : ℝ} (hX : 1 ≤ X) {z : ℝ} (hz : z ≤ 0) :
    (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ 2 ^ (-z) * X ^ (z / 4) := by
  have analytic_approx : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have h_r_bound_le_qy : (1 : ℝ) ≤ ⌊X ^ (1 / 4 : ℝ)⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using analytic_approx)
  have hlt := Nat.lt_floor_add_one (X ^ (1 / 4 : ℝ))
  calc (⌊X ^ (1 / 4 : ℝ)⌋₊ : ℝ) ^ z ≤ (X ^ (1 / 4 : ℝ) / 2) ^ z :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hz
    _ = 2 ^ (-z) * X ^ (z / 4) := by
        rw [Real.div_rpow (by linarith) (by norm_num), ← Real.rpow_mul (by linarith),
          Real.rpow_neg (by norm_num), show 1 / 4 * z = z / 4 by ring, div_eq_mul_inv, mul_comm]

private lemma mul_real_power_inequality {X a b : ℝ} (hX : 1 ≤ X) (h : 1 + a ≤ b) : X * X ^ a ≤ X ^ b := by
  calc X * X ^ a = X ^ (1 + a) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX h

theorem composite_main_theorem : ∀ (hT : moebius_sum_bounds) (hL : kth_power_divisor_count_bound) (hS : moebius_function_bounds)
    (hP : approximation_error_bound_squarefree_value_density_3) (hK : separable_poly_squarefree_bound) (hV : evaluation_power_bounds_2) (hD : euler_product_approximation)
    (hW : tail_sum_bound_computable_height_bound_parameters), composite_approximation_error_bound_computable_height_bound_parameters := by
  intro hT hL hS hP hR hV hD hW f H k N Cb hf hr hH hk hN ht_result X
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (N : ℝ) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 100 := ⟨_, rfl⟩
  have n_def_eq : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have h_cc_nonzero : 0 < η := by rw [hη]; positivity
  have eta_le_one_2 : η ≤ 1 / 8 := by rw [hη]; exact one_div_le_one_div_of_le (by norm_num) n_def_eq
  have hε0 : 0 < ε := by rw [hε]; norm_num
  have h_t_eq_2 : 1 / ((100 : ℕ) : ℝ) = ε := by rw [hε]; norm_num
  obtain ⟨K, h_k_def_2⟩ : ∃ K : ℝ, K = ((factorial_power_bound_to_k f.natDegree H k * tower_bound_computable_height_bound_parameters f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨K₂, h_k_two_bound⟩ : ∃ K₂ : ℝ, K₂ = ((factorial_power_bound_to_k f.natDegree H 2 * tower_bound_computable_height_bound_parameters f.natDegree 100 : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨A, ha_def_2⟩ : ∃ A : ℝ, A = (tower_times_linear f.natDegree H N : ℝ) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := h_k_def_2 ▸ Nat.cast_nonneg _
  have h_k2_nonneg : 0 ≤ K₂ := h_k_two_bound ▸ Nat.cast_nonneg _
  have h_poly_coeff_nonneg : 0 ≤ A := ha_def_2 ▸ Nat.cast_nonneg _
  have hK : ∀ d : ℕ, Squarefree d → (count_roots_mod_n f (d ^ k) : ℝ) ≤ K * (d : ℝ) ^ ε := by
    rw [h_k_def_2, hε]
    exact hR f H k hf hr hH (by omega)
  have hK₂ : ∀ d : ℕ, Squarefree d → (count_roots_mod_n f (d ^ 2) : ℝ) ≤ K₂ * (d : ℝ) ^ ε := by
    rw [h_k_two_bound, hε]
    exact hR f H 2 hf hr hH (by norm_num)
  have hC' : ∀ Y : ℕ, 1 ≤ Y → |dirichlet_series_root_count f k - ∑ d ∈ Finset.Icc 1 Y,
      (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k| ≤ 2 * K * (Y : ℝ) ^ (1 + ε - k) := by
    rw [h_k_def_2, ← h_t_eq_2]
    exact hD f k _ 100 hk (by norm_num) fun d hd => by rw [h_t_eq_2, ← h_k_def_2]; exact hK d hd
  have solution_bundle_eq : ∀ Y Z : ℕ, 1 ≤ Y →
      ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-(2 - ε)) ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := by
    simpa only [Nat.cast_ofNat] using hW 2 (2 - ε) (by norm_num) (by rw [hε]; norm_num)
  have hA : ∀ m : ℕ, 1 ≤ m → m ≤ X → f.eval ((m : ℕ) : ℤ) ≠ 0 →
      (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤ A * (X : ℝ) ^ (η / 4) := by
    intro m hm h_dvd_count h0
    rw [ha_def_2, show η / 4 = 1 / (4 * (N : ℝ)) by rw [hη]; ring]
    exact hV f H N hr (by omega) hH m X hm h_dvd_count h0
  have hCB : ∀ X : ℕ, (count_small_prime_square_divisors f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - η) := by
    rw [hη]
    exact ht_result
  have exp_nilpotent_intertiner : (1 : ℝ) - 1 / ((2 * N : ℕ) : ℝ) = 1 - η / 2 := by
    rw [hη]
    push_cast
    ring
  rw [exp_nilpotent_intertiner]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 ^ (-(ε - 1)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have norm_inv_two_complex_le_one : c ≤ 2 := by
    rw [hc]
    calc (2 : ℝ) ^ (-(ε - 1)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hε]; norm_num)
      _ = 2 := Real.rpow_one 2
  obtain ⟨supported_by_K_only, supported_by_k⟩ : ∃ supported_by_K_only : ℝ, supported_by_K_only = (Cb : ℝ) + K₂ * 2 * c + K₂ := ⟨_, rfl⟩
  have h_sum_bound_8 : (f.natDegree : ℝ) + A * supported_by_K_only + K + 2 * K * c ≤ (composite_bound_computable_height_bound_parameters f.natDegree H k N Cb : ℝ) := by
    have e : (composite_bound_computable_height_bound_parameters f.natDegree H k N Cb : ℝ) = f.natDegree + A * (Cb + 5 * K₂) + 5 * K := by
      rw [ha_def_2, h_k_def_2, h_k_two_bound]
      unfold composite_bound_computable_height_bound_parameters
      push_cast
      ring
    have h1 : A * supported_by_K_only ≤ A * (Cb + 5 * K₂) := mul_le_mul_of_nonneg_left (by rw [supported_by_k]; nlinarith) h_poly_coeff_nonneg
    rw [e]
    nlinarith
  clear h_k_def_2 h_k_two_bound ha_def_2 hR hV hD hW ht_result
  have hXe : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h_sum_bound_8 hXe)
  clear h_sum_bound_8
  rcases Nat.eq_zero_or_pos X with rfl | hX1
  · have h0 : (0 : ℝ) ^ (1 - η / 2) = 0 := Real.zero_rpow (by linarith)
    simp [count_kfree_evals, h0]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hr
  have transfer_prop_a : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have bound_monotone_exponent : ∀ a b : ℝ, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  set Y : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have h_cone_fibration : (Y : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have h_r_bound_le_qy : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have h_one_le_y : (1 : ℝ) ≤ Y := by exact_mod_cast h_r_bound_le_qy
  have h_y_bound_2 : (Y : ℝ) ^ (ε - 1) ≤ c * (X : ℝ) ^ ((ε - 1) / 4) := by
    rw [hc]
    exact floor_power_neg_exponent_bound hx1 (by linarith)
  have h_dot_product_pos : (Y : ℝ) ^ (1 + ε) ≤ (X : ℝ) ^ (1 / 4 * (1 + ε)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) h_cone_fibration (by linarith)
  set S₁ := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_divisibility_in_range f (d ^ k) X
  set P := ∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k
  have hsplit : |(count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X| ≤
      |(count_kfree_evals f k X : ℝ) - S₁| + |S₁ - X * P| + X * |dirichlet_series_root_count f k - P| := by
    have e : (count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X =
        ((count_kfree_evals f k X : ℝ) - S₁) + (S₁ - X * P) + (X : ℝ) * (P - dirichlet_series_root_count f k) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X), abs_sub_comm P]
  have h1 := hT f k Y X (by omega) rational_in_zmultiples_implies_zero
  have h2 := hS f k Y X (by omega)
  have h3 := hC' Y h_r_bound_le_qy
  have h4 := hL f k Y X hk h_r_bound_le_qy
  have house_zero_eq_zero_house_function_and_theta_polynomials : (Y : ℝ) * f.natDegree ≤ f.natDegree * (X : ℝ) ^ (1 - η / 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h_cone_fibration.trans (bound_monotone_exponent _ _ (by linarith))) (Nat.cast_nonneg _)
  have lin_diff_eq : ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (count_roots_mod_n f (d ^ k) : ℝ) ≤ K * (X : ℝ) ^ (1 - η / 2) := by
    calc ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (count_roots_mod_n f (d ^ k) : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 Y with Squarefree d, K * (d : ℝ) ^ ε :=
          Finset.sum_le_sum fun d hd => hK d (Finset.mem_filter.mp hd).2
      _ = K * ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (d : ℝ) ^ ε := by rw [Finset.mul_sum]
      _ ≤ K * (Y : ℝ) ^ (1 + ε) := by
          refine mul_le_mul_of_nonneg_left (sum_power_bound_computable_height_bound_parameters hε0.le ?_ fun d hd => ?_) hK0
          · exact (Finset.card_filter_le _ _).trans (by simp)
          · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      _ ≤ K * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (h_dot_product_pos.trans (bound_monotone_exponent _ _ (by linarith))) hK0
  have htail : (X : ℝ) * |dirichlet_series_root_count f k - P| ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) := by
    have reindexed_eq : (Y : ℝ) ^ (1 + ε - k) ≤ (Y : ℝ) ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le h_one_le_y (by linarith)
    calc (X : ℝ) * |dirichlet_series_root_count f k - P| ≤ X * (2 * K * (c * (X : ℝ) ^ ((ε - 1) / 4))) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hx0.le
          exact mul_le_mul_of_nonneg_left (reindexed_eq.trans h_y_bound_2) (by positivity)
      _ = 2 * K * c * (X * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ 2 * K * c * (X : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left (mul_real_power_inequality hx1 (by linarith)) (by positivity)
  have log_height_division_bound : ∀ e ∈ {e ∈ Finset.Ioc Y (Y * Nat.sqrt X) | Squarefree e},
      (count_divisibility_in_range f (e ^ 2) X : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) + K₂ * (e : ℝ) ^ ε := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_Ioc] at he
    have he0 : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have hρ := hK₂ e he.2
    have hpc := (abs_le.mp (hP f (e ^ 2) X (Nat.one_le_pow _ _ (by omega)))).2
    have hq : (X : ℝ) * count_roots_mod_n f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
      calc (X : ℝ) * count_roots_mod_n f (e ^ 2) / ((e ^ 2 : ℕ) : ℝ) ≤ X * (K₂ * (e : ℝ) ^ ε) / ((e ^ 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = X * K₂ * ((e : ℝ) ^ ε / (e : ℝ) ^ 2) := by push_cast; ring
        _ = X * K₂ * (e : ℝ) ^ (-(2 - ε)) := by
            rw [show -(2 - ε) = ε - 2 by ring, Real.rpow_sub he0, Real.rpow_two]
    linarith
  have hypothesis_15 : ((Y * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_eq_rpow _).le
    calc ((Y * Nat.sqrt X : ℕ) : ℝ) = Y * (Nat.sqrt X : ℝ) := by push_cast; ring
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul h_cone_fibration hs (by positivity) (by positivity)
      _ = (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have spectrum_map_composition_2 : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
    calc _ ≤ ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), (e : ℝ) ^ (-(2 - ε)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 2 * (Y : ℝ) ^ (1 - (2 - ε)) := solution_bundle_eq Y _ h_r_bound_le_qy
      _ ≤ 2 * (c * (X : ℝ) ^ ((ε - 1) / 4)) := by
          rw [show 1 - (2 - ε) = ε - 1 by ring]
          exact mul_le_mul_of_nonneg_left h_y_bound_2 (by norm_num)
  have zmod_two_2 : ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      (X : ℝ) ^ (3 / 4 * (1 + ε)) := by
    refine (sum_power_bound_computable_height_bound_parameters (Z := Y * Nat.sqrt X) hε0.le ?_ fun e he => ?_).trans ?_
    · exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).2
    · rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow (by positivity) hypothesis_15 (by linarith)
  have theorem_aux := Finset.sum_le_sum log_height_division_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at theorem_aux
  have hb : (count_small_prime_square_divisors f X : ℝ) ≤ Cb * (X : ℝ) ^ (1 - 3 * η / 4) :=
    (hCB X).trans (mul_le_mul_of_nonneg_left (bound_monotone_exponent _ _ (by linarith)) (Nat.cast_nonneg _))
  have hA1 : (X : ℝ) * K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ (-(2 - ε)) ≤
      K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) := by
    calc _ ≤ (X : ℝ) * K₂ * (2 * (c * (X : ℝ) ^ ((ε - 1) / 4))) :=
          mul_le_mul_of_nonneg_left spectrum_map_composition_2 (by positivity)
      _ = K₂ * 2 * c * ((X : ℝ) * (X : ℝ) ^ ((ε - 1) / 4)) := by ring
      _ ≤ K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) :=
          mul_le_mul_of_nonneg_left (mul_real_power_inequality hx1 (by linarith)) (by positivity)
  have hA2 : K₂ * ∑ e ∈ Finset.Ioc Y (Y * Nat.sqrt X) with Squarefree e, (e : ℝ) ^ ε ≤
      K₂ * (X : ℝ) ^ (1 - 3 * η / 4) :=
    mul_le_mul_of_nonneg_left (zmod_two_2.trans (bound_monotone_exponent _ _ (by linarith))) h_k2_nonneg
  open scoped Classical in
  set s := {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
    ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} with hs
  have h_a4_ne_zero := (Nat.cast_le (α := ℝ)).mpr h4
  push_cast at h_a4_ne_zero
  have hcard : (s.card : ℝ) ≤ supported_by_K_only * (X : ℝ) ^ (1 - 3 * η / 4) := by
    have e : supported_by_K_only * (X : ℝ) ^ (1 - 3 * η / 4) = Cb * (X : ℝ) ^ (1 - 3 * η / 4) +
        K₂ * 2 * c * (X : ℝ) ^ (1 - 3 * η / 4) + K₂ * (X : ℝ) ^ (1 - 3 * η / 4) := by rw [supported_by_k]; ring
    linarith
  have h_weight_bound : ∑ m ∈ s, (2 : ℝ) ^ (f.eval ((m : ℕ) : ℤ)).natAbs.primeFactors.card ≤
      A * supported_by_K_only * (X : ℝ) ^ (1 - η / 2) := by
    calc _ ≤ s.card • (A * (X : ℝ) ^ (η / 4)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
          rw [hs, Finset.mem_filter, Finset.mem_Icc] at hm
          exact hA m hm.1.1 hm.1.2 hm.2.1
      _ = s.card * (A * (X : ℝ) ^ (η / 4)) := nsmul_eq_mul _ _
      _ ≤ supported_by_K_only * (X : ℝ) ^ (1 - 3 * η / 4) * (A * (X : ℝ) ^ (η / 4)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * supported_by_K_only * (X : ℝ) ^ (1 - η / 2) := by
          rw [show (1 : ℝ) - η / 2 = (1 - 3 * η / 4) + η / 4 by ring, Real.rpow_add hx0]
          ring
  have e : ((f.natDegree : ℝ) + A * supported_by_K_only + K + 2 * K * c) * (X : ℝ) ^ (1 - η / 2) =
      f.natDegree * (X : ℝ) ^ (1 - η / 2) + A * supported_by_K_only * (X : ℝ) ^ (1 - η / 2) + K * (X : ℝ) ^ (1 - η / 2) +
        2 * K * c * (X : ℝ) ^ (1 - η / 2) := by ring
  linarith

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
