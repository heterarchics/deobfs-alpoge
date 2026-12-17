import Proofs.weighted_solution_construction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding

variable [size_parameter_class]


private theorem cubic_lower_bound_sz (k : ℕ) : 100 * k ^ 3 ≤ size_parameter_class.sz k :=
    by have := size_parameter_class.lam_ge_100 k; omega

private theorem partial_sum_bounds (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < tower_double_exp_bound.geometric_term k s j ∧ 0 ≤ tower_double_exp_bound.geometric_term k s (j - 1) ∧ tower_double_exp_bound.geometric_term k s (j
        - 1) ≤ tower_double_exp_bound.geometric_term k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ tower_double_exp_bound.base_weight k s ∧ tower_double_exp_bound.base_weight k s ≤ tower_double_exp_bound.geometric_term k s j * (1 / (12 *
          (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k) := by
    unfold tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates; apply one_div_pos.mpr; nlinarith
  have hr : tower_double_exp_bound.inv_twelve_k_sq k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) :=
      by unfold tower_double_exp_bound.inv_twelve_k_sq; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : tower_double_exp_bound.geometric_term k s j = 1 / (4 * tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - j) := by
    unfold tower_double_exp_bound.geometric_term; rw [if_neg (by omega), hr]
  have hc1 : tower_double_exp_bound.geometric_term k s 1 = 1 / (4 * tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - 1) := by
    unfold tower_double_exp_bound.geometric_term; rw [if_neg (by omega), hr]
  have hcpos : 0 < tower_double_exp_bound.geometric_term k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have h_decay_positive : 0 < tower_double_exp_bound.geometric_term k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have decay_bounds : 0 ≤ tower_double_exp_bound.geometric_term k s (j - 1) ∧ tower_double_exp_bound.geometric_term k s (j - 1) ≤
      tower_double_exp_bound.geometric_term k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : tower_double_exp_bound.geometric_term k s (j - 1) = 1 / (4 * tower_double_exp_bound.k_sq_plus_k_recursive_bound_estimates k) * (1 / (12 * (k :
        ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold tower_double_exp_bound.geometric_term; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : tower_double_exp_bound.geometric_term k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold tower_double_exp_bound.geometric_term; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have h_log_height_bound_2 : tower_double_exp_bound.base_weight k s = tower_double_exp_bound.geometric_term k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 :=
      by
    unfold tower_double_exp_bound.base_weight; rw [← hr]; ring
  have h_decay_le : tower_double_exp_bound.geometric_term k s 1 ≤ tower_double_exp_bound.geometric_term k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, decay_bounds.1, decay_bounds.2, ?_, ?_⟩
  · rw [h_log_height_bound_2]; exact div_nonneg (mul_nonneg h_decay_positive.le hr0.le) (by norm_num)
  · rw [h_log_height_bound_2]
    have := mul_le_mul_of_nonneg_right h_decay_le hr0.le
    linarith

private theorem main_real_inequality_combinatorial_weight_encoding (K R w c e c1 sc_nnreal mu ga a_i_in_sphere_radius_one S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R)
    (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (c1_nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (h_coefficient_nonneg : 0 ≤ sc_nnreal) (h_log_height_bound_2 : sc_nnreal ≤ w / 20) (h_mu_bound_2 : mu ≤ (1 + 2 * K) * sc_nnreal) (h_ga_nonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (h_bound_in_sphere : a_i_in_sphere_radius_one ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * sc_nnreal) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * sc_nnreal ≤ S) :
    c * a_i_in_sphere_radius_one + mu + sc_nnreal + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have h_one_le_pow : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have r_nonneg : 0 < R := by linarith
  have cons_le_sum_pairs : 0 ≤ 1 / R := one_div_nonneg.mpr r_nonneg.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR cons_le_sum_pairs
    have mul_inv_cancel_2 : R * (1 / R) = 1 := mul_one_div_cancel r_nonneg.ne'
    linarith
  have h_kw_nonneg : 0 ≤ K * w := mul_nonneg hK0.le hw
  have cubic_power_nonneg : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have weighted_summable_submodule := mul_le_mul_of_nonneg_left hF h_kw_nonneg
  have zmod_two := mul_le_mul_of_nonneg_left hF cubic_power_nonneg
  have modular_form_fourier_parity : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have valuation_subring_matrix_transfer : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right c1_nonneg hu1
  have lie_adjoint_and_bilinear_forms : sc_nnreal * (1 / K) ≤ sc_nnreal := mul_le_of_le_one_right h_coefficient_nonneg hu1
  have gaussian_sum_period_domain : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg c1_nonneg (mul_nonneg (by positivity) cons_le_sum_pairs)
  have local_invariant_smooth : 0 ≤ sc_nnreal * (K ^ 2 * (1 / R)) := mul_nonneg h_coefficient_nonneg (mul_nonneg (by positivity) cons_le_sum_pairs)
  have almost_finite_zeros : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga h_ga_nonneg hw
  have intermediate_field_discriminant_bounds : sc_nnreal * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul h_log_height_bound_2 hga h_ga_nonneg (by linarith)
  have ts_bounded_diophantine : K * sc_nnreal ≤ K * (w / 20) := mul_le_mul_of_nonneg_left h_log_height_bound_2 hK0.le
  have discriminant_log_bound_with_theta : sc_nnreal ≤ K * sc_nnreal := le_mul_of_one_le_left h_coefficient_nonneg hK
  have germ_transcendence_degree : 12 * K ^ 4 * w * a_i_in_sphere_radius_one ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left h_bound_in_sphere (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have gram_determinant_properties : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right gram_determinant_properties hw
  have nilpotent_matrix_norm_bounds : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans gram_determinant_properties) hw
  have valuation_integral_closure_convergence : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw h_one_le_pow
  linarith

private theorem weighted_sum_upper_bound_combinatorial_weight_encoding {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have log_height_bound : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have h_min_spec : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb h_min_spec
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have h_mul_nonneg := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => log_height_bound f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

private theorem weighted_sum_lower_bound_combinatorial_weight_encoding {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (r_nonneg : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have k_div_r_nonneg : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr r_nonneg.le)
  have h_val_nonneg : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have log_height_bound : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact k_div_r_nonneg
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum log_height_bound
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => k_div_r_nonneg)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard k_div_r_nonneg
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have opaque_X_property_from_group_data : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have ideal_restriction_norm_bound : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0
      ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have exp_nilpotent_intertiner : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left opaque_X_property_from_group_data ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left h_val_nonneg (by linarith)
  linarith

theorem solution_construction_holds : solution_construction := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ p_adic_solution_uniqueness_implies_norm_bound hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have h_one_le_pow : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (size_parameter_class.sz k : ℝ) := by exact_mod_cast cubic_lower_bound_sz k
  have r_nonneg : (0 : ℝ) < size_parameter_class.sz k := by linarith
  have card_le_k : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : tower_double_exp_bound.inv_twelve_k_sq k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ tower_double_exp_bound.inv_twelve_k_sq k := by rw [heC]; positivity
  have h_inv_twelve_bound : tower_double_exp_bound.inv_twelve_k_sq k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have h_div_le : tower_double_exp_bound.inv_twelve_k_sq k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) h_inv_twelve_bound
  have h_div_nonneg : 0 ≤ tower_double_exp_bound.inv_twelve_k_sq k / k := div_nonneg he0 hK0.le
  have h_sum_bound_14 : ∀ j, j < s → ∑ f, (g j f : ℝ) * p_adic_solution_uniqueness_implies_norm_bound j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * p_adic_solution_uniqueness_implies_norm_bound j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right card_le_k (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have eval_denom_bound : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := h_sum_bound_14 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have helper_prop_in_P : ∀ l, ⌈(τ l + tower_double_exp_bound.inv_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ)⌉₊ < size_parameter_class.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + tower_double_exp_bound.inv_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) r_nonneg.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + tower_double_exp_bound.inv_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (size_parameter_class.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) r_nonneg.le
    have h3 : (⌈(τ l + tower_double_exp_bound.inv_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ)⌉₊ : ℝ) < size_parameter_class.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * tower_double_exp_bound.inv_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊ ≤ k * k * size_parameter_class.sz
      k := by
    intro i
    have h_lt_self := eval_denom_bound i i.isLt
    have h_diag_bound := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * tower_double_exp_bound.inv_twelve_k_sq k) * (size_parameter_class.sz k : ℝ) := mul_nonneg
        (by linarith) r_nonneg.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * tower_double_exp_bound.inv_twelve_k_sq k) * (size_parameter_class.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) *
        (size_parameter_class.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) r_nonneg.le
    have h4 : (size_parameter_class.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (size_parameter_class.sz k : ℝ) := le_mul_of_one_le_left r_nonneg.le hK2
    have h3 : (⌈(γ i + 2 * tower_double_exp_bound.inv_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * size_parameter_class.sz k :
        ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + tower_double_exp_bound.inv_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ)⌉₊, helper_prop_in_P l⟩,
      fun i => ⟨⌈(γ i + 2 * tower_double_exp_bound.inv_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (size_parameter_class.sz k : ℝ) ≤ p_adic_solution_uniqueness_implies_norm_bound i f)), ?_, ?_, ?_⟩

  · unfold solution_compatibility_conditions
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + tower_double_exp_bound.inv_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) r_nonneg.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + tower_double_exp_bound.inv_twelve_k_sq k / k) * (size_parameter_class.sz k : ℝ))
      have h3 : (τ l + tower_double_exp_bound.inv_twelve_k_sq k / k + 3 / (size_parameter_class.sz k : ℝ)) * (size_parameter_class.sz k : ℝ) = (τ l +
          tower_double_exp_bound.inv_twelve_k_sq k / k) *
          (size_parameter_class.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) r_nonneg.ne']
      unfold normalized_vertex_weight
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ r_nonneg]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ r_nonneg, h3]
        apply max_le <;> linarith
    · intro i
      unfold normalized_layer_value
      dsimp only
      rw [le_div_iff₀ r_nonneg]
      exact Nat.le_ceil _
  · unfold solution_weight_conditions
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold tower_double_exp_bound.affine_coefficient_sum tower_double_exp_bound.natural_log_evaluation tower_double_exp_bound.weighted_coefficient_difference normalized_layer_value
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_ratio_bound_4, h_ratio_bound, h_siegel_exists, ratio_bound_2⟩ := partial_sum_bounds k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ tower_double_exp_bound.geometric_term k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : tower_double_exp_bound.geometric_term k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ tower_double_exp_bound.geometric_term k
          s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have h_mu_bound_2 : tower_double_exp_bound.scaled_weight_recursive_bound_estimates k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * tower_double_exp_bound.base_weight k s := by
        unfold tower_double_exp_bound.scaled_weight_recursive_bound_estimates
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) h_siegel_exists
      have h_bound_in_sphere : (⌈(γ ↑i + 2 * tower_double_exp_bound.inv_twelve_k_sq k) * (size_parameter_class.sz k : ℝ)⌉₊ : ℝ) / (size_parameter_class.sz k : ℝ) ≤
          γ ↑i + 2 * tower_double_exp_bound.inv_twelve_k_sq k + 1 / (size_parameter_class.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * tower_double_exp_bound.inv_twelve_k_sq k + 1 / (size_parameter_class.sz k : ℝ)) * (size_parameter_class.sz k : ℝ) =
            (γ ↑i + 2 * tower_double_exp_bound.inv_twelve_k_sq k) * (size_parameter_class.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel r_nonneg.ne'
        rw [div_le_iff₀ r_nonneg, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) r_nonneg.le)).le
      refine main_real_inequality_combinatorial_weight_encoding (k : ℝ) (size_parameter_class.sz k : ℝ) (tower_double_exp_bound.geometric_term k s (↑i + 1) * (1 / (12 * (k : ℝ)
          ^ 4))) _ _
        (tower_double_exp_bound.geometric_term k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-tower_double_exp_bound.geometric_term k s (↑i + 1)) * h12) heC h_ratio_bound_4 h_ratio_bound h_siegel_exists ratio_bound_2 h_mu_bound_2 hi.2.1
        (eval_denom_bound i i.isLt) h_bound_in_sphere ?_
      refine weighted_sum_lower_bound_combinatorial_weight_encoding _ (k : ℝ) (size_parameter_class.sz k : ℝ) _ (tower_double_exp_bound.base_weight k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => p_adic_solution_uniqueness_implies_norm_bound ↑i f) hK0.le r_nonneg (by linarith) h_siegel_exists card_le_k (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold tower_double_exp_bound.natural_log_evaluation tower_double_exp_bound.weighted_coefficient_difference
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_ratio_bound_4, -, h_siegel_exists, -⟩ := partial_sum_bounds k s (↑i + 1) hk (by omega) (by omega)
      have hb : tower_double_exp_bound.geometric_term k s (↑i + 1) - 2 * tower_double_exp_bound.geometric_term k s (↑i + 1 - 1) - 4 *
          tower_double_exp_bound.base_weight k s ≤ tower_double_exp_bound.geometric_term k s (↑i + 1) :=
          by linarith
      exact weighted_sum_upper_bound_combinatorial_weight_encoding _ (k : ℝ) (tower_double_exp_bound.geometric_term k s (↑i + 1)) _ (tower_double_exp_bound.base_weight k s)
          (fun f => g ↑i f)
        (fun f => p_adic_solution_uniqueness_implies_norm_bound ↑i f) hK0.le hcpos.le hb h_siegel_exists card_le_k
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
