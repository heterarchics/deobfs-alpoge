module
public import Proofs.ceil_bound_inequalities
public import Proofs.smooth_window_approximation
public import Proofs.bump_function_threshold

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.galois_valuation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem monotone_in_bounds_galois_valuation_construction {w : main_construction_data_additive_combinatorics_sieve} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, rational_in_zmultiples_implies_zero, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, rational_in_zmultiples_implies_zero, hfe.trans he, hf⟩

private theorem pow_le_pow_of_le_sieve_estimate_and_exponential_bounds {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem log_bounded_by_parameter {b : ℕ} {S L : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hlb : Real.log b ≤ 30 * L) (h_large_prime : Real.log S ≤ L) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := by
  have s_pow_20_pos : 1 ≤ S ^ 20 := one_le_pow₀ hS
  have hcpos : (0 : ℝ) < ⌈S ^ 20⌉₊ := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have corollary_Q : ((b : ℝ)) ≠ 0 := by exact_mod_cast hb
  have hceil : (⌈S ^ 20⌉₊ : ℝ) ≤ 2 * S ^ 20 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ S ^ 20)
    linarith
  push_cast
  rw [Real.log_mul (pow_ne_zero 6 corollary_Q) hcpos.ne', Real.log_pow]
  have h2 : Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log 2 + 20 * Real.log S := by
    calc Real.log (⌈S ^ 20⌉₊ : ℝ) ≤ Real.log (2 * S ^ 20) := Real.log_le_log hcpos hceil
      _ = Real.log 2 + 20 * Real.log S := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have linear_le_tower : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

private theorem toNNReal_eq_of_eq (η : ℝ) (l : ℝ) :
    (fun μ => (normalized_trapezoid_window η (μ / l)).toNNReal) = fun μ => nonneg_bump_function η (μ / l) := by
  funext μ
  simp only [nonneg_bump_function, triangular_ramp_function, normalized_trapezoid_window]
  rw [max_comm]

theorem main_galois_existence (hP : galois_field_major_prop) : ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) (S G L η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    ultrafilter_growth_data ω S G → 100 ≤ L → Real.log S ≤ L → Real.log G ≤ L → L ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.bounded_support_step (a ^ c) (Real.exp L) → ω.frame_prop_condition Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L →
    parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => iterate_operator L (nonneg_bump_function η) (μ / l))
      (fun _ => q) (l * (∫ x, (iterate_operator L (nonneg_bump_function η) x : ℝ)) * Real.log q + l * L ^ c₁) (L ^ c₁ / S) := by
  obtain ⟨conditional_weight_function, h_intro_epsilon⟩ := hP
  obtain ⟨scalar_multiple_of_set_sequence, h_u_approx_bound⟩ := sieve_weight_transfer (3 * conditional_weight_function)
  obtain ⟨mod_Mprime_lift, hchain⟩ := main_inevitable_flavours (scalar_multiple_of_set_sequence + 3)
  refine ⟨conditional_weight_function + scalar_multiple_of_set_sequence + mod_Mprime_lift + 60, ?_⟩
  intro c hc w ω S G L η l a Y b q _ _ hreg hL h_large_prime rat_smul_apply hLc hη eta_bound t_inv_sq_le h_smooth_number_bound hla h_scaled_bound_20 haG hW hT h_poly_eval hlb h_good_regime hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have complexification_tensor_lift : (1 : ℝ) ≤ L := by linarith
  have next_witness : conditional_weight_function ≤ c := by omega
  have h_case : scalar_multiple_of_set_sequence ≤ c := by omega
  have h_witness_62 : mod_Mprime_lift ≤ c := by omega
  have c_le_pow : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : L ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ complexification_tensor_lift (by omega : 2 ≤ c)).trans hLc
  have analytic_coord_subalg : L ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have h_reg_cond : (10000 : ℝ) ≤ L ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = L ^ 2 := by ring
  have pade_approx_main : 10000 * L ≤ L ^ 3 := by
    have : L ^ 3 = L ^ 2 * L := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h_reg_cond (by linarith)
  have h_million_le_pow4 : 1000000 * L ≤ L ^ 4 := by
    calc 1000000 * L = (10000 * L) * 100 := by ring
      _ ≤ L ^ 3 * L := mul_le_mul pade_approx_main hL (by norm_num) (by positivity)
      _ = L ^ 4 := by ring
  have half_pow_sq : 100 * (250 * L) ≤ √S := by linarith
  have h_finrank_le_s : L ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact analytic_coord_subalg.trans h2
  have h_aux_le_s : 250 * L ≤ S := by linarith
  have h_pow_le_s_4 : L ^ scalar_multiple_of_set_sequence ≤ S := (pow_le_pow_right₀ complexification_tensor_lift h_case).trans (hLc.trans hq4)
  have h_decay_bound_2 : L ^ mod_Mprime_lift ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ complexification_tensor_lift h_witness_62).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_l_ge_100 : (100 : ℝ) ≤ l := by linarith
  have l_ne_one : (1 : ℝ) ≤ l := by linarith
  have linear_le_tower : (2 : ℝ) ≤ l := by linarith
  have s_pow_le_l : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 c_le_pow).trans h_smooth_number_bound
  have pow_le_l : S ^ conditional_weight_function ≤ l := (pow_le_pow_right₀ hS1 next_witness).trans h_smooth_number_bound
  have rat_smul_apply : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla hk).trans haG
  have h_extra_bound_2 : l ^ conditional_weight_function ≤ (Y : ℝ) := (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla next_witness).trans h_scaled_bound_20
  have h_intro_param_2 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ conditional_weight_function ≤ (P : ℝ) ∧ Real.log P ≤ L ∧
      (P : ℝ) ≤ Real.exp L := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have l_sq_le_p : l ^ 2 ≤ (P : ℝ) := (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla (by omega : 2 ≤ c)).trans h1
    have hq_inv : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have h_pow_ne_zero : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right linear_le_tower (by linarith)
    refine ⟨l_sq_le_p, by linarith [h_pow_ne_zero, show l ^ 2 = l * l by ring], (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla next_witness).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp L) := Real.log_le_log hq_inv h2
      _ = L := Real.log_exp L
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne b)
  have h_last_component_35 : (b : ℝ) ≤ (b : ℝ) ^ 6 := le_self_pow₀ hb1 (by norm_num)
  have pow_s_le_pow : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_point_bound : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ b := by
    intro P hP
    have hq_inv : (0 : ℝ) ≤ (P : ℝ) := by positivity
    have := h_poly_eval P hP
    have : (P : ℝ) * S ^ 20 ≤ (P : ℝ) * S ^ 21 := mul_le_mul_of_nonneg_left pow_s_le_pow hq_inv
    have : (0 : ℝ) ≤ (P : ℝ) * S ^ 21 := by positivity
    linarith
  have hceil : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) := by
    have : (0 : ℕ) < ⌈S ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hq₁ : b ^ 6 * ⌈S ^ 20⌉₊ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have : NeZero (b ^ 6 * ⌈S ^ 20⌉₊) := ⟨hq₁⟩
  have : NeZero (b ^ 6) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have last_component_12 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * L := log_bounded_by_parameter (NeZero.ne b) hS1 complexification_tensor_lift hlb h_large_prime
  have h_param_constraints_13 : parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨last_component_12.trans h_aux_le_s, fun P hP => ?_⟩
    push_cast
    have := h_point_bound P hP
    have h_pow_bound_15 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have h_param_constraints_3 : parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      linarith
    · push_cast
      rw [pow_one]
      linarith [h_point_bound P hP]
  have lam_ge_hundred : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    intro P hP
    push_cast
    have h_card_bound_8 : (7 : ℝ) ≤ (P : ℝ) := by exact_mod_cast ω.prime_lower_bound_2 P hP
    have h1 := h_poly_eval P hP
    have h_one_le_pow_32 : (0 : ℝ) ≤ S ^ 21 := by positivity
    have h2 : 8 * S ^ 21 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (P : ℝ)) (by positivity : (0 : ℝ) ≤ 8 * S ^ 21)
      linarith
    have h3 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) ≤ (b : ℝ) * b :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b : ℝ) * b ≤ (b : ℝ) ^ 6 := by
      have : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 6 := pow_le_pow_right₀ hb1 (by norm_num)
      linarith
    have h5 : 100 * (P : ℝ) * S ^ 40 ≤ (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) := by
      have e1 : (8 * (P : ℝ) * S ^ 21) * (8 * S ^ 21) = 64 * (P : ℝ) * S ^ 40 * S ^ 2 := by ring
      rw [e1]
      have reduction_coordinate_height_dichotomy : (10000 : ℝ) ≤ S ^ 2 := by
        calc (10000 : ℝ) = 100 * 100 := by norm_num
          _ ≤ S * S := mul_le_mul hS hS (by norm_num) (by linarith)
          _ = S ^ 2 := by ring
      have h_weighted_homog_sum : (0 : ℝ) ≤ (P : ℝ) * S ^ 40 := by positivity
      have := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy h_weighted_homog_sum
      linarith
    linarith
  have hW' : ω.bounded_support_step (l ^ conditional_weight_function) (Real.exp (250 * L)) := fun P hP =>
    ⟨(h_intro_param_2 P hP).2.2.1, (h_intro_param_2 P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : ω.frame_prop_condition Y (S ^ conditional_weight_function)⁻¹ := by
    intro P hP
    obtain ⟨h1, h2⟩ := hT P hP
    refine ⟨h1, h2.trans ?_⟩
    have hinv : (S ^ c)⁻¹ ≤ (S ^ conditional_weight_function)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 next_witness)
    have hY : (0 : ℝ) ≤ Y := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hY
  obtain ⟨U, h_chi_mul, extension_defect, hUI, last_component_3⟩ := h_intro_epsilon w ω S G (250 * L) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith)
    (by linarith) (by linarith) hW' hT' half_pow_sq pow_le_l
    (rat_smul_apply 2 (by norm_num)) (rat_smul_apply 3 (by norm_num)) (rat_smul_apply 4 le_rfl) h_extra_bound_2 h_param_constraints_13 last_component_12
  have log_witness_bound : ∀ P ∈ ω.S, Real.log P ≤ L := fun P hP => (h_intro_param_2 P hP).2.2.2.1
  have h_cubic_bound_18 : 250 * L ≤ L ^ 3 := by linarith
  have h_compat_bounded : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * L ^ (3 * conditional_weight_function)) (200 / S) := by
    refine monotone_in_bounds_galois_valuation_construction last_component_3 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h_cubic_bound_18 conditional_weight_function
  have h_transfer : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.prime_lower_bound_2 P hP, (h_intro_param_2 P hP).2.1⟩
  have ht := h_u_approx_bound w ω S G L l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg (by linarith) h_large_prime log_witness_bound h_pow_le_s_4
    (by linarith) s_pow_le_l (rat_smul_apply 2 (by norm_num)) (rat_smul_apply 4 le_rfl) (last_component_12.trans h_aux_le_s) hη eta_bound t_inv_sq_le linear_le_tower h_transfer h_param_constraints_3 lam_ge_hundred rfl
    h_chi_mul extension_defect hUI h_compat_bounded
  rw [toNNReal_eq_of_eq] at ht
  have h_eta_pos : 0 < η := hη
  have ht' : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => nonneg_bump_function η (μ / l))
      (fun _ => b ^ 6) (l * L ^ (scalar_multiple_of_set_sequence + 3)) (L ^ (scalar_multiple_of_set_sequence + 3) / S) := by
    refine monotone_in_bounds_galois_valuation_construction ht ?_ ?_
    · have h_lift_mem_span : 0 ≤ l * L ^ scalar_multiple_of_set_sequence := by positivity
      calc l * L ^ scalar_multiple_of_set_sequence / η = (l * L ^ scalar_multiple_of_set_sequence) * (1 / η) := by ring
        _ ≤ (l * L ^ scalar_multiple_of_set_sequence) * L := mul_le_mul_of_nonneg_left      t_inv_sq_le h_lift_mem_span
        _ ≤ (l * L ^ scalar_multiple_of_set_sequence) * L ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ complexification_tensor_lift (by norm_num)) h_lift_mem_span
        _ = l * L ^ (scalar_multiple_of_set_sequence + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ L ^ (scalar_multiple_of_set_sequence + 3) := by
        have h2 : L ^ 3 ≤ L ^ (scalar_multiple_of_set_sequence + 3) := pow_le_pow_right₀ complexification_tensor_lift (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * L := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ L ^ (scalar_multiple_of_set_sequence + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω S G L l b (nonneg_bump_function η) hreg hL h_large_prime log_witness_bound h_decay_bound_2 s_pow_le_l (rat_smul_apply 2 (by norm_num))
    (fun P hP => (h_intro_param_2 P hP).1) (measurable_additive_combinatorics_sieve_4 η) (bounded_by_one_additive_combinatorics_sieve_4 hη)
    (fun x hx => le_x hη eta_bound x hx) (fun x hx => nonzero_support_additive_combinatorics_sieve hη eta_bound linear_le_tower x hx) h_poly_eval hlb ht' q h_good_regime
    hbq hlq
  refine monotone_in_bounds_galois_valuation_construction hc ?_ ?_
  · have : l * L ^ mod_Mprime_lift ≤ l * L ^ (conditional_weight_function + scalar_multiple_of_set_sequence + mod_Mprime_lift + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ complexification_tensor_lift (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ complexification_tensor_lift (by omega)) (by linarith)
