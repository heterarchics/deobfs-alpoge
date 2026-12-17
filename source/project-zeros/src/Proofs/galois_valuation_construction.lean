module
public import Proofs.galois_sieve_inequality
public import Proofs.sieve_weight_transfer
public import Proofs.field_galois_approximation_2
public import Proofs.projection_contraction_props
public import Proofs.smooth_window_approximation
public import Proofs.bump_function_threshold

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.galois_valuation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem monotone_in_bounds_galois_valuation_construction {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.compatibility_condition_extension_data_boundedness ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.compatibility_condition_extension_data_boundedness ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

private theorem pow_le_pow_of_le_sieve_estimate_and_exponential_bounds {x y : ℝ} {m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hmn : m ≤ n) :
    x ^ m ≤ y ^ n :=
  (pow_le_pow_left₀ (by linarith) hxy m).trans (pow_le_pow_right₀ (hx.trans hxy) hmn)

private theorem log_bounded_by_parameter {b : ℕ} {S AuxiliaryDataStructure : ℝ} (hb : b ≠ 0) (hS : 1 ≤ S) (hL : 1 ≤ AuxiliaryDataStructure)
    (hlb : Real.log b ≤ 30 * AuxiliaryDataStructure) (h_large_prime : Real.log S ≤ AuxiliaryDataStructure) : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * AuxiliaryDataStructure := by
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

theorem main_galois_existence (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_field_major_prop L) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure η l a : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q],
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 100 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → Real.log G ≤ AuxiliaryDataStructure → AuxiliaryDataStructure ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ AuxiliaryDataStructure → S ^ c ≤ l → l ≤ a → a ^ c ≤ Y → a ^ 4 ≤ G →
    ω.bounded_support_step (a ^ c) (Real.exp AuxiliaryDataStructure) → w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * AuxiliaryDataStructure →
    w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) (μ / l)) β
      (fun _ => q) (l * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * AuxiliaryDataStructure ^ c₁) (AuxiliaryDataStructure ^ c₁ / S) := by
  obtain ⟨conditional_weight_function, h_intro_epsilon⟩ := hP
  obtain ⟨scalar_multiple_of_set_sequence, h_u_approx_bound⟩ := sieve_weight_transfer L (3 * conditional_weight_function)
  obtain ⟨mod_Mprime_lift, hchain⟩ := main_inevitable_flavours L (scalar_multiple_of_set_sequence + 3)
  refine ⟨conditional_weight_function + scalar_multiple_of_set_sequence + mod_Mprime_lift + 60, ?_⟩
  intro c hc w ω β S G AuxiliaryDataStructure η l a Y b q _ _ hreg supported_by_k_3 hL h_large_prime rat_smul_apply hLc hη eta_bound h_auxiliary h_smooth_number_bound hla h_scaled_bound_20 haG hW hT h_poly_eval hlb h_good_regime hbq hlq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have complexification_tensor_lift : (1 : ℝ) ≤ AuxiliaryDataStructure := by linarith
  have next_witness : conditional_weight_function ≤ c := by omega
  have h_case : scalar_multiple_of_set_sequence ≤ c := by omega
  have h_witness_62 : mod_Mprime_lift ≤ c := by omega
  have c_le_pow : 60 ≤ c := by omega
  have hq4 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hL2 : AuxiliaryDataStructure ^ 2 ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ complexification_tensor_lift (by omega : 2 ≤ c)).trans hLc
  have analytic_coord_subalg : AuxiliaryDataStructure ^ 4 ≤ √S := by
    have h0 : 0 ≤ S ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
    have h1 : (S ^ (1 / 4 : ℝ)) ^ 2 = √S := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc AuxiliaryDataStructure ^ 4 = (AuxiliaryDataStructure ^ 2) ^ 2 := by ring
      _ ≤ (S ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL2 2
      _ = √S := h1
  have h_reg_cond : (10000 : ℝ) ≤ AuxiliaryDataStructure ^ 2 := by
    calc (10000 : ℝ) = 100 * 100 := by norm_num
      _ ≤ AuxiliaryDataStructure * AuxiliaryDataStructure := mul_le_mul hL hL (by norm_num) (by linarith)
      _ = AuxiliaryDataStructure ^ 2 := by ring
  have pade_approx_main : 10000 * AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ 3 := by
    have : AuxiliaryDataStructure ^ 3 = AuxiliaryDataStructure ^ 2 * AuxiliaryDataStructure := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h_reg_cond (by linarith)
  have h_million_le_pow4 : 1000000 * AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ 4 := by
    calc 1000000 * AuxiliaryDataStructure = (10000 * AuxiliaryDataStructure) * 100 := by ring
      _ ≤ AuxiliaryDataStructure ^ 3 * AuxiliaryDataStructure := mul_le_mul pade_approx_main hL (by norm_num) (by positivity)
      _ = AuxiliaryDataStructure ^ 4 := by ring
  have half_pow_sq : 100 * (250 * AuxiliaryDataStructure) ≤ √S := by linarith
  have h_finrank_le_s : AuxiliaryDataStructure ^ 4 ≤ S := by
    have h2 : √S ≤ S := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left hS1 (by linarith : (0 : ℝ) ≤ S)
      linarith
    exact analytic_coord_subalg.trans h2
  have h_aux_le_s : 250 * AuxiliaryDataStructure ≤ S := by linarith
  have moller_character_formula : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have hd : (Fintype.card w.D : ℝ) ≤ AuxiliaryDataStructure := w.card_D_le_bound.trans supported_by_k_3
  have h_scaled_bound_15 : AuxiliaryDataStructure * (250 * AuxiliaryDataStructure) ≤ S := by
    have e : AuxiliaryDataStructure ^ 4 = AuxiliaryDataStructure ^ 2 * AuxiliaryDataStructure ^ 2 := by ring
    nlinarith [h_reg_cond, h_finrank_le_s]
  have h_sum_in_span : ∀ x : ℝ, x ≤ 250 * AuxiliaryDataStructure → (Fintype.card w.D : ℝ) * x ≤ S := fun x hx =>
    (mul_le_mul_of_nonneg_left hx moller_character_formula).trans ((mul_le_mul_of_nonneg_right hd (by linarith)).trans h_scaled_bound_15)
  have h_pow_le_s_4 : AuxiliaryDataStructure ^ scalar_multiple_of_set_sequence ≤ S := (pow_le_pow_right₀ complexification_tensor_lift h_case).trans (hLc.trans hq4)
  have h_decay_bound_2 : AuxiliaryDataStructure ^ mod_Mprime_lift ≤ S ^ (1 / 4 : ℝ) := (pow_le_pow_right₀ complexification_tensor_lift h_witness_62).trans hLc
  have hSc : S ≤ S ^ c := le_self_pow₀ hS1 (by omega)
  have h_l_ge_100 : (100 : ℝ) ≤ l := by linarith
  have l_ne_one : (1 : ℝ) ≤ l := by linarith
  have linear_le_tower : (2 : ℝ) ≤ l := by linarith
  have s_pow_le_l : S ^ 60 ≤ l := (pow_le_pow_right₀ hS1 c_le_pow).trans h_smooth_number_bound
  have pow_le_l : S ^ conditional_weight_function ≤ l := (pow_le_pow_right₀ hS1 next_witness).trans h_smooth_number_bound
  have rat_smul_apply : ∀ k, k ≤ 4 → l ^ k ≤ G := fun k hk => (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla hk).trans haG
  have h_extra_bound_2 : l ^ conditional_weight_function ≤ (Y : ℝ) := (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla next_witness).trans h_scaled_bound_20
  have h_intro_param_2 : ∀ P ∈ ω.S, l ^ 2 ≤ (P : ℝ) ∧ 2 * l ≤ (P : ℝ) ∧ l ^ conditional_weight_function ≤ (P : ℝ) ∧ Real.log P ≤ AuxiliaryDataStructure ∧
      (P : ℝ) ≤ Real.exp AuxiliaryDataStructure := by
    intro P hP
    obtain ⟨h1, h2⟩ := hW P hP
    have l_sq_le_p : l ^ 2 ≤ (P : ℝ) := (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla (by omega : 2 ≤ c)).trans h1
    have hq_inv : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    have h_pow_ne_zero : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right linear_le_tower (by linarith)
    refine ⟨l_sq_le_p, by linarith [h_pow_ne_zero, show l ^ 2 = l * l by ring], (pow_le_pow_of_le_sieve_estimate_and_exponential_bounds l_ne_one hla next_witness).trans h1, ?_, h2⟩
    calc Real.log P ≤ Real.log (Real.exp AuxiliaryDataStructure) := Real.log_le_log hq_inv h2
      _ = AuxiliaryDataStructure := Real.log_exp AuxiliaryDataStructure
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
  have last_component_12 : Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 250 * AuxiliaryDataStructure := log_bounded_by_parameter (NeZero.ne b) hS1 complexification_tensor_lift hlb h_large_prime
  have h_card_log_bound_2 : (Fintype.card w.D : ℝ) * Real.log ((b ^ 6 * ⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ S := h_sum_in_span _ last_component_12
  have h_param_constraints_13 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6 * ⌈S ^ 20⌉₊) := by
    intro _
    refine ⟨h_card_log_bound_2, fun P hP => ?_⟩
    push_cast
    have := h_point_bound P hP
    have h_pow_bound_15 : (b : ℝ) ^ 6 ≤ (b : ℝ) ^ 6 * (⌈S ^ 20⌉₊ : ℝ) := le_mul_of_one_le_right (by positivity) hceil
    rw [pow_one]
    linarith
  have h_param_constraints_3 : w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => b ^ 6) := by
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · push_cast
      rw [Real.log_pow]
      push_cast
      exact h_sum_in_span _ (by linarith)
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
  have hW' : ω.bounded_support_step (l ^ conditional_weight_function) (Real.exp (250 * AuxiliaryDataStructure)) := fun P hP =>
    ⟨(h_intro_param_2 P hP).2.2.1, (h_intro_param_2 P hP).2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  have hT' : w.field_approximation_condition_field_sieve_construction ω Y (S ^ conditional_weight_function)⁻¹ :=
    main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 next_witness)) hT
  obtain ⟨U, h_chi_mul, extension_defect, hUI, last_component_3⟩ := h_intro_epsilon w ω β S G (250 * AuxiliaryDataStructure) l Y (b ^ 6 * ⌈S ^ 20⌉₊) hreg (by linarith) (by linarith)
    (by linarith) (by linarith) hW' hT' half_pow_sq pow_le_l
    (rat_smul_apply 2 (by norm_num)) (rat_smul_apply 3 (by norm_num)) (rat_smul_apply 4 le_rfl) h_extra_bound_2 h_param_constraints_13 last_component_12
  have log_witness_bound : ∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure := fun P hP => (h_intro_param_2 P hP).2.2.2.1
  have h_cubic_bound_18 : 250 * AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ 3 := by linarith
  have h_compat_bounded : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector U) β (fun _ => b ^ 6 * ⌈S ^ 20⌉₊)
      (l * AuxiliaryDataStructure ^ (3 * conditional_weight_function)) (200 / S) := by
    refine monotone_in_bounds_galois_valuation_construction last_component_3 ?_ le_rfl
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) h_cubic_bound_18 conditional_weight_function
  have h_transfer : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ (P : ℝ) := fun P hP => ⟨ω.prime_lower_bound_2 P hP, (h_intro_param_2 P hP).2.1⟩
  have ht := h_u_approx_bound w ω β S G AuxiliaryDataStructure l η (b ^ 6) (b ^ 6 * ⌈S ^ 20⌉₊) U hreg supported_by_k_3 (by linarith) h_large_prime log_witness_bound h_pow_le_s_4
    (by linarith) s_pow_le_l (rat_smul_apply 2 (by norm_num)) (rat_smul_apply 4 le_rfl) h_card_log_bound_2 hη eta_bound h_auxiliary linear_le_tower h_transfer h_param_constraints_3 lam_ge_hundred rfl
    h_chi_mul extension_defect hUI h_compat_bounded
  rw [toNNReal_eq_of_eq] at ht
  have h_eta_pos : 0 < η := hη
  have ht' : w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => nonneg_bump_function η (μ / l)) β
      (fun _ => b ^ 6) (l * AuxiliaryDataStructure ^ (scalar_multiple_of_set_sequence + 3)) (AuxiliaryDataStructure ^ (scalar_multiple_of_set_sequence + 3) / S) := by
    refine monotone_in_bounds_galois_valuation_construction ht ?_ ?_
    · have h_lift_mem_span : 0 ≤ l * AuxiliaryDataStructure ^ scalar_multiple_of_set_sequence := by positivity
      calc l * AuxiliaryDataStructure ^ scalar_multiple_of_set_sequence / η = (l * AuxiliaryDataStructure ^ scalar_multiple_of_set_sequence) * (1 / η) := by ring
        _ ≤ (l * AuxiliaryDataStructure ^ scalar_multiple_of_set_sequence) * AuxiliaryDataStructure := mul_le_mul_of_nonneg_left      h_auxiliary h_lift_mem_span
        _ ≤ (l * AuxiliaryDataStructure ^ scalar_multiple_of_set_sequence) * AuxiliaryDataStructure ^ 3 := mul_le_mul_of_nonneg_left  (le_self_pow₀ complexification_tensor_lift (by norm_num)) h_lift_mem_span
        _ = l * AuxiliaryDataStructure ^ (scalar_multiple_of_set_sequence + 3) := by ring
    · have hS0 : 0 < S := by linarith
      have h1 : 900 * (1 / η) ≤ AuxiliaryDataStructure ^ (scalar_multiple_of_set_sequence + 3) := by
        have h2 : AuxiliaryDataStructure ^ 3 ≤ AuxiliaryDataStructure ^ (scalar_multiple_of_set_sequence + 3) := pow_le_pow_right₀ complexification_tensor_lift (by omega)
        have h3 : 900 * (1 / η) ≤ 900 * AuxiliaryDataStructure := by linarith
        linarith
      calc 900 / (η * S) = 900 * (1 / η) / S := by field_simp
        _ ≤ AuxiliaryDataStructure ^ (scalar_multiple_of_set_sequence + 3) / S := div_le_div_of_nonneg_right h1 hS0.le
  have hc := hchain w ω β S G AuxiliaryDataStructure l b (nonneg_bump_function η) hreg supported_by_k_3 hL h_large_prime log_witness_bound h_decay_bound_2 s_pow_le_l (rat_smul_apply 2 (by norm_num))
    (fun P hP => (h_intro_param_2 P hP).1) (measurable_additive_combinatorics_sieve_4 η) (bounded_by_one_additive_combinatorics_sieve_4 hη)
    (fun x hx => le_x hη eta_bound x hx) (fun x hx => nonzero_support_additive_combinatorics_sieve hη eta_bound linear_le_tower x hx) h_poly_eval hlb ht' q h_good_regime
    hbq hlq
  refine monotone_in_bounds_galois_valuation_construction hc ?_ ?_
  · have : l * AuxiliaryDataStructure ^ mod_Mprime_lift ≤ l * AuxiliaryDataStructure ^ (conditional_weight_function + scalar_multiple_of_set_sequence + mod_Mprime_lift + 60) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ complexification_tensor_lift (by omega)) (by linarith)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ complexification_tensor_lift (by omega)) (by linarith)

end additive_combinatorics_sieve.Field.field_galois_approximation.galois_valuation_construction
