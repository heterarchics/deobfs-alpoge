module
public import Proofs.weighted_sum_sieve_data
public import Proofs.field_energy_height_bound

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace house_bound_and_density_ratio

private theorem integer_entry_bounded_lift (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upper_unipotent_matrix_field_valuation_galois ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨-c, by simp [upper_unipotent_matrix_field_valuation_galois], by simp⟩
  · exact ⟨0, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩

private theorem house_of_integer_cast_house_bound_and_density_ratio (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem house_of_transformed_element_bound (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((upper_unipotent_matrix_field_valuation_galois a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [upper_unipotent_matrix_field_valuation_galois, h1, hz, hneg] <;> linarith

private theorem sum_natabs_house_bound_by_exp {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (h_18 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (nonvanishing_log_representation v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 h_18
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem density_ratio_bound_house_bound_and_density_ratio (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {m : ℕ} (E : w.matrix_family_structure m) {X : ℝ} (h_x_lower_bound : 500 ≤ X)
    (h_matrix_eq : (E.total_rank_sum : ℝ) ≤ X) (h_weighted_bound_4 : ∑ v, w.rat_integral_def (E.z v) ≤ X) (supported_by_k_3 : w.supported_by_K_only ≤ X)
    (h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ X) (log_bound_30 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ ≤ 1 / 4 := by
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ (E.total_rank_sum : ℝ) := Nat.cast_nonneg _
  have one_le_h : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have h_aux_eq_log : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) := by
    rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.total_rank_sum : ℝ) := by
        have : 0 < E.total_rank_sum := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, one_le_h])
  have h_indicator_sum : Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_rank_sum_ne_zero with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [one_le_h])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, log_bound_30, h_matrix_eq, h_x_lower_bound]
  have h_log_height_nonneg_4 : 0 ≤ X := by linarith only [h_x_lower_bound]
  have h_poly_coeff_nonneg : 0 ≤ (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) := mul_nonneg (by positivity) h_aux_eq_log
  have hA : (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_indicator_sum (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_rank_sum_ne_zero h_matrix_eq 2) (by positivity))
  have hermitian_matrix_eq : w.supported_by_K_only * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul supported_by_k_3 (by nlinarith only [hA]) h_poly_coeff_nonneg h_log_height_nonneg_4
  have hI : ∑ v, w.rat_integral_def (E.z v) + w.supported_by_K_only * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hermitian_matrix_eq, h_weighted_bound_4]
  have hE : field_energy_function w E = 2 * (E.total_rank_sum : ℝ) * (∑ v, w.rat_integral_def (E.z v) +
      w.supported_by_K_only * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ))) := rfl
  have hB1 : field_energy_function w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.total_rank_sum : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.total_rank_sum : ℝ) ≤ 2 * X by linarith only [h_matrix_eq])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have h_l_nonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have etale_lifting_3 : (Fintype.card w.D : ℝ) * field_energy_function w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 h_l_nonneg).trans (mul_le_mul_of_nonneg_right h_entropy_bound_8 (by positivity))
  have h_pow_le_bound_2 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_fact_dvd : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_fact_dvd, h_x_lower_bound]
  rw [div_le_iff₀ ω.h_lambda_positive]
  linarith only [etale_lifting_3, h_pow_le_bound_2, hΛ]

end house_bound_and_density_ratio

open house_bound_and_density_ratio in
theorem extend_sieve_configuration (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {k : ℕ} (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.finite_step_range_condition (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.rat_integral_def (D.z v) ≤ B) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (supported_by_k_3 : w.supported_by_K_only ≤ T)
    (h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (h_18 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.finite_step_range_condition y) {R₁ : ℕ} (hyI : is_step_function_matrix_step_filtration_foundations y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.rat_integral_def y ≤ R) :
    ∃ E : w.matrix_family_structure (k + 1), (∀ v : Fin k, E.parameterized_level_map v.castSucc = upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)) ∧
      E.parameterized_level_map (Fin.last k) = upper_unipotent_matrix_field_valuation_galois a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, hH⟩ : ∃ E : w.matrix_family_structure (k + 1),
      (∀ v : Fin k, E.parameterized_level_map v.castSucc = upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)) ∧
      E.parameterized_level_map (Fin.last k) = upper_unipotent_matrix_field_valuation_galois a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      tomatrix_step_function_data_structure :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (upper_unipotent_matrix_field_valuation_galois a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          reduced_matrix_construction := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, upper_unipotent_matrix_field_valuation_galois]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, upper_unipotent_matrix_field_valuation_galois]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.reduced_matrix_construction (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      parameterized_level_map := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))
        (upper_unipotent_matrix_field_valuation_galois a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
        | cast v => simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := house_of_transformed_element_bound a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := integer_entry_bounded_lift (L := L) (cN v) i l
          rw [hx, house_of_integer_cast_house_bound_and_density_ratio]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_x_lower_bound : 500 ≤ X := by rw [hX]; nlinarith only [transition_matrix_existence, hS]
  have h_exp_le_x : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z norm_nonneg_z hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz norm_nonneg_z (by linarith only [hS])
  have galois_root_ge_one : R ≤ X := by
    have := h_exp_le_x R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, transition_matrix_existence, hR1]
  have mul_support_subset : T ≤ X := by
    have := h_exp_le_x T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, transition_matrix_existence, hT]
  have k_le_x_pow_nine : (k : ℝ) + 1 ≤ X := by
    have := h_exp_le_x 2 (by norm_num) (by linarith only [hS]); linarith only [this, transition_matrix_existence]
  have h_matrix_eq : (E.total_rank_sum : ℝ) ≤ 2 * X := by
    unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, reduction_coordinate_height_dichotomy]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_exp_le_x R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, galois_root_ge_one]
  have h_weighted_bound_4 : ∑ v, w.rat_integral_def (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.rat_integral_def (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.rat_integral_def (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_exp_le_x B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, galois_root_ge_one]
  have log_bound_30 : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have height_bound := sum_natabs_house_bound_by_exp (L := L) cN a nonvanishing_log_representation h_18
    have one_le_h : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at height_bound
    have h1 := Real.log_le_log (by linarith only [one_le_h]) height_bound
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) mul_support_subset 2
    nlinarith only [h1, h2, h3, k_le_x_pow_nine, h_x_lower_bound]
  have poly_pow_le_lambda : (2 * X) ^ 8 ≤ ω.Λ := by
    have z_sub_x_ne_zero : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have h_sub_ne_zero : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound]) (by norm_num)
    have bilinear_vanishing_main_implication : X ^ 9 = X * X ^ 8 := by ring
    rw [z_sub_x_ne_zero]
    nlinarith only [hp, h_sub_ne_zero, bilinear_vanishing_main_implication, h_x_lower_bound, hΛ]
  exact density_ratio_bound_house_bound_and_density_ratio w E (by linarith only [h_x_lower_bound]) h_matrix_eq h_weighted_bound_4 (by linarith only [supported_by_k_3, mul_support_subset, h_x_lower_bound])
    (by linarith only [h_entropy_bound_8, mul_support_subset, h_x_lower_bound]) log_bound_30 poly_pow_le_lambda

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
