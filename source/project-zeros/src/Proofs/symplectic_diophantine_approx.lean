module
public import Proofs.weighted_sum_sieve_data
public import Proofs.field_energy_height_bound

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def symplectic_matrix : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem symplectic_matrix_maps_to_infinity : (toF (symplectic_matrix (L := L)) : Matrix (Fin 2) (Fin 2) L) = matrix_step_filtration_foundations.matrix_from_fin3 (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, symplectic_matrix, matrix_step_filtration_foundations.matrix_from_fin3]

private theorem symplectic_entries_bounded_by_one (i l : Fin 2) : ∃ x : ℤ, symplectic_matrix (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [symplectic_matrix], by omega⟩
  · exact ⟨1, by simp [symplectic_matrix], by omega⟩
  · exact ⟨-1, by simp [symplectic_matrix], by omega⟩
  · exact ⟨0, by simp [symplectic_matrix], by omega⟩

private theorem scalar_matrix_entries_bounded (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upper_unipotent_matrix_field_valuation_galois ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨-c, by simp [upper_unipotent_matrix_field_valuation_galois], by simp⟩
  · exact ⟨0, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩
  · exact ⟨1, by simp [upper_unipotent_matrix_field_valuation_galois], by omega⟩

private theorem house_of_integer_is_abs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def extend_diophantine_approx (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : is_step_function_matrix_step_filtration_foundations y R₁) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (symplectic_matrix (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [symplectic_matrix_maps_to_infinity, matrix_step_filtration_foundations.matrix_from_fin3, Matrix.det_fin_two]
    · simpa using D.det v
  reduced_matrix_construction := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, symplectic_matrix_maps_to_infinity, matrix_step_filtration_foundations.matrix_from_fin3, upper_unipotent_matrix_field_valuation_galois]
    · simp [hg, symplectic_matrix_maps_to_infinity, matrix_step_filtration_foundations.matrix_from_fin3, upper_unipotent_matrix_field_valuation_galois]
    · simpa using D.reduced_matrix_construction (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

private def extend_diophantine_approx_with_bounds (w : main_construction_data_additive_combinatorics_sieve L) {k : ℕ} (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.finite_step_range_condition (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.finite_step_range_condition y) {R₁ : ℕ} (hyI : is_step_function_matrix_step_filtration_foundations y R₁) : w.matrix_family_structure (k + 1) where
  tomatrix_step_function_data_structure := extend_diophantine_approx w cN D hg y hyI
  parameterized_level_map := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)) symplectic_matrix
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [extend_diophantine_approx]
    · simp [extend_diophantine_approx, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [symplectic_matrix, Matrix.det_fin_two]
    · simp [upper_unipotent_matrix_field_valuation_galois, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [extend_diophantine_approx] using hyf
    · simpa [extend_diophantine_approx] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have one_le_h : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := symplectic_entries_bounded_by_one (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, house_of_integer_is_abs]
      exact_mod_cast hx1.trans one_le_h
    · obtain ⟨x, hx, hxc⟩ := scalar_matrix_entries_bounded (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, house_of_integer_is_abs]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem density_bound_for_approx (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {m : ℕ} (E : w.matrix_family_structure m) {T X : ℝ} (hT : 100 ≤ T)
    (h_x_lower_bound : 500 ≤ X) (mul_support_subset : T ≤ X) (h_matrix_eq : (E.total_rank_sum : ℝ) ≤ X) (h_weighted_bound_4 : ∑ v, w.rat_integral_def (E.z v) ≤ X)
    (log_bound_30 : Real.log (E.H : ℝ) ≤ X + X ^ 2) (supported_by_k_3 : w.supported_by_K_only ≤ T) (h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ ≤ 1 / 4 := by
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
  have h_poly_coeff_nonneg : 0 ≤ (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) := by positivity
  have hA : (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_indicator_sum (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_rank_sum_ne_zero h_matrix_eq 2) (by positivity))
  have hermitian_matrix_eq : w.supported_by_K_only * (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right supported_by_k_3 h_poly_coeff_nonneg
    have h2 := mul_le_mul mul_support_subset (show (E.total_rank_sum : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.total_rank_sum : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) h_poly_coeff_nonneg h_log_height_nonneg_4
    linarith only [h1, h2]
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
    (mul_le_mul_of_nonneg_left hB1 h_l_nonneg).trans
      (mul_le_mul_of_nonneg_right (h_entropy_bound_8.trans mul_support_subset) (by positivity))
  have h_pow_le_bound_2 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have h_fact_dvd : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, h_fact_dvd, h_x_lower_bound]
  have h_pow_le_pow_30 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [h_x_lower_bound]) (by norm_num)
  rw [div_le_iff₀ ω.h_lambda_positive]
  linarith only [etale_lifting_3, h_pow_le_bound_2, h_pow_le_pow_30, hΛ]

theorem existence_of_extended_approx_with_density_bound (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {k : ℕ} (cN : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k)
    (hg : ∀ v, D.g v = toF (upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.finite_step_range_condition (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.rat_integral_def (D.z v) ≤ B) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (supported_by_k_3 : w.supported_by_K_only ≤ T)
    (h_entropy_bound_8 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.finite_step_range_condition y) {R₁ : ℕ} (hyI : is_step_function_matrix_step_filtration_foundations y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.rat_integral_def y ≤ R) :
    ∃ E : w.matrix_family_structure (k + 1), (∀ v : Fin k, E.parameterized_level_map v.castSucc = upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L)) ∧
      E.parameterized_level_map (Fin.last k) = symplectic_matrix ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * field_energy_function w E / ω.Λ ≤ 1 / 4 := by
  set E := extend_diophantine_approx_with_bounds w cN D hg hfin (by omega) y hyf hyI with h_e_def_3
  refine ⟨E, fun v => by simp [h_e_def_3, extend_diophantine_approx_with_bounds], by simp [h_e_def_3, extend_diophantine_approx_with_bounds],
    fun v => by simp [h_e_def_3, extend_diophantine_approx_with_bounds, extend_diophantine_approx], fun v => by simp [h_e_def_3, extend_diophantine_approx_with_bounds, extend_diophantine_approx],
    by simp [h_e_def_3, extend_diophantine_approx_with_bounds, extend_diophantine_approx], by simp [h_e_def_3, extend_diophantine_approx_with_bounds, extend_diophantine_approx], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_x_lower_bound : 500 ≤ X := by rw [hX]; nlinarith only [transition_matrix_existence, hS]
  have h_exp_le_x : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have mul_support_subset : T ≤ X := by
    have := h_exp_le_x T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, transition_matrix_existence, hT]
  have k_le_x_pow_nine : (k : ℝ) ≤ X := by
    have := h_exp_le_x 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_total_rank_eq : (E.total_rank_sum : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, h_e_def_3, extend_diophantine_approx_with_bounds, extend_diophantine_approx, Fin.sum_univ_castSucc]
  have h_matrix_eq : (E.total_rank_sum : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := h_exp_le_x R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [h_total_rank_eq]
    linarith only [h1, h2, hR₁]
  have height_sum_decomposition : ∑ v, w.rat_integral_def (E.z v) = ∑ v, w.rat_integral_def (D.z v) + w.rat_integral_def y := by
    simp [h_e_def_3, extend_diophantine_approx_with_bounds, extend_diophantine_approx, Fin.sum_univ_castSucc]
  have h_weighted_bound_4 : ∑ v, w.rat_integral_def (E.z v) ≤ X := by
    have h1 : ∑ v, w.rat_integral_def (D.z v) ≤ k * B := by
      calc ∑ v, w.rat_integral_def (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := h_exp_le_x (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [height_sum_decomposition]
    nlinarith only [h1, h2, hyh, transition_matrix_existence, hB0, hR1]
  have height_bound : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (nonvanishing_log_representation v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have one_le_h : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have log_bound_30 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [one_le_h]) height_bound
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) mul_support_subset 2
    linarith only [h1, h2, h3, k_le_x_pow_nine]
  exact density_bound_for_approx w E hT h_x_lower_bound mul_support_subset h_matrix_eq h_weighted_bound_4 log_bound_30 supported_by_k_3 h_entropy_bound_8 hΛ

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
