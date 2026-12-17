module

public import Proofs.large_sieve_inequality
public import Proofs.weighted_prime_exception
public import Proofs.upper_triangular_shear

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

def upper_triangular_unipotent_additive_combinatorics_sieve (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

def int_to_one_point_coe (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (algebraic_closure_zmod P) :=
  fun v => ((c v : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))

theorem char_poly_unipotent_matrix (u : ℤ) : matrix_map_int_to_ring ℚ (upper_triangular_unipotent_additive_combinatorics_sieve u) = foldr_update u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_additive_combinatorics_sieve, foldr_update, matrix_map_int_to_ring, Matrix.map_apply]

theorem matrix_construction_det_one (u : ℤ) : (upper_triangular_unipotent_additive_combinatorics_sieve u).det = 1 := by
  simp [upper_triangular_unipotent_additive_combinatorics_sieve, Matrix.det_fin_two]

theorem matrix_construction_vanishing (P : Nat.Primes) (u : ℤ) :
    matrix_linear_form_apply (upper_triangular_unipotent_additive_combinatorics_sieve u) (matrix_step_filtration_foundations.scaled_y0 (((u : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)))) = 0 := by
  simp [matrix_linear_form_apply, upper_triangular_unipotent_additive_combinatorics_sieve, matrix_step_filtration_foundations.scaled_y0]

theorem matrix_construction_height_bound (u : ℤ) : matrix_max_abs_entry (upper_triangular_unipotent_additive_combinatorics_sieve u) ≤ 1 + u.natAbs := by
  unfold matrix_max_abs_entry
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [upper_triangular_unipotent_additive_combinatorics_sieve]

theorem natAbs_floor_exp_bound {u : ℤ} {T : ℝ} (h : Real.log (1 + |(u : ℝ)|) ≤ T ^ 2) :
    1 + u.natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
  apply Nat.le_floor
  have hpos : (0 : ℝ) < 1 + |(u : ℝ)| := by positivity
  have := (Real.log_le_iff_le_exp hpos).mp h
  push_cast
  rw [Nat.cast_natAbs]
  simpa using this

theorem log_floor_exp_le_sq (T : ℝ) : Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ T ^ 2 := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
    have : 1 ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    exact_mod_cast this
  calc Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ Real.log (Real.exp (T ^ 2)) :=
        Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
    _ = T ^ 2 := Real.log_exp _

def mk_bounded_family_additive_combinatorics_sieve {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (c : Fin k → ℤ) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M k) (hg : ∀ v, D.g v = foldr_update (c v))
    (hfin : ∀ v, A.finite_step_range_condition (D.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H) : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k where
  tomatrix_step_function_data_structure := D
  parameterized_level_map v := upper_triangular_unipotent_additive_combinatorics_sieve (c v)
  cast v := by rw [hg v, char_poly_unipotent_matrix]
  one v := matrix_construction_det_one _
  fin := hfin
  H := H
  bound v := (matrix_construction_height_bound _).trans (hH v)

def mk_bounded_family_snoc {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (c : Fin k → ℤ) (g' : Matrix (Fin 2) (Fin 2) ℤ) (D' : matrix_step_filtration_foundations.matrix_step_function_data_structure A.M (k + 1))
    (hg : ∀ v : Fin k, D'.g v.castSucc = foldr_update (c v)) (hgl : D'.g (Fin.last k) = matrix_map_int_to_ring ℚ g')
    (hg' : g'.det = 1) (hfin : ∀ v, A.finite_step_range_condition (D'.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H)
    (h_apply_11 : matrix_max_abs_entry g' ≤ H) : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A (k + 1) where
  tomatrix_step_function_data_structure := D'
  parameterized_level_map := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => upper_triangular_unipotent_additive_combinatorics_sieve (c v)) g'
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hgl]
    · simp [hg v, char_poly_unipotent_matrix]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hg']
    · simp [matrix_construction_det_one]
  fin := hfin
  H := H
  bound v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using h_apply_11
    · simpa using (matrix_construction_height_bound _).trans (hH v)

theorem main_bound_exponent_80 {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) {Y : ℝ} (hY : 100 ≤ Y)
    (h_matrix_eq : (E.is_real_vector : ℝ) ≤ Y) (hD0 : 0 ≤ ∑ v, d.D (E.z v)) (hD : ∑ v, d.D (E.z v) ≤ Y)
    (one_le_h : 1 ≤ E.H) (hH : Real.log E.H ≤ Y ^ 2) : 8 * field_energy_function d E ≤ Y ^ 80 := by
  unfold field_energy_function
  have log_height_nonneg_2 : 0 ≤ Y := by linarith
  have h_rank_sum_ne_zero : (0 : ℝ) ≤ E.is_real_vector := Nat.cast_nonneg _
  have house_pow_le_pow_house : 96016 * Y ^ 5 ≤ Y ^ 80 := by
    have hundred_s_le_pow : (96016 : ℝ) ≤ Y ^ 75 := by
      have : (100 : ℝ) ^ 75 ≤ Y ^ 75 := pow_le_pow_left₀ (by norm_num) hY 75
      have h2 : (96016 : ℝ) ≤ 100 ^ 75 := by norm_num
      linarith
    have : Y ^ 80 = Y ^ 5 * Y ^ 75 := by ring
    rw [this]
    nlinarith [pow_nonneg log_height_nonneg_2 5]
  rcases Nat.eq_zero_or_pos E.is_real_vector with h0 | hpos
  · rw [h0]
    simp
    linarith [pow_nonneg log_height_nonneg_2 80]
  · have h_uniform_finrank : (1 : ℝ) ≤ E.is_real_vector := by exact_mod_cast hpos
    have height_ge_one : (1 : ℝ) ≤ E.H := by exact_mod_cast one_le_h
    have hL : Real.log (2 * E.H * E.is_real_vector)  ≤ 3 * Y ^ 2 := by
      have e : (2 : ℝ) * E.H * E.is_real_vector =    (2 * E.is_real_vector) * E.H := by ring
      rw [e, Real.log_mul (by positivity)     (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos   (show (0 : ℝ) < 2 * E.is_real_vector by positivity)
      nlinarith
    have l_pos : 0 ≤ Real.log (2 * E.H *    E.is_real_vector) :=
      Real.log_nonneg (by nlinarith)
    have step : 2 * (E.is_real_vector : ℝ) * (∑ v,   d.D (E.z v) + 2000 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector)) ≤
        2 * Y * (Y + 2000 * Y ^ 2 * (3        * Y ^ 2)) := by
      have a1 : (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤ Y ^ 2 * (3 * Y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ h_rank_sum_ne_zero  h_matrix_eq 2) hL l_pos (by positivity)
      have a2 : 0 ≤ ∑ v, d.D (E.z v) + 2000 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) := by positivity
      have a3 : ∑ v, d.D (E.z v) + 2000 * (E.is_real_vector : ℝ) ^ 2 * Real.log (2 * E.H * E.is_real_vector) ≤
          Y + 2000 * Y ^ 2 * (3 * Y ^ 2) := by nlinarith
      have := mul_le_mul h_matrix_eq a3 a2 log_height_nonneg_2
      nlinarith
    have h_r_bound_le_qy : Y ≤ Y ^ 4 := by
      have : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [pow_nonneg log_height_nonneg_2 4, pow_nonneg log_height_nonneg_2 5]

open Classical in
theorem main_existence_theorem_additive_combinatorics_sieve_3 (w : main_construction_data_additive_combinatorics_sieve) {ω : prime_weight_structure} {n : ℕ} {T ε e₁ R B τ : ℝ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → ℤ) (i j : σ) {k : ℕ} (c : Fin k → ℤ)
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) (hT : 1 ≤ T) (hk : 1 ≤ k) (nonvanishing_log_representation : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hg : ∀ v, D.g v = foldr_update (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.finite_step_range_condition (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (evasion_condition : ∀ P ∈ ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V)
    (almost_every : ∀ v, ω.weight_exception_sum_bound ε fun P => ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (g' : Matrix (Fin 2) (Fin 2) ℤ) (h_g_prime_one : g'.det = 1) (h_max_entry_bound : (matrix_max_abs_entry g' : ℝ) ≤ Real.exp (T ^ 2))
    (s' : ∀ P : Nat.Primes, OnePoint (algebraic_closure_zmod P)) (hs' : ∀ P, matrix_linear_form_apply g' (matrix_step_filtration_foundations.scaled_y0 (s' P)) = 0)
    (injective_mod_p : ω.weight_exception_sum_bound ε fun P => Function.Injective (Fin.snoc (α := fun _ => OnePoint (algebraic_closure_zmod P)) (int_to_one_point_coe P c) (s' P)))
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    (D' : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M (k + 1)) (h_g_d_bound : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (h_fixed_point : ∀ v : Fin k, D'.z v.castSucc = D.z v) (h_nm : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    (hgl : D'.g (Fin.last k) = matrix_map_int_to_ring ℚ g') (radius_bound_2 : (D'.R (Fin.last k) : ℝ) ≤ R)
    (hfl : w.A.finite_step_range_condition (D'.z (Fin.last k))) (h_analytic_4 : w.d.D (D'.z (Fin.last k)) ≤ B + R) :
    ∃ P ∈ ω.S, Function.Injective (Fin.snoc (α := fun _ => OnePoint (algebraic_closure_zmod P)) (int_to_one_point_coe P c) (s' P)) ∧
      (∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V) ∧
      (∀ v, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), valid_modular_assignment τ E V →
        dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) ∧
      (∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_one_point_coe P c v) = w.A.field_map P (D.z v)) →
        ∀ s, p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_one_point_coe P c)) z s) ^ 2) ∧
      (∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
        (∀ v, z (Fin.snoc (α := fun _ => OnePoint (algebraic_closure_zmod P)) (int_to_one_point_coe P c) (s' P) v) = w.A.field_map P (D'.z v)) → ∀ s,
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (Fin.snoc (α := fun _ => OnePoint (algebraic_closure_zmod P)) (int_to_one_point_coe P c) (s' P))) z s) ^ 2
          ≤ p_adic_norm_formula (D'.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 + 1) := by
  classical
  have hB : 0 ≤ B := (w.d.D_nonneg_witness_weighted_valuation (hfin ⟨0, hk⟩)).trans (hD ⟨0, hk⟩)
  have r_nonneg : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk⟩)
  have hε0 : 0 ≤ ε := by
    have h := injective_mod_p
    unfold prime_weight_structure.weight_exception_sum_bound at h
    exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
  have hH : ∀ v, 1 + (c v).natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := fun v => natAbs_floor_exp_bound (nonvanishing_log_representation v)
  have h_apply_11 : matrix_max_abs_entry g' ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor h_max_entry_bound
  have h_shift_value_eq : ∀ v : Fin k, D'.g v.castSucc = foldr_update (c v) := fun v => (h_g_d_bound v).trans (hg v)
  have h_frobenius : ∀ v, w.A.finite_step_range_condition (D'.z v) := fun v => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · exact hfl
    · rw [h_fixed_point v]; exact hfin v
  let E := mk_bounded_family_additive_combinatorics_sieve c D hg hfin _ hH
  let E' := mk_bounded_family_snoc c g' D' h_shift_value_eq hgl h_g_prime_one h_frobenius _ hH h_apply_11
  obtain ⟨bound_monotone_exponent, -⟩ := large_sieve_inequality_additive_combinatorics_sieve_2 w.f_prime_additive ω E
  obtain ⟨-, h_equiv_2⟩ := large_sieve_inequality_additive_combinatorics_sieve_2 w.f_prime_additive ω E'
  obtain ⟨Y, h_y_def_4⟩ : ∃ Y : ℝ, Y = (k + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← h_y_def_4] at hΛ
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have valuation_subring_integral : (0 : ℝ) ≤ T := by linarith
  have transfer_prop_a : (1 : ℝ) ≤ k + 2 := by linarith
  have hY : 100 ≤ Y := by
    rw [h_y_def_4]
    calc (100 : ℝ) = 1 * 100 := by ring
      _ ≤ (k + 2) * (R + B + T + 100) := mul_le_mul transfer_prop_a (by linarith) (by norm_num) (by linarith)
  have hTY : T ≤ Y := by
    rw [h_y_def_4]
    calc T ≤ R + B + T + 100 := by linarith
      _ ≤ (k + 2) * (R + B + T + 100) := le_mul_of_one_le_left (by linarith) transfer_prop_a
  have h_log_cubed_eq_3 : 2 * field_energy_function w.d E' / ω.Λ ≤ 1 / 4 := by
    have h_matrix_eq : (E'.is_real_vector : ℝ) ≤ Y := by
      show ((∑ v, D'.R v : ℕ) : ℝ) ≤ Y
      push_cast
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ k * R := by
        calc ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ ∑ _v : Fin k, R :=
              Finset.sum_le_sum fun v _ => by rw [h_nm v]; exact hR v
          _ = k * R := by simp
      linarith [mul_nonneg transition_matrix_existence hB, mul_nonneg transition_matrix_existence valuation_subring_integral]
    have hDs : ∑ v, w.d.D (E'.z v) ≤ Y := by
      show ∑ v, w.d.D (D'.z v) ≤ Y
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ k * B := by
        calc ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ ∑ _v : Fin k, B :=
              Finset.sum_le_sum fun v _ => by rw [h_fixed_point v]; exact hD v
          _ = k * B := by simp
      linarith [mul_nonneg transition_matrix_existence r_nonneg, mul_nonneg transition_matrix_existence valuation_subring_integral]
    have hD0 : 0 ≤ ∑ v, w.d.D (E'.z v) := Finset.sum_nonneg fun v _ => w.d.D_nonneg_witness_weighted_valuation (h_frobenius v)
    have one_le_h : 1 ≤ E'.H := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    have h_log_bound_9 : Real.log E'.H ≤ Y ^ 2 := (log_floor_exp_le_sq T).trans (pow_le_pow_left₀ valuation_subring_integral hTY 2)
    have z_sub_x_ne_zero := main_bound_exponent_80 E' hY h_matrix_eq hD0 hDs one_le_h h_log_bound_9
    have h_norm_nonzero := ω.h_lambda_positive
    rw [div_le_iff₀ h_norm_nonzero]
    linarith
  clear hΛ
  have cubic_diophantine_bound_for_helper_fn := ((injective_mod_p.tower_le_prod ω (ω.weight_condition_finset_sum Finset.univ (fun _ => ε) _ fun v _ => almost_every v)).tower_le_prod ω h_equiv_2).tower_le_prod ω
    (ω.zero_of_all evasion_condition)
  have hsum : ε + ∑ _v : Fin k, ε + 2 * field_energy_function w.d E' / ω.Λ + 0 < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨P, hP, ⟨⟨hinj, h_membership⟩, h_cubic_bound_13⟩, h_exists_result⟩ := cubic_diophantine_bound_for_helper_fn.exists ω hsum
  have hnd : Function.Injective (int_to_one_point_coe P c) := by
    intro a a' h
    have := @hinj a.castSucc a'.castSucc (by simpa using h)
    exact Fin.castSucc_injective _ this
  have height_zero_one_bound_2 : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  refine ⟨P, hP, hinj, h_exists_result, fun v E hE => h_membership v (Finset.mem_univ v) E hE, ?_, ?_⟩
  · intro z hz s
    exact bound_monotone_exponent P (int_to_one_point_coe P c) hnd (fun v => matrix_construction_vanishing P (c v)) z hz s (0, 1) height_zero_one_bound_2
  · intro z hz s
    refine h_cubic_bound_13 _ hinj (fun v => ?_) z hz s (0, 1) height_zero_one_bound_2
    refine Fin.lastCases ?_ (fun v => ?_) v
    · show matrix_linear_form_apply (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => upper_triangular_unipotent_additive_combinatorics_sieve (c v)) g' (Fin.last k)) _ = 0
      simpa using hs' P
    · show matrix_linear_form_apply (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => upper_triangular_unipotent_additive_combinatorics_sieve (c v)) g' v.castSucc) _ = 0
      simpa [int_to_one_point_coe] using matrix_construction_vanishing P (c v)

end additive_combinatorics_sieve
