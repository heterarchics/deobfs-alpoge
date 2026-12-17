import Proofs.elliptic_curve_height_bound

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace height_lower_bound_existence_holds

theorem prime_ideal_power_divisibility_prime_ideal_and_kaehler_divisibility {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (h : ((2 ^ k * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P) :
    ((2 * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P := by
  have hd : 2 ^ k * (16 * 2 ^ k - 1) ∣ (2 * (16 * 2 ^ k - 1)) ^ k := by
    rw [mul_pow]
    exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  obtain ⟨c, hc⟩ := hd
  apply hP.mem_of_pow_mem k
  rw [← Nat.cast_pow, hc, Nat.cast_mul]
  exact P.mul_mem_right _ h

theorem kaehler_differential_valuation_subring {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}
    (O : ValuationSubring F) (c x : Fin g → F)
    (h : ∀ i, ∃ a ∈ O, ∃ u : Fˣ, c i • KaehlerDifferential.D K F (x i) =
      a • (u : F)⁻¹ • KaehlerDifferential.D K F u) :
    kaehler_form_in_subring O 1
      ((∏ i, c i) • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D K F (x i)) := by
  choose a ha u hu using h
  refine ⟨1, fun _ => ∏ i, a i, fun _ => u, fun _ => prod_mem fun i _ => ha i, ?_⟩
  rw [one_smul, Fin.sum_univ_one, ← AlternatingMap.map_smul_univ,
    ← AlternatingMap.map_smul_univ]
  congr 1
  funext i
  exact hu i

end height_lower_bound_existence_holds

theorem dual_conjecture_height_bound_implication : dual_conjecture_implication_chain := by
  intro C h_intro_vars_4 theta_spanning h_intro_var_6 h_change_vars height_with_unity_prepended hLog h_growth_lower_bound_2 prime_factors_finset hPow K hK g a C' hg ha
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = max a 0 := ⟨_, rfl⟩
  have h_idempotent_6 : a ≤ a' := ha' ▸ le_max_left _ _
  have ha0 : 0 ≤ a' := ha' ▸ le_max_right _ _
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨δ, h_det_eq_7⟩ : ∃ δ : ℝ, δ = g / 2 - a' := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have : a' < g / 2 := ha' ▸ max_lt ha (by positivity)
    linarith
  obtain ⟨ε, set_eps⟩ : ∃ ε : ℝ, ε = δ / g := ⟨_, rfl⟩
  have hε : 0 < ε := set_eps ▸ div_pos hδ hg'
  have h_coeff_eq_5 : (g : ℝ) * ε = δ := by rw [set_eps]; field_simp
  obtain ⟨kernel_zero_submodule, degree_upper_bound, kernel_zero_sub⟩ := h_change_vars ε hε
  obtain ⟨d, h_diff_def⟩ : ∃ d : ℝ, d = finrank ℚ K := ⟨_, rfl⟩
  have hd : 0 < d := by rw [h_diff_def]; exact_mod_cast Module.finrank_pos
  obtain ⟨D, hd_def⟩ : ∃ D : ℝ, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hd_def, ← Int.cast_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨B, b_def⟩ :
      ∃ B : ℝ, B = a' * (Real.log 32 + D / d) + C' + g / 2 * Real.log (2 * kernel_zero_submodule) :=
    ⟨_, rfl⟩
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / (δ / 2 * Real.log 2)) 1)
  have from_membership : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have transition_matrix_existence : k ≠ 0 := by rintro rfl; norm_num at from_membership
  obtain ⟨T, ht_def⟩ : ∃ T : ℝ, T = k * Real.log 2 := ⟨_, rfl⟩
  have h_orthogonal_6 : B < δ / 2 * T := by
    have h2 : 0 < δ / 2 * Real.log 2 := by positivity
    have := (div_lt_iff₀ h2).1 (lt_of_le_of_lt (le_max_left _ _) hk)
    rw [ht_def]; linarith
  set t : ℕ := 2 ^ k with t_def
  have ht : 0 < t := by positivity
  obtain ⟨A, x, y, hdim, hgen, cone_satisfaction_2⟩ := hPow K t g ht
  obtain ⟨S, hS, h_finite_support_3⟩ := prime_factors_finset K (2 * (16 * t - 1)) (by omega)
  have h_height_bound_25 : ∀ w ∉ S, A.galois_triviality_on_torsion w := fun w hw =>
    cone_satisfaction_2 w fun hm => hS w hw (height_lower_bound_existence_holds.prime_ideal_power_divisibility_prime_ideal_and_kaehler_divisibility w.asIdeal w.isPrime transition_matrix_existence hm)
  obtain ⟨-, m0, -, -⟩ := theta_spanning K A
  obtain ⟨m, h_deriv_on_ratfunc, unitary_inverse_product, height_bound_4⟩ := height_with_unity_prepended K A.functionField_abelian_scheme_morphisms A.dim t x y
    (fun j => (m0.coord j : A.functionField_abelian_scheme_morphisms)) hgen m0.isTranscendenceBasis.1
  obtain ⟨V, h_eval_2⟩ : ∃ V : ℝ, V = (2 * (kernel_zero_submodule * (t : ℝ) ^ (ε - 1))) ^ A.dim := ⟨_, rfl⟩
  have log_bound_4 : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : 0 < 2 * (kernel_zero_submodule * (t : ℝ) ^ (ε - 1)) :=
    mul_pos two_pos (mul_pos degree_upper_bound (Real.rpow_pos_of_pos log_bound_4 _))
  have hV : 0 < V := h_eval_2 ▸ pow_pos hbase _
  have prime_spec : (2 * ENNReal.ofReal (kernel_zero_submodule * (t : ℝ) ^ (ε - 1))) ^ A.dim = ENNReal.ofReal V := by
    rw [h_eval_2, ENNReal.ofReal_pow hbase.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  have gauss_theta_result : ∀ s, m.embedding_weight_integral s ≤ ENNReal.ofReal V := by
    intro s
    rw [← prime_spec]
    refine (height_bound_4 s).2.trans ?_
    gcongr
    exact kernel_zero_sub t ht
  have hreg : m.place_good_condition := fun s =>
    ⟨(height_bound_4 s).1, lt_of_le_of_lt (gauss_theta_result s) ENNReal.ofReal_lt_top⟩
  have nonvanishing_log_representation : ∀ O : ValuationSubring A.functionField_abelian_scheme_morphisms,
      kaehler_form_in_subring O 1 (m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms) := by
    intro O
    simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, Algebra.algebraMap_self_apply, h_deriv_on_ratfunc, unitary_inverse_product]
    exact height_lower_bound_existence_holds.kaehler_differential_valuation_subring O _ _ fun i =>
      hLog K A.functionField_abelian_scheme_morphisms O t (x i) (y i) (hgen.1 i)
  have hab := h_growth_lower_bound_2 K A.functionField_abelian_scheme_morphisms A.dim m V hV gauss_theta_result nonvanishing_log_representation
  obtain ⟨h, hh, third_component⟩ := h_intro_var_6 K A m hreg
  rw [hh] at hab
  have hab' : d * (-Real.log V / 2) ≤ d * h := by rw [h_diff_def]; exact_mod_cast hab
  have ideal_restriction_norm_bound : -Real.log V / 2 ≤ h := le_of_mul_le_mul_left hab' hd
  have kernel_nonzero : (height_spectrum_set m).Nonempty := ⟨_, h_intro_vars_4 0 K A S h_height_bound_25 m hreg⟩
  have hst : h ≤ minimal_height_neron_group_law_main_theorems m := le_csInf kernel_nonzero fun H hH => third_component H hH
  refine ⟨A, S, m, hdim, h_height_bound_25, hreg, ?_⟩
  rw [← h_diff_def, ← hd_def]
  rw [← h_diff_def] at h_finite_support_3
  set symmetric_positive_definite_imaginary := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) with pure_shimura_hypothesis
  have sum_log_nonneg : 0 ≤ symmetric_positive_definite_imaginary := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have h_log_eq_t : Real.log t = T := by
    rw [ht_def, t_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn : Real.log ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ Real.log 32 + T := by
    have hnle : ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ 32 * (t : ℝ) := by
      have : 2 * (16 * t - 1) ≤ 32 * t := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 * (16 * t - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (16 * t - 1) := by omega
      exact_mod_cast this
    calc _ ≤ Real.log (32 * (t : ℝ)) := Real.log_le_log hnpos hnle
      _ = Real.log 32 + T := by rw [Real.log_mul (by norm_num) log_bound_4.ne', h_log_eq_t]
  have log_measure_bound : Real.log V = g * (Real.log (2 * kernel_zero_submodule) + (ε - 1) * T) := by
    rw [h_eval_2, Real.log_pow, hdim, Real.log_mul two_ne_zero (ne_of_gt (mul_pos degree_upper_bound
      (Real.rpow_pos_of_pos log_bound_4 _))), Real.log_mul degree_upper_bound.ne' (Real.rpow_pos_of_pos log_bound_4 _).ne',
      Real.log_rpow log_bound_4, h_log_eq_t, Real.log_mul two_ne_zero degree_upper_bound.ne']
    ring
  have key : -Real.log V / 2 = a' * T + δ / 2 * T - g / 2 * Real.log (2 * kernel_zero_submodule) := by
    rw [log_measure_bound]
    linear_combination (-T) * h_det_eq_7 + (-T / 2) * h_coeff_eq_5
  have h_log_height_nonneg_4 : 0 ≤ (symmetric_positive_definite_imaginary + D) / d := div_nonneg (by linarith) hd.le
  have hS1 : symmetric_positive_definite_imaginary / d ≤ Real.log 32 + T := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hn hd.le
    linarith
  have hX : (symmetric_positive_definite_imaginary + D) / d ≤ Real.log 32 + T + D / d := by rw [add_div]; linarith
  have h1 : a * ((symmetric_positive_definite_imaginary + D) / d) ≤ a' * ((symmetric_positive_definite_imaginary + D) / d) := mul_le_mul_of_nonneg_right h_idempotent_6 h_log_height_nonneg_4
  have h2 : a' * ((symmetric_positive_definite_imaginary + D) / d) ≤ a' * (Real.log 32 + T + D / d) :=
    mul_le_mul_of_nonneg_left hX ha0
  have h3 : a' * (Real.log 32 + T + D / d) + C' = a' * T + B - g / 2 * Real.log (2 * kernel_zero_submodule) := by
    rw [b_def]; ring
  linarith

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
