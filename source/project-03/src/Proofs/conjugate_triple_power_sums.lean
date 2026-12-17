import Proofs.unit_root_quadratic_positivity
import Proofs.dominant_roots_conjugate

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem conjugate_triple_existence (hinj : Function.Injective β)
    (hq : multiplicative_independence_height_and_lattice_definitions β)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (max_abs_char_root β : ℂ))
    (h_bound_6 : (Q i₀).natDegree = max_polynomial_degree β Q) (hj : j ∈ dominant_roots_indices β)
    (sieve_bound : β j ≠ (max_abs_char_root β : ℂ)) (h_nat_degree_eq_7 : (Q j).natDegree = max_polynomial_degree β Q)
    (he : 1 ≤ max_polynomial_degree β Q) (hD : total_degree_plus_one β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ dominant_roots_indices β = {i₀, j, j'} ∧ max_polynomial_degree β Q = 1 := by
  classical
  obtain ⟨independent_on_Z, -⟩ :=
    degree_bound_and_parity hinj hq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hi₀ h_bound_6 hj sieve_bound h_nat_degree_eq_7
  have he1 : max_polynomial_degree β Q = 1 := by omega
  obtain ⟨j', h_j_ne_zero, h_nonvanish_3⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat j
  have hji : j ≠ i₀ := fun h => sieve_bound (h ▸ hi₀)
  have h_j_ne_i : j' ≠ i₀ := by
    intro h
    apply sieve_bound
    have h2 := congrArg (starRingEnd ℂ) (h_j_ne_zero.symm.trans (congrArg β h))
    rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
    exact h2
  have h_lt_2 : j' ≠ j := fun h =>
    nonreal_root_conjugate hinj hq hi₀ hj hji (by rw [← h_j_ne_zero, h])
  have comm_condition : j' ∈ dominant_roots_indices β := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [h_j_ne_zero, Complex.norm_conj]
    exact (Finset.mem_filter.1 hj).2
  have h_root_in_set := root_in_special_set hi₀
  have h_deriv_degree_le : (Q j').natDegree = (Q j).natDegree := by
    rw [h_nonvanish_3, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hsub : ({i₀, j, j'} : Finset (Fin s)) ⊆ dominant_roots_indices β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h_root_in_set, hj, comm_condition]
  have hsum : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [hji.symm, h_j_ne_i.symm]), Finset.sum_pair h_lt_2.symm, h_deriv_degree_le]
    omega
  have heq : dominant_roots_indices β = {i₀, j, j'} := by
    refine (Finset.Subset.antisymm hsub fun i hi => ?_).symm
    by_contra hiS
    have h1 : ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
        total_degree_plus_one β Q := Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
    rw [Finset.sum_insert hiS, hsum, hD] at h1
    omega
  exact ⟨j', h_j_ne_zero, h_nonvanish_3, hji, h_j_ne_i, h_lt_2, heq, he1⟩

theorem real_part_sum_conjugate_triple {i₀ j j' : Fin s} (hji : j ≠ i₀) (h_j_ne_i : j' ≠ i₀) (h_lt_2 : j' ≠ j)
    (T : Fin s → ℂ) (hT : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [hji.symm, h_j_ne_i.symm]), Finset.sum_pair h_lt_2.symm, hT,
    Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem eval_degree_one_polynomial_quadratic_field_height_bounds {P : ℂ[X]} (hP : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

theorem power_sum_formula_degree_one {i₀ j j' : Fin s} (hρ : max_abs_char_root β ≠ 0)
    (hi₀ : β i₀ = (max_abs_char_root β : ℂ)) (h_j_ne_zero : β j' = starRingEnd ℂ (β j))
    (h_nonvanish_3 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_j_ne_i : j' ≠ i₀) (h_lt_2 : j' ≠ j)
    (hdom : dominant_roots_indices β = {i₀, j, j'}) (h₀ : (Q i₀).natDegree ≤ 1)
    (hj1 : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    dominant_term_real_part β Q x m = max_abs_char_root β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / max_abs_char_root β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / max_abs_char_root β) ^ m).re)) := by
  set ρ := max_abs_char_root β with h_rho_def_3
  have h_teichmuller_mem : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_beta_eq : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_teichmuller_mem]
  have h_map_one : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have h_eval_eq_9 : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [h_nonvanish_3, h_j_ne_zero, eval_degree_one_polynomial_quadratic_field_height_bounds h_map_one, eval_degree_one_polynomial_quadratic_field_height_bounds hj1, coeff_map,
      coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold dominant_term_real_part
  rw [hdom]
  refine (real_part_sum_conjugate_triple hji h_j_ne_i h_lt_2 (fun i => (Q i).eval (x : ℂ) * β i ^ m) h_eval_eq_9).trans ?_
  simp only [hi₀, h_beta_eq, eval_degree_one_polynomial_quadratic_field_height_bounds h₀, eval_degree_one_polynomial_quadratic_field_height_bounds hj1, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem power_sum_formula_max_degree_one {i₀ j j' : Fin s} (hρ : max_abs_char_root β ≠ 0)
    (hi₀ : β i₀ = (max_abs_char_root β : ℂ)) (h_j_ne_zero : β j' = starRingEnd ℂ (β j))
    (h_nonvanish_3 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_j_ne_i : j' ≠ i₀) (h_lt_2 : j' ≠ j)
    (hdom : dominant_roots_indices β = {i₀, j, j'}) (he1 : max_polynomial_degree β Q = 1) (m : ℕ) :
    leading_coeff_dominant_sum β Q m = max_abs_char_root β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / max_abs_char_root β) ^ m).re) := by
  set ρ := max_abs_char_root β with h_rho_def_3
  have h_teichmuller_mem : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_beta_eq : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_teichmuller_mem]
  have h_eval_eq_9 : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [h_nonvanish_3, h_j_ne_zero, coeff_map, map_mul, map_pow]
  unfold leading_coeff_dominant_sum
  rw [hdom, he1]
  refine (real_part_sum_conjugate_triple hji h_j_ne_i h_lt_2 (fun i => (Q i).coeff 1 * β i ^ m) h_eval_eq_9).trans ?_
  simp only [hi₀, h_beta_eq, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem degree_six_nonreal_quadratic_irrationality (hinj : Function.Injective β) (hq : multiplicative_independence_height_and_lattice_definitions β)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (max_abs_char_root β : ℂ))
    (h_bound_6 : (Q i₀).natDegree = max_polynomial_degree β Q) (hj : j ∈ dominant_roots_indices β)
    (sieve_bound : β j ≠ (max_abs_char_root β : ℂ)) (h_nat_degree_eq_7 : (Q j).natDegree = max_polynomial_degree β Q)
    (he : 1 ≤ max_polynomial_degree β Q) (hD : total_degree_plus_one β Q = 6)
    (asymptotic_coefficient_limit : ¬c_special_form 7 β Q) (hst : ¬eventually_nonneg_dominant β Q) (h_log_nonneg_19 : ¬some_negative_dominant β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / max_abs_char_root β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / max_abs_char_root β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), dominant_term_real_part β Q x m = max_abs_char_root β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / max_abs_char_root β) ^ m / z).re) +
            -2 * c.im * ((β j / max_abs_char_root β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  obtain ⟨j', h_j_ne_zero, h_nonvanish_3, hji, h_j_ne_i, h_lt_2, hdom, he1⟩ :=
    conjugate_triple_existence hinj hq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hi₀ h_bound_6 hj sieve_bound h_nat_degree_eq_7 he hD
  have h_delta_bound_4 : max_abs_char_root β ≠ 0 := fun h => hq.1 i₀ (by rw [hi₀, h, Complex.ofReal_zero])
  have rho_pos : 0 < max_abs_char_root β := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm h_delta_bound_4)
  have h_mult_formula := power_sum_formula_degree_one h_delta_bound_4 hi₀ h_j_ne_zero h_nonvanish_3 hji h_j_ne_i h_lt_2 hdom
    (h_bound_6.trans he1).le (h_nat_degree_eq_7.trans he1).le
  have hlead := power_sum_formula_max_degree_one h_delta_bound_4 hi₀ h_j_ne_zero h_nonvanish_3 hji h_j_ne_i h_lt_2 hdom he1
  set ρ := max_abs_char_root β with h_rho_def_3
  set l := β j / (ρ : ℂ) with hl
  obtain ⟨i', nonvanishing_persists, h_nonvanishing_5⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat i₀
  have hi' : i' = i₀ := hinj (by rw [nonvanishing_persists, hi₀, Complex.conj_ofReal])
  have finrank_eq_3 : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by rw [← h_nonvanishing_5, hi']
  have hb1 : (Q j).coeff 1 ≠ 0 := by
    have h_good_pair : (Q j).natDegree = 1 := h_nat_degree_eq_7.trans he1
    have h_coeff_ne_zero_6 : Q j ≠ 0 := fun h => by simp [h] at h_good_pair
    have h1 := leadingCoeff_ne_zero.mpr h_coeff_ne_zero_6
    rwa [leadingCoeff, h_good_pair] at h1
  have l_ne_one : ‖l‖ = 1 := by
    rw [hl, norm_div, (Finset.mem_filter.1 hj).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos rho_pos, div_self h_delta_bound_4]
  have hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1 := by
    intro n hn
    rw [hl, ← hi₀]
    exact hq.2 j i₀ hji n hn
  have hnl : ∀ m : ℕ, 0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    intro m
    have h1 : 0 ≤ leading_coeff_dominant_sum β Q m := not_lt.mp fun h => h_log_nonneg_19 ⟨m, h⟩
    rw [hlead m] at h1
    exact (mul_nonneg_iff_of_pos_left (pow_pos rho_pos m)).mp h1
  have hA : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    refine le_antisymm ?_ (unit_root_real_part_inequality l_ne_one hlr hnl)
    by_contra hlt
    obtain ⟨X, hX⟩ := quadratic_form_positivity_exponential_and_computability_lemmas (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) l_ne_one (not_le.mp hlt)
    exact hst ⟨X, fun x hx m => by
      rw [h_mult_formula x m]
      exact mul_nonneg (pow_nonneg rho_pos.le m) (hX x hx m)⟩
  refine ⟨j', h_j_ne_zero, h_nonvanish_3, finrank_eq_3, hb1, hA, l_ne_one, hlr, fun A z c ha_def_2 hz hc => ?_⟩
  have number_field_height_bound_main : ‖(Q j).coeff 1‖ = A / 2 := by rw [ha_def_2, hA]; ring
  have h_num_ne_zero : 0 < A := by
    rw [ha_def_2, hA]
    exact mul_pos two_pos (norm_pos_iff.mpr hb1)
  have h_chart_def : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_num_ne_zero.ne'
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  have coordinate_satisfies_H : ‖z‖ = 1 := by
    rw [hz, norm_div, norm_mul, h2n, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h_num_ne_zero, number_field_height_bound_main]
    field_simp
  have norm_nonneg_z : z ≠ 0 := fun h => by rw [h, norm_zero] at coordinate_satisfies_H; exact zero_ne_one coordinate_satisfies_H
  have h_place_height_2 : (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', number_field_height_bound_main, Complex.ofReal_pow]
  have h_exp_size_zero : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
          rw [hz]; ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [h_place_height_2]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
          rw [div_eq_iff h_chart_def]
          push_cast
          ring
  have h_degree_cond : ∀ (x : ℝ) (m : ℕ), dominant_term_real_part β Q x m = ρ ^ m *
      ((A * x + -2 * c.re) * (1 - (l ^ m / z).re) + -2 * c.im * (l ^ m / z).im +
        (((Q i₀).coeff 0).re + 2 * c.re)) := by
    intro x m
    have e1 : (Q j).coeff 1 * l ^ m = ((Q j).coeff 1 * z) * (l ^ m / z) := by field_simp
    have e0 : (Q j).coeff 0 * l ^ m = ((Q j).coeff 0 * z) * (l ^ m / z) := by field_simp
    rw [h_mult_formula x m, e1, e0, h_exp_size_zero, ← hc, Complex.re_ofReal_mul, Complex.mul_re, ← ha_def_2]
    ring
  have hw : ∀ m : ℕ, ‖l ^ m / z‖ = 1 := fun m => by
    rw [norm_div, norm_pow, l_ne_one, one_pow, coordinate_satisfies_H, div_one]
  have hstab : ¬(0 < ((Q i₀).coeff 0).re + 2 * c.re ∨
      (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ -2 * c.im = 0)) := by
    intro hg
    obtain ⟨X, hX⟩ := exists_lower_bound_trig_expression (C := -2 * c.re) h_num_ne_zero hg
    refine hst ⟨X, fun x hx m => ?_⟩
    have hw0 : l ^ m / z ≠ 0 := fun h => by
      have := hw m
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hcos := Complex.cos_arg hw0
    have s_in_open_unit_ball := Complex.sin_arg (l ^ m / z)
    rw [hw m, div_one] at hcos s_in_open_unit_ball
    rw [h_degree_cond x m]
    refine mul_nonneg (pow_nonneg rho_pos.le m) ?_
    have h1 := hX x hx (Complex.arg (l ^ m / z))
    rwa [hcos, s_in_open_unit_ball] at h1
  refine ⟨coordinate_satisfies_H, h_num_ne_zero, ?_, h_degree_cond⟩
  rcases lt_trichotomy (((Q i₀).coeff 0).re + 2 * c.re) 0 with hg | hg | hg
  · exact Or.inl hg
  · refine Or.inr ⟨hg, not_lt.mp fun h7 => ?_⟩
    rcases eq_or_ne (-2 * c.im) 0 with hB | hB
    · exact hstab (Or.inr ⟨hg, hB⟩)
    · exact asymptotic_coefficient_limit ⟨l, z, A, -2 * c.im, -2 * c.re, l_ne_one, coordinate_satisfies_H, h_num_ne_zero, abs_pos.mpr hB, h7,
        fun x m => by rw [h_degree_cond x m, hg, add_zero]⟩
  · exact absurd (Or.inl hg) hstab

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
