import Proofs.degree_bound_computability
import Proofs.schwarz_lemma_bound_2
import Proofs.height_automorphism_invariance
import Proofs.integer_root_embedding_bound
import Proofs.number_field_embedding_bound

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

theorem coeff_bound_eval_bound {K : Type} [Field K] {k B : ℕ} (P : K[X])
    (total_coeff_degree : P.natDegree ≤ k) (hP : ∀ j, bounded_integral_element_height_and_lattice_definitions ((B : ℝ) + 1) (P.coeff j)) (m : ℕ) :
    bounded_integral_element_height_and_lattice_definitions ((k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k) (P.eval (m : K)) := by
  have hsum : P.eval (m : K) = ∑ j ∈ Finset.range (k + 1), P.coeff j * (m : K) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le total_coeff_degree) _
  refine ⟨?_, fun σ => ?_⟩
  · rw [hsum]
    exact IsIntegral.sum _ fun j _ => (hP j).1.mul ((isIntegral_natCast m).pow j)
  · rw [hsum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have log_height_bound_2 : ∀ j ∈ Finset.range (k + 1),
        ‖σ (P.coeff j * (m : K) ^ j)‖ ≤ ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k := by
      intro j hj
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h2 : (m : ℝ) ^ j ≤ ((m : ℝ) + 1) ^ k :=
        (pow_le_pow_left₀ hm0 (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      exact mul_le_mul ((hP j).2 σ) h2 (by positivity) (by positivity)
    refine (Finset.sum_le_sum log_height_bound_2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

theorem number_field_embedding_lower_bound_exponential_and_computability_lemmas {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {X : ℝ} {x : K} (hX : 1 ≤ X) (hx : bounded_integral_element_height_and_lattice_definitions X x) (hx0 : x ≠ 0) :
    (X ^ Module.finrank ℚ K)⁻¹ ≤ ‖σ x‖ := by
  have hL := number_field_embedding_lower_bound_instance K σ x hx0
  have hH : height_with_unity_prepended ![x] ≤ Real.log X :=
    log_bound_on_algebraic_elements_main K 1 X ![x] hX fun j => by fin_cases j; simpa using hx
  refine le_trans ?_ hL
  rw [← Real.exp_log (by positivity : (0 : ℝ) < X ^ Module.finrank ℚ K), ← Real.exp_neg,
    Real.log_pow]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)))

theorem polynomial_vs_exponential_growth {c K₀ E G m : ℕ} (hG : 0 < G)
    (hm : 4 * G * (K₀ * c * (4 * G) ^ E * E.factorial) + 1 ≤ m) :
    (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E < Real.exp (m / (2 * G)) := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  set M : ℝ := (K₀ : ℝ) * c * (4 * G) ^ E * E.factorial with matrix_def_proof
  have omega1_relation : 0 ≤ M := by positivity
  have h_abs_m_eq : 4 * G * M + 1 ≤ (m : ℝ) := by
    rw [matrix_def_proof]
    exact_mod_cast hm
  have hx : 0 ≤ ((m : ℝ) + 1) / (4 * G) := by positivity
  have house_pow_le_pow_house := Real.pow_div_factorial_le_exp _ hx E
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at house_pow_le_pow_house
  have h1 : (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E ≤ M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    have h0 : (0 : ℝ) ≤ (K₀ : ℝ) * c := by positivity
    calc (K₀ : ℝ) * c * ((m : ℝ) + 1) ^ E
        ≤ (K₀ : ℝ) * c * (Real.exp (((m : ℝ) + 1) / (4 * G)) * ((4 * G) ^ E * E.factorial)) :=
          mul_le_mul_of_nonneg_left house_pow_le_pow_house h0
      _ = M * Real.exp (((m : ℝ) + 1) / (4 * G)) := by rw [matrix_def_proof]; ring
  have h2 : M < Real.exp (((m : ℝ) - 1) / (4 * G)) := by
    have h3 : M ≤ ((m : ℝ) - 1) / (4 * G) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [Real.add_one_le_exp (((m : ℝ) - 1) / (4 * G))]
  have h4 : Real.exp ((m : ℝ) / (2 * G)) =
      Real.exp (((m : ℝ) - 1) / (4 * G)) * Real.exp (((m : ℝ) + 1) / (4 * G)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [h4]
  exact h1.trans_lt (mul_lt_mul_of_pos_right h2 (Real.exp_pos _))

theorem factorial_bound_coefficient {d k B : ℕ} (hd : d ≤ k.factorial) :
    bound_d_h d (B + 1) ≤ binomial_coefficient_bound_exponential_and_computability_lemmas k B := by
  unfold binomial_coefficient_bound_exponential_and_computability_lemmas bound_d_h
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hd))

theorem positivity_exponential_and_computability_lemmas (k B : ℕ) : 0 < binomial_coefficient_bound_exponential_and_computability_lemmas k B := by
  unfold binomial_coefficient_bound_exponential_and_computability_lemmas bound_d_h
  positivity

theorem sprung_dominant_term_inequality {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : infinite_place_bound_uniform A) (hC : uniform_discriminant_bound_height_and_lattice_definitions_3 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {k B n : ℕ}
    (α : Fin n → K) (P : Fin n → K[X]) (hnk : n ≤ k) (h_log_le_linear : Module.finrank ℚ K ≤ k.factorial)
    (hα : multiplicative_independence_height_and_lattice_definitions α) (hP0 : ∀ i, P i ≠ 0) (total_coeff_degree : ∀ i, (P i).natDegree ≤ k)
    (card_le_g_pow : ∀ i, bounded_integral_element_height_and_lattice_definitions ((B : ℝ) + 1) (α i))
    (theta_in_nonunits : ∀ i j, bounded_integral_element_height_and_lattice_definitions ((B : ℝ) + 1) ((P i).coeff j)) {R : ℝ}
    (hR : ∃ i, ‖σ (α i)‖ = R) (h_eventually_bound : ∀ i, ‖σ (α i)‖ ≤ R) (m : ℕ)
    (hm : total_degree_bound_exponential_and_computability_lemmas A C k B ≤ m) :
    ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ <
      ‖∑ i ∈ Finset.univ.filter (fun i => ‖σ (α i)‖ = R),
        σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hR
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have r_nonneg : 0 < R := hi₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 i₀))
  set G := binomial_coefficient_bound_exponential_and_computability_lemmas k B with h_zero
  have norm_pos_x : 0 < G := positivity_exponential_and_computability_lemmas k B
  have h_min_spec : (0 : ℝ) < G := by exact_mod_cast norm_pos_x
  set X : ℝ := (k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k with h_ratio_quantity_eq
  have hX1 : 1 ≤ X := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hB1) h2
  have h_not_in_ideal_2 : ∀ i, bounded_integral_element_height_and_lattice_definitions X ((P i).eval (m : K)) := fun i =>
    coeff_bound_eval_bound (P i) (total_coeff_degree i) (theta_in_nonunits i) m
  have exp_inv_level_two : B + 4 ≤ m := le_trans (by unfold total_degree_bound_exponential_and_computability_lemmas; omega) hm
  have p_eq_maximal_ideal : ∀ i, (P i).eval (m : K) ≠ 0 := by
    intro i h
    have bounded_integral_power_and_root := integer_root_bounded_by_coefficients K ((B : ℝ) + 1) (P i) (hP0 i) hB1 (theta_in_nonunits i) (m : ℤ)
      (by simpa using h)
    rw [Int.cast_natCast, abs_of_nonneg hm0] at bounded_integral_power_and_root
    have h_abs_m_eq : (B : ℝ) + 4 ≤ m := by exact_mod_cast exp_inv_level_two
    linarith
  have h_approx_bound_11 : ∀ i, log_height_single_element (α i) ≤ ((B + 1 : ℕ) : ℝ) := by
    intro i
    have h := log_bound_on_algebraic_elements_main K 1 ((B : ℝ) + 1) ![α i] hB1 fun j => by
      fin_cases j; simpa using card_le_g_pow i
    have nonvanishing_log_representation := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    unfold log_height_single_element
    push_cast
    linarith
  have h_dim_bound_7 : (bound_d_h (Module.finrank ℚ K) (B + 1) : ℝ) ≤ G := by
    exact_mod_cast factorial_bound_coefficient h_log_le_linear
  have log_height_bound_2 : ∀ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ X * ((1 - 1 / (G : ℝ)) * R) ^ m := by
    intro i hi
    have kernel_nonzero : ¬ ‖σ (α i)‖ = R := (Finset.mem_filter.mp hi).2
    have hlt : ‖σ (α i)‖ < ‖σ (α i₀)‖ := hi₀ ▸ lt_of_le_of_ne (h_eventually_bound i) kernel_nonzero
    have sieve_nonzero_cond := height_ratio_bound_conclusion K σ τ hστ (α i) (α i₀) (B + 1) (hα.1 i) (hα.1 i₀) (h_approx_bound_11 i)
      (h_approx_bound_11 i₀) hlt
    rw [hi₀] at sieve_nonzero_cond
    have h_min_gap : ‖σ (α i)‖ ≤ (1 - 1 / (G : ℝ)) * R :=
      sieve_nonzero_cond.trans (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (one_div_le_one_div_of_le
          (Nat.cast_pos.mpr (by unfold bound_d_h; positivity)) h_dim_bound_7) 1) r_nonneg.le)
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((h_not_in_ideal_2 i).2 σ) (pow_le_pow_left₀ (norm_nonneg _) h_min_gap m) (by positivity)
      (by linarith)
  have wronskian_valuation_bounds_2 : 0 ≤ 1 - 1 / (G : ℝ) := by
    rw [sub_nonneg, div_le_one h_min_spec]
    exact_mod_cast norm_pos_x
  have h_lower_bound_13 : (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / (G : ℝ)) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ wronskian_valuation_bounds_2 (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h_prod_bound_2 : ‖∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
      σ ((P i).eval (m : K)) * σ (α i) ^ m‖ ≤ k * X * Real.exp (-(m / G)) * R ^ m := by
    have hcard : ((Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card : ℝ) ≤ k := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R),
            ‖σ ((P i).eval (m : K)) * σ (α i) ^ m‖ := norm_sum_le _ _
      _ ≤ (Finset.univ.filter (fun i => ¬ ‖σ (α i)‖ = R)).card •
            (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := Finset.sum_le_card_nsmul _ _ _ log_height_bound_2
      _ ≤ k * (X * ((1 - 1 / (G : ℝ)) * R) ^ m) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ k * (X * (Real.exp (-(m / G)) * R ^ m)) := by
          rw [mul_pow]
          gcongr
      _ = k * X * Real.exp (-(m / G)) * R ^ m := by ring
  have v_le_bound_expr : (k : ℝ) * X ^ (k.factorial + 1) < Real.exp (m / (2 * G)) := by
    have coefficients_realizable_as_mvpolynomials : 4 * G * (k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) *
        (4 * G) ^ (k * (k.factorial + 1)) * (k * (k.factorial + 1)).factorial) + 1 ≤ m :=
      le_trans (by rw [h_zero]; unfold total_degree_bound_exponential_and_computability_lemmas composite_product_bound; omega) hm
    have h := polynomial_vs_exponential_growth (c := ((k + 1) * (B + 1)) ^ (k.factorial + 1)) (K₀ := k)
      (E := k * (k.factorial + 1)) norm_pos_x coefficients_realizable_as_mvpolynomials
    have h_homogeneous_4 : X ^ (k.factorial + 1) = (((k + 1) * (B + 1)) ^ (k.factorial + 1) : ℕ) *
        ((m : ℝ) + 1) ^ (k * (k.factorial + 1)) := by
      rw [h_ratio_quantity_eq, mul_pow, pow_mul]
      push_cast
      ring
    rw [h_homogeneous_4, ← mul_assoc]
    exact h
  have four_k_eq : X ≤ X ^ (k.factorial + 1) := le_self_pow₀ hX1 (by omega)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have exp_nilpotent_intertiner : Real.exp (m / (2 * G)) * Real.exp (-(m / G)) = Real.exp (-(m / (2 * G))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  set I := Finset.univ.filter (fun i => ‖σ (α i)‖ = R) with eq_i_def
  have hmem : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have h_card_eq_degree : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hmem⟩
  refine lt_of_le_of_lt h_prod_bound_2 ?_
  rcases Nat.lt_or_ge 1 I.card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, j₀, sieve_bound⟩ : ∃ ι : Fin I.card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ i ∈ I, f i) ∧ ∃ j₀, ι j₀ = i₀ := by
      refine ⟨fun j => (I.equivFin.symm j : Fin n),
        fun i j hij => I.equivFin.symm.injective (Subtype.ext hij), fun f => ?_,
        I.equivFin ⟨i₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort I f]
      exact Equiv.sum_comp I.equivFin.symm (fun x => f x)
    have card_filter_bound : I.card ≤ k := ((Finset.card_filter_le _ _).trans (by simp)).trans hnk
    have g_analytic_at : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d (2 * G * (B + 1)) ≤ sup_of_four_argument_function A k B :=
      fun n' hn' d hd => (Finset.le_sup (f := fun d => A n' k d (2 * G * (B + 1)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun n' => (Finset.range (k.factorial + 1)).sup fun d =>
            A n' k d (2 * G * (B + 1))) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
    have h_finrank_bound_3 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ sup_of_three_argument_function C k :=
      fun N hN d hd => (Finset.le_sup (f := fun d => C N d)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans
          (Finset.le_sup (f := fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)))
    have filter_eval_clear_denominator : ((sup_of_four_argument_function A k B : ℕ) : ℝ) *
        (1 + (k + 1) * ((B : ℝ) + 1) + (sup_of_three_argument_function C k : ℕ) * ((B : ℝ) + 2)) ≤ m := by
      have : sup_of_four_argument_function A k B * (1 + (k + 1) * (B + 1) + sup_of_three_argument_function C k * (B + 2)) ≤ m :=
        le_trans (by unfold total_degree_bound_exponential_and_computability_lemmas; omega) hm
      exact_mod_cast this
    have hnr : multiplicative_independence_height_and_lattice_definitions fun j => α (ι j) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have h_extra_49 := schwarz_lemma_bound_exponential_and_computability_lemmas hA hC σ (fun j => α (ι j)) (fun j => P (ι j)) h2
      card_filter_bound h_log_le_linear hnr (fun j => total_coeff_degree _) (fun j => card_le_g_pow _) (fun j l => theta_in_nonunits _ l) g_analytic_at h_finrank_bound_3 m filter_eval_clear_denominator j₀
      (by rw [sieve_bound]; exact p_eq_maximal_ideal i₀)
    have hs := hsum fun i => σ ((P i).eval (m : K)) * σ (α i) ^ m
    beta_reduce at h_extra_49 hs
    rw [sieve_bound, hi₀, hs] at h_extra_49
    refine lt_of_lt_of_le ?_ h_extra_49
    have hq : 1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1) ≤ 1 / (2 * G) := by
      have nonvanishing_log_representation := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity : (0 : ℝ) ≤ 2 * G)]
    have h_psi_bound_2 : Real.exp (-(m / (2 * G))) ≤
        Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hq hm0
      have e1 : -(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1) =
          -(m * (1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1) * Real.log ((B : ℝ) + 1))) := by ring
      rw [e1, neg_le_neg_iff]
      calc _ ≤ (m : ℝ) * (1 / (2 * G)) := this
        _ = m / (2 * G) := by ring
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < Real.exp (-(m / (2 * G))) := by
      rw [← exp_nilpotent_intertiner]
      refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
      calc (k : ℝ) * X ≤ k * X ^ (k.factorial + 1) := mul_le_mul_of_nonneg_left four_k_eq transition_matrix_existence
        _ < _ := v_le_bound_expr
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < Real.exp (-(m / (2 * G))) * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos r_nonneg m)
      _ ≤ Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) *
            R ^ m := mul_le_mul_of_nonneg_right h_psi_bound_2 (pow_nonneg r_nonneg.le m)
      _ = R ^ m *
            Real.exp (-(1 / (((2 * G * (B + 1) : ℕ) : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) :=
          mul_comm _ _
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 h_card_eq_degree)
    have map_4 : a = i₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst map_4
    rw [ha, Finset.sum_singleton, norm_mul, norm_pow, hi₀]
    have ideal_restriction_norm_bound := number_field_embedding_lower_bound_exponential_and_computability_lemmas σ hX1 (h_not_in_ideal_2 a) (p_eq_maximal_ideal a)
    have h_deriv_continuous : (X ^ k.factorial)⁻¹ ≤ (X ^ Module.finrank ℚ K)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 h_log_le_linear)
    have hlt : (k : ℝ) * X * Real.exp (-(m / G)) < (X ^ k.factorial)⁻¹ := by
      have h_pow_bound_11 : 0 < X ^ k.factorial := by positivity
      rw [inv_eq_one_div, lt_div_iff₀ h_pow_bound_11]
      have e1 : (k : ℝ) * X * Real.exp (-(m / G)) * X ^ k.factorial =
          (k * X ^ (k.factorial + 1)) * Real.exp (-(m / G)) := by ring
      rw [e1]
      calc _ < Real.exp (m / (2 * G)) * Real.exp (-(m / G)) :=
            mul_lt_mul_of_pos_right v_le_bound_expr (Real.exp_pos _)
        _ = Real.exp (-(m / (2 * G))) := exp_nilpotent_intertiner
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
    calc (k : ℝ) * X * Real.exp (-(m / G)) * R ^ m < (X ^ k.factorial)⁻¹ * R ^ m :=
          mul_lt_mul_of_pos_right hlt (pow_pos r_nonneg m)
      _ ≤ ‖σ ((P a).eval (m : K))‖ * R ^ m :=
          mul_le_mul_of_nonneg_right (h_deriv_continuous.trans ideal_restriction_norm_bound) (pow_nonneg r_nonneg.le m)

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
