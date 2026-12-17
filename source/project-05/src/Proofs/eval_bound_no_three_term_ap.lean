module
public import Proofs.resultant_separability

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

private theorem univariate_poly_eval_bound (f : ℤ[X]) (y : ℕ) :
    |((f.eval (y : ℤ) : ℤ) : ℝ)| ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) * (1 + (y : ℝ)) ^ f.natDegree := by
  rw [eval_eq_sum_range, Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  push_cast
  rw [abs_mul, abs_pow, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  calc (y : ℝ) ^ i ≤ (1 + y) ^ i := pow_le_pow_left₀ hy (by linarith) _
    _ ≤ (1 + y) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hi'

private theorem log_eval_bound (f : ℤ[X]) (m y : ℕ) (hm : 1 ≤ m) (hy : y ≤ 2 * m)
    (h : f.eval (y : ℤ) ≠ 0) :
    Real.log |((f.eval (y : ℤ) : ℤ) : ℝ)| ≤
      Real.log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) +
        f.natDegree * (Real.log 3 + Real.log m) := by
  have hb := univariate_poly_eval_bound f y
  have hpos : 0 < |((f.eval (y : ℤ) : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy' : 1 + (y : ℝ) ≤ 3 * m := by
    have : (y : ℝ) ≤ 2 * m := by exact_mod_cast hy
    linarith
  have l_pos : 0 ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb2 := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hy' f.natDegree) l_pos)
  have hL : 0 < ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
    rcases l_pos.lt_or_eq with hL | hL
    · exact hL
    · rw [← hL, zero_mul] at hb2
      linarith
  calc Real.log |((f.eval (y : ℤ) : ℤ) : ℝ)|
      ≤ Real.log ((∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) * (3 * m) ^ f.natDegree) :=
        Real.log_le_log hpos hb2
    _ = _ := by
      rw [Real.log_mul hL.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity)]

private theorem triple_r_absA_times_w_le_three_eighths (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 3 * r * |A| * epsilon_bound_squarefree_value_density_3 r A ≤ 3 / 8 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold epsilon_bound_squarefree_value_density_3
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

private theorem range_evaluation_logarithmic_bounds (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 0 ≤ epsilon_bound_squarefree_value_density_3 r A ∧ epsilon_bound_squarefree_value_density_3 r A ≤ 1 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold epsilon_bound_squarefree_value_density_3
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

theorem main_assembly_no_three_term_ap (hC : resultant_coefficient_log_bound) (hD : comp_add_const_degree) (hE : resultant_evaluation_formula_squarefree_value_density_3_2) (hH : iterated_eval_base_case)
    (hR : radical_prime_factorization_bounds) : no_three_term_arithmetic_progression_in_values_squarefree_value_density_3_2 := by
  intro f A l₀ _ hr h_theta_diff_2 h_separated
  obtain ⟨C₁, hC₁⟩ := hC f 3
  set r := f.natDegree with h_r_def
  set L : ℝ := ∑ i ∈ Finset.range (r + 1), |(f.coeff i : ℝ)| with hL
  set K₁ : ℝ := |A| * (1 + |C₁| + 3 * r * Real.log 2) with hK₁
  set K₂ : ℝ := 12 * |Real.log L| + 12 * r * Real.log 3 + 1 with hK₂
  refine ⟨⌈Real.exp (max (2 * K₁) K₂)⌉₊ + 1, fun m s t hm hs hst ht ht_result => ?_⟩
  obtain ⟨⟨h0, p₀, hp₀, p_bound_2, hd₀⟩, ⟨h1, p₁, hp₁, h_second_component_12, hd₁⟩, ⟨h2, p₂, hp₂, hp_two, hd₂⟩⟩ := ht_result
  have h_m_ge_one : 1 ≤ m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h_m_ge_one
  have hm0 : (0 : ℝ) < m := by linarith
  have hℓ : max (2 * K₁) K₂ < Real.log m := by
    rw [Real.lt_log_iff_exp_lt hm0]
    have hc := Nat.le_ceil (Real.exp (max (2 * K₁) K₂))
    have unitary_inverse_product : ((⌈Real.exp (max (2 * K₁) K₂)⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at unitary_inverse_product
    linarith
  have h_log_bound_5 : 2 * K₁ < Real.log m := (le_max_left _ _).trans_lt hℓ
  have k2_lt_log_m : K₂ < Real.log m := (le_max_right _ _).trans_lt hℓ
  have nonneg_l : 0 ≤ Real.log m := Real.log_nonneg hm1
  obtain ⟨h_cc_nonzero, eta_le_one_2⟩ := range_evaluation_logarithmic_bounds r A hr
  have card_lower_bound : (1 : ℝ) ≤ (m : ℝ) ^ epsilon_bound_squarefree_value_density_3 r A := Real.one_le_rpow hm1 h_cc_nonzero
  have htm : t ≤ m := by
    have : (t : ℝ) ≤ m := ht.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 eta_le_one_2)
    exact_mod_cast this
  set S : Finset ℤ := {0, (s : ℤ), (t : ℤ)} with hS
  have hcard : S.card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨0, s, t, by omega, by omega, by omega, rfl⟩
  have hr_intro : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (l₀ : ℤ) < |a - b| := by
    intro a ha b hb hab
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rw [lt_abs] <;> omega
  have hW : ∀ a ∈ S, |a| ≤ (t : ℤ) := by
    intro a ha
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> rw [abs_le] <;> omega
  set g := prod_nu_pow f S with hg
  have h_nat_degree_le_p : g.natDegree = 3 * r := by rw [hg, hD, hcard]
  have hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ C₁ + 3 * r * Real.log (1 + t) := by
    intro i
    have := hC₁ S t hcard.le hW i
    exact_mod_cast this
  set N : ℤ := f.eval ((m : ℕ) : ℤ) * f.eval ((m + s : ℕ) : ℤ) * f.eval ((m + t : ℕ) : ℤ) with hN
  have complex_sign_to_zmod2 : valuation_height_bounds_4.homogenized_polynomial_value g m 1 = N := by
    have zero_in_s : (0 : ℤ) ∉ ({(s : ℤ), (t : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [hH, hg, hE, hS, Finset.prod_insert zero_in_s, Finset.prod_pair (by omega), hN]
    push_cast
    ring_nf
  have valuation_bound_submodule_2 : N ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) h2
  have h_height_error_eq : A * (1 + (C₁ + 3 * r * Real.log (1 + t))) ≤ Real.log m := by
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h_finite_family : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    have hlt : Real.log (1 + t) ≤ Real.log 2 + epsilon_bound_squarefree_value_density_3 r A * Real.log m := by
      rw [← Real.log_rpow hm0, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by linarith) (by linarith)
    have habs : |1 + (C₁ + 3 * r * Real.log (1 + t))| ≤ 1 + |C₁| + 3 * r * Real.log (1 + t) := by
      have e1 := abs_add_le 1 (C₁ + 3 * r * Real.log (1 + t))
      have e2 := abs_add_le C₁ (3 * r * Real.log (1 + t))
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * r * Real.log (1 + t))] at e2
      rw [abs_one] at e1
      linarith
    have lead_neq_r : 3 * (r : ℝ) * Real.log (1 + t) ≤ 3 * r * (Real.log 2 + epsilon_bound_squarefree_value_density_3 r A * Real.log m) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    have v_le_bound_expr := mul_le_mul_of_nonneg_right (triple_r_absA_times_w_le_three_eighths r A hr) nonneg_l
    calc A * (1 + (C₁ + 3 * r * Real.log (1 + t)))
        ≤ |A| * |1 + (C₁ + 3 * r * Real.log (1 + t))| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |A| * (1 + |C₁| + 3 * r * (Real.log 2 + epsilon_bound_squarefree_value_density_3 r A * Real.log m)) :=
        mul_le_mul_of_nonneg_left (habs.trans (by linarith)) (abs_nonneg _)
      _ = K₁ + 3 * r * |A| * epsilon_bound_squarefree_value_density_3 r A * Real.log m := by rw [hK₁]; ring
      _ ≤ Real.log m := by linarith
  have hmax : max |(((m : ℕ) : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = m := by
    rw [Int.cast_natCast, Int.cast_one, abs_one, Nat.abs_cast]
    exact max_eq_left hm1
  have key := h_theta_diff_2 g h_nat_degree_le_p (h_separated S hr_intro) _ hB (m : ℤ) 1 isCoprime_one_right
    (by rw [one_mul, complex_sign_to_zmod2]; exact valuation_bound_submodule_2) (by rw [hmax]; exact h_height_error_eq)
  rw [hmax, one_mul, complex_sign_to_zmod2] at key
  push_cast at key
  have delta_bound_hypothesis : diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds N.natAbs * (p₀ * p₁ * p₂) ≤ N.natAbs := by
    have := hR 3 ![f.eval ((m : ℕ) : ℤ), f.eval ((m + s : ℕ) : ℤ), f.eval ((m + t : ℕ) : ℤ)] ![p₀, p₁, p₂]
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption)
    simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hN] using this
  have log_height_nonneg_3 : 0 < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds N.natAbs := by
    unfold diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hpos : ∀ p : ℕ, p.Prime → (0 : ℝ) < p := fun p hp => by exact_mod_cast hp.pos
  have h_height_bound_36 : (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds N.natAbs : ℝ) * ((p₀ : ℝ) * p₁ * p₂) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast delta_bound_hypothesis
  have hq₀ := hpos _ hp₀
  have hq₁ := hpos _ hp₁
  have hq₂ := hpos _ hp₂
  have h_height_pos_2 : (0 : ℝ) < diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds N.natAbs := by exact_mod_cast log_height_nonneg_3
  have h_log_card_bound_2 := Real.log_le_log (by positivity) h_height_bound_36
  have cons_le_sum_pairs : ((f.eval ((m : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
  have hv1 : ((f.eval ((m + s : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
  have global_presentation_existence_conjecture_trivial : ((f.eval ((m + t : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2
  rw [Real.log_mul h_height_pos_2.ne' (by positivity), Real.log_mul (by positivity) hq₂.ne',
    Real.log_mul hq₀.ne' hq₁.ne', hN, Int.cast_mul, Int.cast_mul, abs_mul, abs_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h_log_card_bound_2
  have ring_equiv_mul_div_identity : ∀ (p k : ℕ), p.Prime → m ≤ k → k < p ^ 2 → Real.log m < 2 * Real.log p := by
    intro p k hp hk hkp
    have : (m : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast (lt_of_le_of_lt hk hkp)
    have := Real.log_lt_log hm0 this
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hl₀ := ring_equiv_mul_div_identity p₀ m hp₀ le_rfl p_bound_2
  have hl₁ := ring_equiv_mul_div_identity p₁ (m + s) hp₁ (by omega) h_second_component_12
  have hl₂ := ring_equiv_mul_div_identity p₂ (m + t) hp₂ (by omega) hp_two
  have h_u0_le_u := log_eval_bound f m m h_m_ge_one (by omega) h0
  have hu₁ := log_eval_bound f m (m + s) h_m_ge_one (by omega) h1
  have hu₂ := log_eval_bound f m (m + t) h_m_ge_one (by omega) h2
  have h_log_discr := le_abs_self (Real.log L)
  have h3 : (0 : ℝ) ≤ r * Real.log 3 := by positivity
  rw [hK₂] at k2_lt_log_m
  nlinarith
