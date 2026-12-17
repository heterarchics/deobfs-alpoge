module
public import Proofs.computable_height_bound_params
public import Proofs.poly_shift_degree
public import Proofs.resultant_evaluation_formula
public import Proofs.iterated_eval_base_case_bundle
public import Proofs.radical_factorization_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_value_density_3

namespace evaluation_logarithmic_bounds

theorem univariate_poly_eval_bound (f : ℤ[X]) (y : ℕ) :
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

theorem log_eval_bound (f : ℤ[X]) (m y : ℕ) (hm : 1 ≤ m) (hy : y ≤ 2 * m)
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

theorem log_coeff_sum_bound_evaluation_logarithmic_bounds (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    Real.log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) ≤
      Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
  have l_pos : 0 ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hle : ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| ≤
      (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), (H : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            have := hf i
            rw [← Int.cast_abs]
            exact_mod_cast this
      _ = (f.natDegree + 1) * (H : ℝ) := by simp
      _ ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
        push_cast
        nlinarith [(Nat.cast_nonneg f.natDegree : (0 : ℝ) ≤ f.natDegree)]
  rcases l_pos.lt_or_eq with hL | hL
  · exact Real.log_le_log hL hle
  · rw [← hL, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem triple_r_absA_times_w_le_three_eighths (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 3 * r * |A| * epsilon_bound_squarefree_value_density_3 r A ≤ 3 / 8 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold epsilon_bound_squarefree_value_density_3
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem range_evaluation_logarithmic_bounds (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 0 ≤ epsilon_bound_squarefree_value_density_3 r A ∧ epsilon_bound_squarefree_value_density_3 r A ≤ 1 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold epsilon_bound_squarefree_value_density_3
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

end evaluation_logarithmic_bounds

open evaluation_logarithmic_bounds in
theorem no_three_shifted_roots_in_interval_computable_height_bound_parameters_3 (hC : coefficient_majorant_polynomials) (hL : auxiliary_quantity_lower_bound) : evaluation_logarithmic_bounds := by
  intro f H A l₀ _ hr h_deg h_theta_diff_2 h_separated m s t hm hs hst ht ht_result
  set r := f.natDegree with h_r_def
  set P : ℝ := (((r + 1) * (H + 1) : ℕ) : ℝ) with hP
  set L : ℝ := ∑ i ∈ Finset.range (r + 1), |(f.coeff i : ℝ)| with hessian_def
  set C₁ : ℝ := 3 * Real.log P with hC₁
  set K₁ : ℝ := (A : ℝ) * (1 + C₁ + 3 * r * Real.log 2) with hK₁
  set K₂ : ℝ := 12 * Real.log P + 12 * r * Real.log 3 + 1 with hK₂
  obtain ⟨⟨h0, p₀, hp₀, p_bound_2, hd₀⟩, ⟨h1, p₁, hp₁, h_second_component_12, hd₁⟩, ⟨h2, p₂, hp₂, hp_two, hd₂⟩⟩ := ht_result
  have hstart : 0 < exponential_bound_param r H A := by unfold exponential_bound_param; positivity
  have h_m_ge_one : 1 ≤ m := le_trans hstart hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h_m_ge_one
  have hm0 : (0 : ℝ) < m := by linarith
  have h_log_decomposition : Real.log (exponential_bound_param r H A) ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast hstart) (by exact_mod_cast hm)
  obtain ⟨hL₁, hL₂⟩ := hL r H A hr
  have h_log_bound_5 : 2 * K₁ < Real.log m := by
    rw [hK₁, hC₁]
    linarith
  have k2_lt_log_m : K₂ < Real.log m := by
    rw [hK₂]
    linarith
  have nonneg_l : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hP1 : (1 : ℝ) ≤ P := by
    rw [hP]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_c1_nonneg : 0 ≤ C₁ := by
    rw [hC₁]
    have := Real.log_nonneg hP1
    linarith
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
  have h_nat_degree_le_p : g.natDegree = 3 * r := by rw [hg, shift_invariance_bundle, hcard]
  have hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ C₁ + 3 * r * Real.log (1 + t) := by
    intro i
    have := hC f H 3 h_deg S t hcard.le hW i
    simp only [Nat.cast_ofNat] at this
    exact this
  set N : ℤ := f.eval ((m : ℕ) : ℤ) * f.eval ((m + s : ℕ) : ℤ) * f.eval ((m + t : ℕ) : ℤ) with hN
  have complex_sign_to_zmod2 : valuation_height_bounds_4.homogenized_polynomial_value g m 1 = N := by
    have zero_in_s : (0 : ℤ) ∉ ({(s : ℤ), (t : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [bundle_2, hg, resultant_evaluation_formula_squarefree_value_density_3_3, hS, Finset.prod_insert zero_in_s, Finset.prod_pair (by omega), hN]
    push_cast
    ring_nf
  have valuation_bound_submodule_2 : N ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) h2
  have h_height_error_eq : (A : ℝ) * (1 + (C₁ + 3 * r * Real.log (1 + t))) ≤ Real.log m := by
    have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hlt : Real.log (1 + t) ≤ Real.log 2 + epsilon_bound_squarefree_value_density_3 r A * Real.log m := by
      rw [← Real.log_rpow hm0, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by linarith) (by linarith)
    have lead_neq_r : 3 * (r : ℝ) * Real.log (1 + t) ≤ 3 * r * (Real.log 2 + epsilon_bound_squarefree_value_density_3 r A * Real.log m) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    have v_le_bound_expr := mul_le_mul_of_nonneg_right (triple_r_absA_times_w_le_three_eighths r A hr) nonneg_l
    have leading_coeff_abs_pos : |(A : ℝ)| = A := Nat.abs_cast A
    rw [leading_coeff_abs_pos] at v_le_bound_expr
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    calc (A : ℝ) * (1 + (C₁ + 3 * r * Real.log (1 + t)))
        ≤ (A : ℝ) * (1 + C₁ + 3 * r * (Real.log 2 + epsilon_bound_squarefree_value_density_3 r A * Real.log m)) :=
          mul_le_mul_of_nonneg_left (by linarith) h_poly_coeff_nonneg
      _ = K₁ + 3 * r * A * epsilon_bound_squarefree_value_density_3 r A * Real.log m := by rw [hK₁]; ring
      _ ≤ Real.log m := by linarith
  have hmax : max |(((m : ℕ) : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = m := by
    rw [Int.cast_natCast, Int.cast_one, abs_one, Nat.abs_cast]
    exact max_eq_left hm1
  have key := h_theta_diff_2 g h_nat_degree_le_p (h_separated S hr_intro) _ hB (m : ℤ) 1 isCoprime_one_right
    (by rw [one_mul, complex_sign_to_zmod2]; exact valuation_bound_submodule_2) (by rw [hmax]; exact h_height_error_eq)
  rw [hmax, one_mul, complex_sign_to_zmod2] at key
  push_cast at key
  have delta_bound_hypothesis : diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds N.natAbs * (p₀ * p₁ * p₂) ≤ N.natAbs := by
    have := radical_divisibility_bound_squarefree_value_density_3_3 3
      ![f.eval ((m : ℕ) : ℤ), f.eval ((m + s : ℕ) : ℤ), f.eval ((m + t : ℕ) : ℤ)] ![p₀, p₁, p₂]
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
  have h_log_discr : Real.log L ≤ Real.log P := log_coeff_sum_bound_evaluation_logarithmic_bounds f H h_deg
  have h3 : (0 : ℝ) ≤ r * Real.log 3 := by positivity
  rw [hK₂] at k2_lt_log_m
  nlinarith

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
