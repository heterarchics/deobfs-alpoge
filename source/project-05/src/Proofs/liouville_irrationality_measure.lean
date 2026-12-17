module
public import Proofs.resultant_height_bounds_3
public import Proofs.vojta_height_conjectures
public import Proofs.eval_bound_near_root

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial diophantine_approximation_height_bounds

def liouville_type_approximation_bound_valuation_height_bounds_5 (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (α : ℝ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0) → (f.map (Int.castRingHom ℝ)).eval α = 0 →
    ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) → ∀ (a : ℤ) (b : ℕ), 0 < b →
      1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b|

def liouville_constant_formula (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : ℕ := (K e H n + 1) * (e + 1) ^ 2 * (H + 3) ^ (e + 1)

private lemma homog_poly_eval_identity {F : Type*} [Field F] (f : ℤ[X]) (a b : ℤ) (hb : (b : F) ≠ 0) :
    (homogenized_polynomial_value f a b : F) = (b : F) ^ f.natDegree * (f.map (Int.castRingHom F)).eval ((a : F) / b) := by
  rw [eval_eq_sum_range' (n := f.natDegree + 1) (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _)),
    Finset.mul_sum, homogenized_polynomial_value]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have main_hypothesis_chain_two_unconditional : (b : F) ^ i ≠ 0 := pow_ne_zero _ hb
  rw [coeff_map, eq_intCast, div_pow, ← pow_sub_mul_pow (b : F) hi]
  field_simp

private lemma bound_function_positive (K : ℕ → ℕ → ℕ → ℕ) (e H n : ℕ) : 1 ≤ liouville_constant_formula K e H n := by
  unfold liouville_constant_formula
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

private lemma liouville_inequality_valuation_height_bounds_5 {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K) {α : ℝ} {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (bounded_integral_power_and_root : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0)
    (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) (rational_in_zmultiples_implies_zero : f ≠ 0) (hf2 : 2 ≤ f.natDegree) {H n : ℕ}
    (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) {a b : ℤ} (hab : IsCoprime a b) (hb : 0 < b) :
    1 / ((liouville_constant_formula K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) ≤ |α - a / b| := by
  set s : ℝ := 1 / ((n : ℝ) + 1) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hc : (liouville_constant_formula K f.natDegree H n : ℝ) =
      ((K f.natDegree H n : ℝ) + 1) * (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) := by
    simp only [liouville_constant_formula]
    push_cast
    ring
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h_exponent_pos : (0 : ℝ) < b := by linarith
  have spectrum_map_comp : (1 : ℝ) ≤ liouville_constant_formula K f.natDegree H n := by exact_mod_cast bound_function_positive K _ H n
  have hQ : 1 ≤ (b : ℝ) ^ (2 + s) := Real.one_le_rpow hb1 (by linarith)
  by_cases ht : 1 ≤ |α - a / b|
  · refine le_trans ?_ ht
    rw [div_le_one (by positivity)]
    nlinarith
  rw [not_le] at ht
  have h_nonvanishing_15 : homogenized_polynomial_value f a b ≠ 0 := by
    intro h0
    have h_b_ne_zero_2 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have h := homog_poly_eval_identity (F := ℚ) f a b h_b_ne_zero_2
    rw [h0, Int.cast_zero] at h
    exact bounded_integral_power_and_root _ ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ h_b_ne_zero_2))
  have hbF : b * homogenized_polynomial_value f a b ≠ 0 := mul_ne_zero hb.ne' h_nonvanishing_15
  have h1 := h f hsep H n hH a b hab hbF
  have delta_bound_hypothesis : (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ) ≤ (b : ℝ) * |(homogenized_polynomial_value f a b : ℝ)| := by
    have h : radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs ≤ (b * homogenized_polynomial_value f a b).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hbF) (Nat.prod_primeFactors_dvd _)
    calc (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ) ≤ ((b * homogenized_polynomial_value f a b).natAbs : ℝ) := by
          exact_mod_cast h
      _ = (b : ℝ) * |(homogenized_polynomial_value f a b : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul, abs_of_pos h_exponent_pos]
  have hL := eval_bound_near_root rational_in_zmultiples_implies_zero le_rfl hH hα (x := (a : ℝ) / b)
    (by rw [abs_sub_comm]; exact ht.le)
  set M : ℝ := (((f.natDegree + 1) ^ 2 * (H + 3) ^ (f.natDegree + 1) : ℕ) : ℝ) with hM
  have hF : |(homogenized_polynomial_value f a b : ℝ)| ≤ (b : ℝ) ^ f.natDegree * (M * |α - a / b|) := by
    rw [homog_poly_eval_identity f a b h_exponent_pos.ne', abs_mul, abs_of_pos (pow_pos h_exponent_pos _), abs_sub_comm α]
    exact mul_le_mul_of_nonneg_left hL (pow_pos h_exponent_pos _).le
  have hE : (0 : ℝ) ≤ (f.natDegree : ℝ) - 1 - s := by
    have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hf2
    linarith
  have hmax : (b : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := le_max_of_le_right (le_abs_self _)
  have hP : 0 < (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) := Real.rpow_pos_of_pos h_exponent_pos _
  have house_pow_le_pow_house : (b : ℝ) * (b : ℝ) ^ f.natDegree =
      (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * (b : ℝ) ^ (2 + s) := by
    rw [← Real.rpow_add h_exponent_pos, ← pow_succ', ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ K f.natDegree H n := Nat.cast_nonneg _
  have log_height_nonneg_3 : (0 : ℝ) ≤ radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs := Nat.cast_nonneg _
  have log_bound_2 : (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) *
      (((K f.natDegree H n : ℝ) + 1) * M * (b : ℝ) ^ (2 + s) * |α - a / b|) :=
    calc (b : ℝ) ^ ((f.natDegree : ℝ) - 1 - s) * 1 ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - s) := by
          rw [mul_one]
          exact Real.rpow_le_rpow h_exponent_pos.le hmax hE
      _ ≤ (K f.natDegree H n : ℝ) * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ) := h1
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ) := by nlinarith
      _ ≤ ((K f.natDegree H n : ℝ) + 1) * ((b : ℝ) * ((b : ℝ) ^ f.natDegree * (M * |α - a / b|))) := by
          gcongr
          exact delta_bound_hypothesis.trans (mul_le_mul_of_nonneg_left hF h_exponent_pos.le)
      _ = ((K f.natDegree H n : ℝ) + 1) * (((b : ℝ) * (b : ℝ) ^ f.natDegree) * (M * |α - a / b|)) := by ring
      _ = _ := by rw [house_pow_le_pow_house]; ring
  have h2 := le_of_mul_le_mul_left log_bound_2 hP
  have m_pos_x : (0 : ℝ) < M := by rw [hM]; positivity
  rw [hc, div_le_iff₀ (mul_pos (mul_pos (by positivity) m_pos_x) (by positivity))]
  linarith

theorem bound_function_is_good {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K) :
    liouville_type_approximation_bound_valuation_height_bounds_5 (liouville_constant_formula K) := by
  intro α f hsep bounded_integral_power_and_root hα H n hH a b hb
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hsep)
  have map_ne_zero_2 : f.map (Int.castRingHom ℚ) ≠ 0 := fun h0 => not_separable_zero (h0 ▸ hsep)
  have total_coeff_degree := natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f
  have hf2 : 2 ≤ f.natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    rcases Nat.lt_succ_iff.mp hlt |>.lt_or_eq with h0 | h1
    · have hfd : f.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hfd, Polynomial.map_C, eval_C] at hα
      apply rational_in_zmultiples_implies_zero
      rw [eq_C_of_natDegree_eq_zero hfd]
      simpa using hα
    · have h_coeff_eq_11 : (f.map (Int.castRingHom ℚ)).degree = 1 := by
        rw [degree_eq_natDegree map_ne_zero_2, total_coeff_degree, h1]
        rfl
      obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one h_coeff_eq_11
      exact bounded_integral_power_and_root r hr
  have hC : (0 : ℝ) < liouville_constant_formula K f.natDegree H n := by exact_mod_cast bound_function_positive K _ H n
  have hg : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hb.ne')
  obtain ⟨g, a', b', hg0, hcop, ha, hb'⟩ := Int.exists_gcd_one' hg
  have h_g_le_n_2 : (0 : ℝ) < g := by exact_mod_cast hg0
  have h_ceil_bound_2 : (a : ℝ) = a' * g := by exact_mod_cast ha
  have h_ceil_bound_3 : ((b : ℤ) : ℝ) = b' * g := by exact_mod_cast hb'
  have b_eq_b_prime_g : (b : ℝ) = b' * g := by exact_mod_cast h_ceil_bound_3
  have h_total_degree_pos : 0 < b' := by
    have h : (0 : ℤ) < b' * g := by rw [← hb']; exact_mod_cast hb
    by_contra h'
    rw [not_lt] at h'
    have : (0 : ℤ) ≤ g := by exact_mod_cast hg0.le
    nlinarith
  have h_equivariant : (0 : ℝ) < b' := by exact_mod_cast h_total_degree_pos
  have hle : (b' : ℝ) ≤ b := by
    rw [b_eq_b_prime_g]
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
    nlinarith
  have hab : (a : ℝ) / b = a' / b' := by
    rw [h_ceil_bound_2, b_eq_b_prime_g]
    exact mul_div_mul_right _ _ h_g_le_n_2.ne'
  calc 1 / ((liouville_constant_formula K f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1)))
        ≤ 1 / ((liouville_constant_formula K f.natDegree H n : ℝ) * (b' : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos h_equivariant _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_equivariant.le hle (by positivity)) hC.le)
    _ ≤ |α - a' / b'| := liouville_inequality_valuation_height_bounds_5 h hsep bounded_integral_power_and_root hα rational_in_zmultiples_implies_zero hf2 hH
          (Int.isCoprime_iff_gcd_eq_one.mpr hcop) h_total_degree_pos
    _ = |α - a / b| := by rw [hab]

theorem good_bound_implies_irrationality_measure {c : ℕ → ℕ → ℕ → ℕ} (hc : ∀ e H n, 0 < c e H n)
    (h : liouville_type_approximation_bound_valuation_height_bounds_5 c) : irrational_diophantine_exponent := by
  intro α hα hirr ε hε
  have hint : IsIntegral ℚ α := hα.isIntegral
  have h_minpoly_irreducible : Irreducible (minpoly ℚ α) := minpoly.irreducible hint
  have h_minpoly_ne_zero : ∀ r : ℚ, (minpoly ℚ α).eval r ≠ 0 := by
    intro r hr
    have h1 : minpoly ℚ α = minpoly ℚ r :=
      minpoly.eq_of_irreducible_of_monic h_minpoly_irreducible (by simpa [aeval_def] using hr) (minpoly.monic hint)
    rw [minpoly.eq_X_sub_C'] at h1
    have h2 := minpoly.aeval ℚ α
    rw [h1] at h2
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
    exact hirr ⟨r, h2.symm⟩
  obtain ⟨d, hd, hf⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ α)
  set f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α) with h_def_f
  have moller_character_formula : (d : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd
  have lin_indep : f.map (Int.castRingHom ℚ) = C (d : ℚ) * minpoly ℚ α := by
    rw [← algebraMap_int_eq, hf, ← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [lin_indep]
    exact ((irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr moller_character_formula))).mpr h_minpoly_irreducible).separable
  have bounded_integral_power_and_root : ∀ q : ℚ, (f.map (Int.castRingHom ℚ)).eval q ≠ 0 := by
    intro q
    rw [lin_indep, eval_mul, eval_C]
    exact mul_ne_zero moller_character_formula (h_minpoly_ne_zero q)
  have eval_eq_zero_3 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    have hfR : f.map (Int.castRingHom ℝ) = (C (d : ℚ) * minpoly ℚ α).map (algebraMap ℚ ℝ) := by
      rw [← lin_indep, map_map]
      congr 1
    rw [hfR, eval_map_algebraMap, map_mul, aeval_C, minpoly.aeval, mul_zero]
  set H : ℕ := f.support.sup fun i => (f.coeff i).natAbs with h_normalized_height
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : i ∈ f.support
    · have := Finset.le_sup (f := fun i => (f.coeff i).natAbs) hi
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    · rw [notMem_support_iff.mp hi]
      simp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hC : (0 : ℝ) < c f.natDegree H n := by exact_mod_cast hc _ H n
  refine ⟨1 / (c f.natDegree H n : ℝ), by positivity, fun a b hb => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  calc 1 / (c f.natDegree H n : ℝ) / (b : ℝ) ^ (2 + ε) = 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + ε)) := by
        rw [div_div]
    _ ≤ 1 / ((c f.natDegree H n : ℝ) * (b : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))) :=
        one_div_le_one_div_of_le (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)) hC.le)
    _ ≤ |α - a / b| := h α f hsep bounded_integral_power_and_root eval_eq_zero_3 H n hH a b hb

theorem bound_function_computable_valuation_height_bounds_5_3 {K : ℕ → ℕ → ℕ → ℕ} (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable fun p : ℕ × ℕ × ℕ => liouville_constant_formula K p.1 p.2.1 p.2.2 := by
  have house_pow_le_pow_house : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have bound_add_diophantine_approximation_bounds_7 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have he : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have he1 : Computable fun p : ℕ × ℕ × ℕ => p.1 + 1 := bound_add_diophantine_approximation_bounds_7.comp he (Computable.const 1)
  exact hmul.comp (hmul.comp (bound_add_diophantine_approximation_bounds_7.comp hK (Computable.const 1)) (house_pow_le_pow_house.comp he1 (Computable.const 2)))
    (house_pow_le_pow_house.comp (bound_add_diophantine_approximation_bounds_7.comp hH (Computable.const 3)) he1)

end valuation_height_bounds_4
