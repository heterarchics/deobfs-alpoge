module
public import Proofs.resultant_height_bounds_3
public import Proofs.vojta_height_conjectures
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private theorem bound_by_four_pow (m : ℕ) : radical_diophantine_approximation_height_bounds m ≤ 4 ^ largest_prime_factor m := by
  have hdvd : radical_diophantine_approximation_height_bounds m ∣ primorial (largest_prime_factor m) := by
    unfold radical_diophantine_approximation_height_bounds primorial largest_prime_factor
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨Finset.le_sup (f := id) hp, Nat.prime_of_mem_primeFactors hp⟩
  refine (Nat.le_of_dvd (primorial_pos _) hdvd).trans ?_
  rcases Nat.eq_zero_or_pos (largest_prime_factor m) with h | h
  · rw [h]
    simp
  · exact (primorial_lt_four_pow _ h.ne').le

private theorem root_abs_bound_by_coefficient_height {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {n : ℤ} (hn : n ≠ 0) (bounded_integral_power_and_root : f.eval n = 0) : n.natAbs ≤ H := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr bounded_integral_power_and_root
  have h_linear_map_2 : trailingCoeff (X - C n) = -n := by
    rw [trailingCoeff_eq_coeff_zero] <;> simp [hn]
  have hdvd : n ∣ f.trailingCoeff := by
    rw [hq, trailingCoeff_mul, h_linear_map_2]
    exact (dvd_neg.mpr (dvd_refl n)).mul_right _
  have h1 := Int.natAbs_le_of_dvd_ne_zero hdvd (trailingCoeff_nonzero_iff_nonzero.mpr hf)
  have h2 := hH f.natTrailingDegree
  rw [Int.abs_eq_natAbs] at h2
  have h3 : f.trailingCoeff.natAbs ≤ H := by exact_mod_cast h2
  omega

def log_bound_property_valuation_height_bounds_5 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 2 ≤ f.natDegree → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ n : ℤ, (N f.natDegree H : ℤ) ≤ |n| → log |(n : ℝ)| ≤ 6 * (largest_prime_factor (f.eval n).natAbs : ℝ)

def construct_N_from_K (K : ℕ → ℕ → ℕ → ℕ) (e H : ℕ) : ℕ := H + 2 + K e H 1 ^ 4

theorem log_bound_holds_for_constructed_N {K : ℕ → ℕ → ℕ → ℕ} (h : eval_height_bound_valuation_height_bounds_5_3 K) :
    log_bound_property_valuation_height_bounds_5 (construct_N_from_K K) := by
  intro f hsep total_coeff_degree H hH n hn
  have hf : f ≠ 0 := by
    rintro rfl
    simp at total_coeff_degree
  set P := largest_prime_factor (f.eval n).natAbs with h_p_def_3
  set k : ℕ := K f.natDegree H 1 with k_def
  have hn' : H + 2 + k ^ 4 ≤ n.natAbs := by
    have h0 : ((H + 2 + k ^ 4 : ℕ) : ℤ) ≤ |n| := hn
    rw [Int.abs_eq_natAbs] at h0
    exact_mod_cast h0
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    simp at hn'
  have bounded_integral_power_and_root : f.eval n ≠ 0 := fun h0 => by
    have := root_abs_bound_by_coefficient_height hf hH quadratic_form_real_part_nonnegativity h0
    omega
  have hb := h f hsep H 1 hH n quadratic_form_real_part_nonnegativity bounded_integral_power_and_root
  have hx : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hxpos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr quadratic_form_real_part_nonnegativity)
  have hx1 : 1 ≤ |(n : ℝ)| := by
    rw [← hx]
    exact_mod_cast (show 1 ≤ n.natAbs by omega)
  have he : (1 / 2 : ℝ) ≤ (f.natDegree : ℝ) - 1 - 1 / (((1 : ℕ) : ℝ) + 1) := by
    have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast total_coeff_degree
    norm_num
    linarith
  have hR : (radical_diophantine_approximation_height_bounds (f.eval n).natAbs : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast bound_by_four_pow _
  have half_r_s_eq : |(n : ℝ)| ^ (1 / 2 : ℝ) ≤ (k : ℝ) * 4 ^ P :=
    calc |(n : ℝ)| ^ (1 / 2 : ℝ) ≤ |(n : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / (((1 : ℕ) : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 he
      _ ≤ (k : ℝ) * (radical_diophantine_approximation_height_bounds (f.eval n).natAbs : ℝ) := hb
      _ ≤ (k : ℝ) * 4 ^ P := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
  have hk : 0 < (k : ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have : 0 < |(n : ℝ)| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
      rw [h0] at half_r_s_eq
      simp at half_r_s_eq
      linarith
    · exact_mod_cast h0
  have tk_plus_one_le : (k : ℝ) ^ 4 ≤ |(n : ℝ)| := by
    rw [← hx]
    exact_mod_cast (show k ^ 4 ≤ n.natAbs by omega)
  have log_nonneg_8 : 4 * log (k : ℝ) ≤ log |(n : ℝ)| := by
    have := Real.log_le_log (by positivity) tk_plus_one_le
    rw [Real.log_pow] at this
    exact_mod_cast this
  have nonvanishing_log_representation : 1 / 2 * log |(n : ℝ)| ≤ log (k : ℝ) + P * log 4 := by
    have := Real.log_le_log (by positivity) half_r_s_eq
    rwa [Real.log_rpow hxpos, Real.log_mul hk.ne' (by positivity), Real.log_pow] at this
  have h_derived_series_le : 4 * log (4 : ℝ) ≤ 6 := by
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have log_bound_2 : log |(n : ℝ)| ≤ 4 * log 4 * P := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h_derived_series_le) hP]

theorem log_bound_implies_largest_prime_factor_bound {N : ℕ → ℕ → ℕ} (h : log_bound_property_valuation_height_bounds_5 N) :
    largest_prime_factor_log_lower_bound := by
  intro f hsep total_coeff_degree
  set H := f.support.sup fun i => (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    by_cases hi : f.coeff i = 0
    · simp [hi]
    · have := Finset.le_sup (f := fun i => (f.coeff i).natAbs) (mem_support_iff.mpr hi)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
  refine ⟨1 / 6, by norm_num, N f.natDegree H, fun n hn => ?_⟩
  have := h f hsep total_coeff_degree H hH n hn
  linarith

theorem construct_N_is_computable {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2) :
    Computable₂ (construct_N_from_K K) := by
  have hk : Computable fun p : ℕ × ℕ => K p.1 p.2 1 :=
    hK.comp (Computable.fst.pair (Computable.snd.pair (Computable.const 1)))
  have hmul := Primrec.nat_mul.to_comp
  have bound_add_diophantine_approximation_bounds_7 := Primrec.nat_add.to_comp
  have h4 : Computable fun p : ℕ × ℕ => K p.1 p.2 1 ^ 4 := by
    refine (hmul.comp (hmul.comp (hmul.comp hk hk) hk) hk).of_eq fun p => ?_
    ring
  exact bound_add_diophantine_approximation_bounds_7.comp (bound_add_diophantine_approximation_bounds_7.comp Computable.snd (Computable.const 2)) h4

end valuation_height_bounds_4
