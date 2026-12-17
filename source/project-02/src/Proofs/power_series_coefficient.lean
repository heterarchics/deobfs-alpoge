import Proofs.jacobian_chart_compatibility
import Proofs.truncated_weighted_norm
import Proofs.nonarchimedean_coefficient_bounds

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting HahnSeries
open truncated_weighted_norm bounded_coefficient_nonarchimedean_bounds


private theorem power_series_shift_decomposition_hahn_series_coefficient_bounds {E : Type} [Field E] (x : E⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ E (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx _ (by omega), ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem index_injectivity {a b : ℕ} (hab : a.Coprime b) {m m' : Fin 2 →₀ ℕ} (hm1 : m 1 < a) (h_mul_le_mul_4 : m' 1 < a)
    (ha : 0 < a) (heq : m 0 * a + m 1 * b = m' 0 * a + m' 1 * b) : m = m' := by
  have infimum_related_value : m 1 * b ≡ m' 1 * b [MOD a] := by
    have h1 := congrArg (· % a) heq
    simp only [Nat.add_comm (m 0 * a), Nat.add_comm (m' 0 * a), Nat.add_mul_mod_self_right] at h1
    exact h1
  have h1 : m 1 = m' 1 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_right_of_coprime hab infimum_related_value) hm1 h_mul_le_mul_4
  have h0 : m 0 = m' 0 := by
    rw [h1] at heq
    exact Nat.eq_of_mul_eq_mul_right ha (by omega)
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem single_one_pow_mul_single_neg {E : Type} [Field E] (a : ℕ) :
    (single (1 : ℤ) (1 : E)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem power_series_bivariate_relation {E : Type} [Field E] {a b : ℕ} {y z : E⸨X⸩} {F : MvPolynomial (Fin 2) E}
    {Y Z : PowerSeries E} (term_zfbmin : y = single (-(a : ℤ)) 1 * ofPowerSeries ℤ E Y)
    (h_z_eq : z = single (-(b : ℤ)) 1 * ofPowerSeries ℤ E Z) (hF : bivariate_vanishing_with_weighted_degree_bound a b y z F) :
    Z ^ a - Y ^ b + ∑ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support,
      PowerSeries.C ((F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m) *
        PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1 = 0 := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set s := single (1 : ℤ) (1 : E) with hs
  have hY : ofPowerSeries ℤ E Y = s ^ a * y := by
    rw [term_zfbmin, ← mul_assoc, single_one_pow_mul_single_neg, one_mul]
  have morphism_evaluation_at_points : ofPowerSeries ℤ E Z = s ^ b * z := by
    rw [h_z_eq, ← mul_assoc, single_one_pow_mul_single_neg, one_mul]
  have hX : ofPowerSeries ℤ E PowerSeries.X = s := ofPowerSeries_X
  have hFH : F = MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b + H := by rw [hH]; ring
  have h_aeval_zero_24 : z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1) = 0 := by
    have h0 := hF.1
    rw [hFH, map_add, map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h0
    simpa [Fin.prod_univ_two] using h0
  apply ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero, map_add, map_sub, map_sum, map_pow, map_pow, hY, morphism_evaluation_at_points]
  have log_height_bound : ∀ m ∈ H.support, ofPowerSeries ℤ E (PowerSeries.C (H.coeff m) *
      PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      s ^ (a * b) * (algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have hlt := hF.2 m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX, hY, morphism_evaluation_at_points, ofPowerSeries_C, hahn_algebra_map_single_zero,
      HahnSeries.C_apply]
    obtain ⟨d, hd⟩ : ∃ d, a * b = d + (m 0 * a + m 1 * b) := ⟨a * b - (m 0 * a + m 1 * b), by omega⟩
    rw [hd, Nat.add_sub_cancel, _root_.pow_add]
    ring
  rw [Finset.sum_congr rfl log_height_bound, ← Finset.mul_sum]
  calc (s ^ b * z) ^ a - (s ^ a * y) ^ b + s ^ (a * b) * ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)
      = s ^ (a * b) * (z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap E E⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b a]
        ring
    _ = 0 := by rw [h_aeval_zero_24, mul_zero]


theorem coefficient_growth_bound_jacobian_chart_compatibility_lifting : coefficient_growth_bound_integral_covering_and_lifting := by
  intro E _ _ v a b y z F B ha hb hab hy hz hF hB h_choose_7 h_indexed_eq w
  have term_zfbmin := power_series_shift_decomposition_hahn_series_coefficient_bounds y (-(a : ℤ)) hy.2
  have h_z_eq := power_series_shift_decomposition_hahn_series_coefficient_bounds z (-(b : ℤ)) hz.2
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with h_y_def_4
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with z_def_3
  have hrel := power_series_bivariate_relation term_zfbmin h_z_eq hF
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  have h_coeff_eq_12 : ∀ k : ℕ, PowerSeries.coeff k Y = y.coeff ((k : ℤ) - a) := by
    intro k
    rw [h_y_def_4, PowerSeries.coeff_mk, sub_eq_add_neg]
  have coeff_z_shift : ∀ k : ℕ, PowerSeries.coeff k Z = z.coeff ((k : ℤ) - b) := by
    intro k
    rw [z_def_3, PowerSeries.coeff_mk, sub_eq_add_neg]
  have log_height_nonneg_4 : PowerSeries.constantCoeff Y = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_coeff_eq_12]
    simpa using hy.1
  have h_z_nonneg : PowerSeries.constantCoeff Z = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_z_shift]
    simpa using hz.1
  have hbounds : ∀ m ∈ H.support, m 0 < b ∧ m 1 < a := by
    intro m hm
    have hlt := hF.2 m hm
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> simp only [not_lt] at hc <;> nlinarith
  have hw : ∀ m ∈ H.support, 1 ≤ a * b - (m 0 * a + m 1 * b) ∧ a * b - (m 0 * a + m 1 * b) ≤ a * b := by
    intro m hm
    have hlt := hF.2 m hm
    omega
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => a * b - (m 0 * a + m 1 * b)) H.support := by
    intro m hm m' hm' heq
    have hlt := hF.2 m hm
    have hlt' := hF.2 m' hm'
    exact index_injectivity hab (hbounds m hm).2 (hbounds m' hm').2 ha (by simp only at heq; omega)
  have he : ∀ m ∈ H.support, m 0 ≤ b := fun m hm => (hbounds m hm).1.le
  have hf : ∀ m ∈ H.support, m 1 ≤ a := fun m hm => (hbounds m hm).2.le
  have h_y_b : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k := fun k => by rw [h_coeff_eq_12]; exact h_choose_7 k
  have h_support_subset_7 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k := fun k hk => by rw [coeff_z_shift]; exact h_indexed_eq k hk
  refine ⟨fun hva => ?_, fun frame_derivative_formula => ?_⟩
  · have exp_nilpotent_intertiner : 4 * a + 2 * b + 6 ≤ 2 ^ (a * b + 5) := by
      obtain ⟨n, hn⟩ : ∃ n, n = a * b := ⟨_, rfl⟩
      have han : a ≤ n := hn ▸ Nat.le_mul_of_pos_right a hb
      have number_field_height_bound_main : b ≤ n := hn ▸ Nat.le_mul_of_pos_left b ha
      have htwo : n < 2 ^ n := Nat.lt_two_pow_self
      rw [← hn, _root_.pow_add]
      norm_num
      omega
    rw [← coeff_z_shift]
    calc v (PowerSeries.coeff w Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ w :=
          coeff_growth_bound v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
            (fun m => m 1) a b Y Z B log_height_nonneg_4 h_z_nonneg hrel hw hinj he hf hB h_y_b h_support_subset_7 hva w
      _ ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w := by
          gcongr
          · norm_num
  · rw [← coeff_z_shift]
    exact coeff_Z_bound_from_relation v H.support H.coeff (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0)
      (fun m => m 1) a b Y Z B log_height_nonneg_4 h_z_nonneg hrel hw hinj hB h_y_b h_support_subset_7 frame_derivative_formula (Nat.cast_ne_zero.mpr ha.ne') w

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
