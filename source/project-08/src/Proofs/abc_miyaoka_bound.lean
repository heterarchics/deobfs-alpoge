module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma weierstrass_conductor_bound (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, reduction_type_at_v v W ≤ 1) :
    curve_conductor_height W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold curve_conductor_height
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v boolean_component_weight ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra h_mem_set_4
    have h2 : reduction_type_at_v v W ≠ 2 := by have := hS v h_mem_set_4; omega
    simp [Function.mem_support, h2] at boolean_component_weight

private lemma log_le_of_le_pow_two {n g : ℕ} (h : n ≤ 2 ^ g) : log n ≤ g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc log n ≤ log ((2 : ℝ) ^ g) :=
        Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)
    _ = g * log 2 := by rw [Real.log_pow]
    _ ≤ g * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ = g := mul_one _

private lemma sum_log_absnorm_bound_diophantine_approximation_and_torsion (S : Finset (HeightOneSpectrum (𝓞 F))) {g : ℕ}
    (hS : ∏ v ∈ S, Ideal.absNorm v.asIdeal ≤ 2 ^ g) :
    (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ g := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hsum : ∑ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) ≤ g := by
    rw [← Real.log_prod fun v _ ↦ by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)]
    exact_mod_cast log_le_of_le_pow_two hS
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma log_discriminant_bound_diophantine_approximation_and_torsion {g : ℕ} (h : (discr F).natAbs ≤ 2 ^ g) :
    1 + log |(discr F : ℝ)| ≤ g + 1 := by
  have := log_le_of_le_pow_two h
  rw [Nat.cast_natAbs, Int.cast_abs] at this
  linarith

theorem abc_implies_miyaoka_diophantine_approximation_and_torsion_3 : abc_implies_miyaoka_diophantine_approximation_and_torsion_2 := by
  intro A hA F _ _ S g ⟨hD, hS⟩ j ⟨W, p, hΔ, hj, bound_add_diophantine_approximation_bounds_7, hp, h_extra_31, h_det_norm_lower_bound⟩
  subst hj
  have h := hA F W p hΔ hp h_extra_31 h_det_norm_lower_bound
  have ha := (weierstrass_conductor_bound W S bound_add_diophantine_approximation_bounds_7).trans (sum_log_absnorm_bound_diophantine_approximation_and_torsion S hS)
  have hl := log_discriminant_bound_diophantine_approximation_and_torsion hD
  have hB : (0 : ℝ) ≤ linear_transform_A A (finrank ℚ F) := Nat.cast_nonneg _
  unfold scaled_offset_computation
  push_cast
  nlinarith

end valuation_height_bounds_4.diophantine_approximation_and_torsion
