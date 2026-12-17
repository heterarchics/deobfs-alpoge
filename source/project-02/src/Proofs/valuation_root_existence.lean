import Proofs.hahn_basis_data

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.valuation_properties_and_root_existence

variable {k : Type} [Field k]

theorem order_k_iff_characterization {a : ℕ} {y : k⸨X⸩} :
    leading_term_at_k a y ↔ y ≠ 0 ∧ y.order = -(a : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := fun h => by simp [h] at h1
    have hle : y.order ≤ -(a : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have independent_on_Z : -(a : ℤ) ≤ y.order := by
      by_contra h
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (not_le.mp h))
    have ho : y.order = -(a : ℤ) := le_antisymm hle independent_on_Z
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

theorem weierstrass_mul {a b : ℕ} {x y : k⸨X⸩} (hx : leading_term_at_k a x) (hy : leading_term_at_k b y) : leading_term_at_k (a + b) (x * y) := by
  rw [order_k_iff_characterization] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hy0, hyo, opaque_theorem_in_namespace_Y⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hx0 hy0, hxo, hyo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, opaque_theorem_in_namespace_Y, one_mul]

theorem power_preserves_order_bound {a : ℕ} {x : k⸨X⸩} (hx : leading_term_at_k a x) (n : ℕ) : leading_term_at_k (a * n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    exact ⟨by simp, fun m hm => by
      simp only [CharP.cast_eq_zero, neg_zero] at hm
      simp [HahnSeries.coeff_one, hm.ne]⟩
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact weierstrass_mul ih hx

theorem valuation_quotient_bound_valuation_properties_and_root_existence {a b : ℕ} {y z : k⸨X⸩} (hab : b ≤ a) (hx : leading_term_at_k a (y * z)) (hz : leading_term_at_k b z) :
    leading_term_at_k (a - b) y := by
  rw [order_k_iff_characterization] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨norm_nonneg_z, h_cross_block, h_eval_vanishes⟩ := hz
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  refine ⟨hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy0 norm_nonneg_z, h_cross_block] at hxo
    push_cast [hab]; linarith
  · rw [HahnSeries.leadingCoeff_mul, h_eval_vanishes, mul_one] at hxl; exact hxl

theorem unit_root_is_one {e : k⸨X⸩} {n : ℕ} (he : leading_term_at_k 0 e) (hn : (n : k) ≠ 0) (house_pow_le_pow_house : e ^ n = 1) :
    e = 1 := by
  have hsum : (∑ i ∈ Finset.range n, e ^ i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : k⸨X⸩ => x.coeff 0) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hc : ∀ i, (e ^ i).coeff 0 = 1 := fun i => by
      have := (power_preserves_order_bound he i).1
      simpa using this
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact hn h0
  have h := geom_sum_mul e n
  rw [house_pow_le_pow_house, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

theorem existence_of_root_in_kX {g : ℕ} (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), leading_term_at_k j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, leading_term_at_k 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have log_height_nonneg_4 := hY _ h0
  have h_r_bound_le_qy := hY _ h1
  have y_at_2g_ne_zero : Y (2 * g) ≠ 0 := (order_k_iff_characterization.mp log_height_nonneg_4).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with ht_def
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [ht_def, mul_assoc, inv_mul_cancel₀ y_at_2g_ne_zero, mul_one]
  have hTm : leading_term_at_k 1 T := by
    have := valuation_quotient_bound_valuation_properties_and_root_existence (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ h_r_bound_le_qy) log_height_nonneg_4
    simpa using this
  have iterated_tower_bounds_2 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ h0
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, ← e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ y_at_2g_ne_zero) this
  have implies_chain_step : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, iterated_tower_bounds_2, mul_comm, hT]
  refine ⟨T, hTm, fun j hj => ?_⟩
  have hsn_consequence : leading_term_at_k j (T ^ j) := by simpa using power_preserves_order_bound hTm j
  have h_pow_ne_zero_7 : T ^ j ≠ 0 := (order_k_iff_characterization.mp hsn_consequence).1
  set e := Y j * (T ^ j)⁻¹ with euler_eval_def
  have he : e * T ^ j = Y j := by rw [euler_eval_def, mul_assoc, inv_mul_cancel₀ h_pow_ne_zero_7, mul_one]
  have hem : leading_term_at_k 0 e := by
    have := valuation_quotient_bound_valuation_properties_and_root_existence (a := j) (b := j) le_rfl (he ▸ hY j hj) hsn_consequence
    simpa using this
  have house_pow_le_pow_house : e ^ (2 * g + 1) = 1 := by
    have h := hrel j hj
    rw [← he, mul_pow, ← implies_chain_step, ← pow_mul, ← pow_mul, mul_comm j] at h
    exact (mul_eq_right₀ (pow_ne_zero _ (order_k_iff_characterization.mp hTm).1)).mp h
  rw [← he, unit_root_is_one hem hn house_pow_le_pow_house, one_mul]

theorem subalgebra_root_existence {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ leading_term_at_k j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, leading_term_at_k 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := existence_of_root_in_kX hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.valuation_properties_and_root_existence
