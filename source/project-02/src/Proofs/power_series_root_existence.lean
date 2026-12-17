import Proofs.valuation_root_existence

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.power_series_root_existence

open valuation_properties_and_root_existence

variable {k : Type} [Field k]

theorem existence_of_root_in_kX {g : ℕ} (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), leading_term_at_k j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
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
  have valuation_subring_integral_2 : T ≠ 0 := (order_k_iff_characterization.mp hTm).1
  have iterated_tower_bounds_2 : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ ⟨le_rfl, by omega⟩
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ y_at_2g_ne_zero) this
  have implies_chain_step : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, iterated_tower_bounds_2, mul_comm, hT]
  have step : ∀ j, 2 * g + 1 ≤ j → j ≤ 4 * g + 1 → T ^ j = Y j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact implies_chain_step
    | succ j hj ih =>
      intro hj'
      have ih := ih (by omega)
      have h_nat_degree_bound_3 := hY (j + 1) ⟨by omega, hj'⟩
      have hsn_consequence : leading_term_at_k (j + 1) (T ^ (j + 1)) := by simpa using power_preserves_order_bound hTm (j + 1)
      have h_pow_ne_zero_7 : T ^ (j + 1) ≠ 0 := pow_ne_zero _ valuation_subring_integral_2
      set e := Y (j + 1) * (T ^ (j + 1))⁻¹ with euler_eval_def
      have he : e * T ^ (j + 1) = Y (j + 1) := by rw [euler_eval_def, mul_assoc, inv_mul_cancel₀ h_pow_ne_zero_7, mul_one]
      have hem : leading_term_at_k 0 e := by
        have := valuation_quotient_bound_valuation_properties_and_root_existence (a := j + 1) (b := j + 1) le_rfl (he ▸ h_nat_degree_bound_3) hsn_consequence
        simpa using this
      have house_pow_le_pow_house : e ^ j = 1 := by
        have h := hrel j ⟨by omega, by omega⟩
        rw [← he, ← ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) j] at h
        exact (mul_eq_right₀ (pow_ne_zero _ valuation_subring_integral_2)).mp h
      rw [← he, unit_root_is_one hem (hn j (by omega) (by omega)) house_pow_le_pow_house, one_mul]
  refine ⟨T, hTm, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj.1 with h | h
  · rw [← h]; exact iterated_tower_bounds_2
  · exact step j h hj.2

theorem subalgebra_root_existence {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0)
    (Y : ℕ → k⸨X⸩) (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ leading_term_at_k j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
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

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.power_series_root_existence
