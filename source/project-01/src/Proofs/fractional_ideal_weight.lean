import Proofs.witt_filtration_axioms

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.ratio_in_submodule

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem one_in_valuation_ring : (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0 := by
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 0)) 0

def fractional_ideal_from_element (d : local_chart_data_theta_series_lie_algebra K n ι) (hd : d ≠ 0) (lam : ℝ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (FractionRing (local_chart_data_theta_series_lie_algebra K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (local_chart_data_theta_series_lie_algebra K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using one_in_valuation_ring (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (local_chart_data_theta_series_lie_algebra K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := norm_set_mul hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem fractional_ideal_monotone (d : local_chart_data_theta_series_lie_algebra K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 lam) : Monotone (fractional_ideal_from_element (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (local_chart_data_theta_series_lie_algebra K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem weight_filtration_main_theorem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    witt_inverse_coefficient_bound p K n := by
  intro ι c derivation_structure_standard_etale_charts hn hD0 h_etale_chart_2 E hE j hj
  have : CharP (FractionRing (local_chart_data_theta_series_lie_algebra K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (local_chart_data_theta_series_lie_algebra K n ι))).injective p
  set d : FractionRing (local_chart_data_theta_series_lie_algebra K n ι) := algebraMap _ _ (derivation_structure_standard_etale_charts.coeff 0) with d_finrank
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with h_lam_def
  have h_deg : ∀ i < n, derivation_structure_standard_etale_charts.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := h_etale_chart_2 i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [h_lam_def, pow_succ]; ring] at this
    exact this
  have hc0 : derivation_structure_standard_etale_charts.coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 lam := by simpa using h_deg 0 hn
  have hm := fractional_ideal_monotone (p := p) (derivation_structure_standard_etale_charts.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (local_chart_data_theta_series_lie_algebra K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) derivation_structure_standard_etale_charts with hx_def
  have h_analytic_at_4 : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (derivation_structure_standard_etale_charts.coeff i) := fun i => by
    rw [hx_def, valuation_weight_filtration.teichmuller_times_witt_coeff, WittVector.map_coeff]
  have h_log_height_nonneg_4 : X.coeff 0 = 1 := by rw [h_analytic_at_4, pow_zero, pow_one, ← d_finrank, inv_mul_cancel₀ hd]
  have hXR : valuation_weight_filtration.coeff_in_filter_shifted (fractional_ideal_from_element (p := p) (derivation_structure_standard_etale_charts.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using one_in_valuation_ring (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [h_log_height_nonneg_4]; simp
    · refine ⟨derivation_structure_standard_etale_charts.coeff 0 ^ (k * p ^ (k + 1)) * derivation_structure_standard_etale_charts.coeff (k + 1), ?_, ?_⟩
      · have := norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hc0 (k * p ^ (k + 1))) (h_deg (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, h_analytic_at_4,
          ← d_finrank, map_mul, map_pow, ← d_finrank, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (derivation_structure_standard_etale_charts.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (derivation_structure_standard_etale_charts.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (valuation_weight_filtration.coeff_in_filter_shifted.pow hm hXR (p ^ m - 1)).toI hm
  have h_eval_ne_prob : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [hx_def, mul_comm E, mul_assoc, hE, mul_one]
  have pred_trace : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := valuation_weight_filtration.unit_witt_vector_frobenius_truncation (m := m) h_log_height_nonneg_4
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have h_pow_bound_13 : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [h_pow_bound_13, ← mul_assoc, h_eval_ne_prob]
  have den_inverse : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) pred_trace
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, valuation_weight_filtration.teichmuller_times_witt_coeff] at this
    exact this
  obtain ⟨B, hB, h_bound_exponent_eq⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hB a ha).trans ?_
    rw [h_lam_def]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [den_inverse, ← h_bound_exponent_eq, map_pow, ← d_finrank,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
