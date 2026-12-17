module
public import Proofs.witt_vector_filtration_14
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.height_bound_implications.Core

def witt_vector_subgroup_from_scaled (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (ω : ι → ℝ) (u : ℝ) :
    valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (local_chart_data_theta_series_lie_algebra K n ι) where
  F x := (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (x * u)).toAddSubgroup
  one := by
    show (1 : local_chart_data_theta_series_lie_algebra K n ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((0 : ℤ) : ℝ) * u)
    simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω 0)) 0
  mul := fun {x y a b} ha hb => by
    show a * b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact norm_set_mul ha hb

theorem witt_vector_truncation_shift {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (n : ℕ)
    {D : WittVector p S} (hD : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m D) : valuation_weight_filtration.coeff_in_filter_scaled Φ ((n : ℤ) - 1) m (witt_partial_sum n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := valuation_weight_filtration.coeff_in_filter_scaled.poly_radius_teichmuller h0
  have hs : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]
    exact hD.add ht.int_neg_primrec
  have hneg : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (-1 : WittVector p S) := (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := Φ) (m := m)).int_neg_primrec
  refine valuation_weight_filtration.coeff_in_filter_scaled.G_sum fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).computable_rep_preserved_under_eq (by omega)

theorem frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_3 : frobenius_coefficient_bound_witt_vector_filtration_and_weighted_graded_2 := by
  intro p _ K _ _ n ι ω γ D hD j hj
  have hn : 1 ≤ n := by omega
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have key : ∀ (x : ℤ) (i : ℕ), ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
    intro x i
    have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hpn, pow_succ, mul_div_mul_right _ _ hp.ne']
    push_cast
    ring
  have h_mem_ideal_3 : valuation_weight_filtration.coeff_in_filter_scaled (witt_vector_subgroup_from_scaled p K n ω (γ / (p : ℝ) ^ (n - 1))) 1 (n - 1) D := fun i hi => by
    show D.coeff i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω (((1 * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)))
    rw [key 1 i, Int.cast_one, one_mul]
    exact hD i (by omega)
  have hI := witt_vector_truncation_shift n h_mem_ideal_3
  have hc : ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      ((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    rw [key _ j, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  refine ⟨?_, ?_⟩
  · have h := hI j (by omega)
    change (witt_partial_sum n D).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h
  · have h := hI.int_neg_primrec j (by omega)
    change (-witt_partial_sum n D).coeff j ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω ((((n : ℤ) - 1) * (p : ℤ) ^ j : ℤ) * (γ / (p : ℝ) ^ (n - 1))) at h
    rwa [hc] at h

end bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring
