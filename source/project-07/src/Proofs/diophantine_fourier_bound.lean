module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

theorem fourier_coefficient_bound_via_diophantine_quadruple_cases (hQ : gowers_count_monotonicity_and_subadditivity) (hD : sphere_quadruple_bounds) (hC : sumset_degeneracy_trichotomy) (hS : orthogonal_decomposition)
    (hT : epsilon_power_bound_case2) (hU : epsilon_power_bound_case3) (C : ℝ → ℝ) (hP : diophantine_quadruple_condition C) :
    fourier_coefficient_bound_gowers_sphere_energy_bounds (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  intro ε hε n a hn
  set m := l2_mass_on_sphere 4 n a ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  have hS' := hS C hP ε hε n a hn
  have hT' := hT C hP ε hε n a hn
  have hU' := hU C hP ε hε n a hn
  have hD' := hD 4 n a
  have hmono := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))))) a).1 (by
        intro x₁ x₂ x₃ x₄ h
        rcases hC 4 x₁ x₂ x₃ x₄ h with h' | h' | h' | h' <;> tauto)
  have e1 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) ∨
      ((x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)))) a).2.1
  have e2 := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ + x₂) (x₁ - x₃) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) ∨
      (x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃))) a).2.1
  have eval_rename_sum_inr_eq_aeval_map := (hQ 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₃) (x₁ + x₂) (x₁ - x₄))
    (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a).2.1
  have h3 : 3 * m ≤ 3 * ((n : ℝ) ^ ε * m) := by nlinarith
  unfold additive_energy
  nlinarith [hmono, e1, e2, eval_rename_sum_inr_eq_aeval_map, hS', hT', hU', hD', h3]

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
