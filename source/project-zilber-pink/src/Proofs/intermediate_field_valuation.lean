import Mathlib
import Proofs.approximation_valuation_bounds
import Proofs.bounded_integral_elements

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_valuation_bounds

theorem integral_monotone_in_radius {R R' : ℕ} {x : ℂ} (h : vanishing_ideal_cone_geometry R x) (l : R ≤ R') : vanishing_ideal_cone_geometry R' x := by
  obtain ⟨P, p0, p1, p2, two_pow_le_ack_three⟩ := h
  exact ⟨P, p0, p1.trans l, fun i => (p2 i).trans (by exact_mod_cast l), two_pow_le_ack_three⟩

theorem a1_le_a3 (R : ℕ) : A 1 R ≤ A 3 R := by
  show ack 6 R ≤ ack 6 (ack 6 (ack 6 R))
  exact ack_mono_right 6 ((lt_ack_right 6 R).le.trans (lt_ack_right 6 _).le)

theorem intermediate_field_bound_approximation_valuation_bounds_2_2 : intermediate_field_bound_approximation_valuation_bounds_2_3 := by
  intro R k z _ hf hr hz hH
  haveI := hf
  have l : (Module.finrank ℚ k : ℝ) ≤ Real.exp R :=
    (Nat.cast_le.2 hr).trans (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact integral_monotone_in_radius (almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.P.property_z_monotone_in_R (almost_complex_lattice_automorphic.conjecture_hypothesis_coercions.P.degree_2 hH hz l) le_rfl) (a1_le_a3 R)

end fast_growing_bounds_algebraic.approximation_valuation_bounds
