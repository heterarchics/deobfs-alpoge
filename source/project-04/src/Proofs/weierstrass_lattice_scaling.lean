module
public import Proofs.weierstrass_p_lattice_3
import Proofs.lattice_scaling_invariants_2

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private lemma ratio_invariant_under_12th_power {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem weierstrass_scaled_lattice (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) (z : ℂ) :
    normalized_weierstrass_power k L' z = normalized_weierstrass_power k L (c * z) := by
  obtain ⟨hP, hg₂, hg₃⟩ := lattice_scaling_invariants L L' c hc h
  fin_cases k <;> simp only [normalized_weierstrass_power] <;> rw [hg₂, hg₃, hP] <;>
    exact ratio_invariant_under_12th_power hc (by ring) (by ring)

end valuation_height_bounds_4.entropy_structure
