module

public import Mathlib

@[expose] public section

namespace valuation_height_bounds_3

variable {p : ℕ} [Fact p.Prime]

theorem quadratic_residue_galois_field (b c : ZMod p) :
    ∃ z : GaloisField p 2, z ^ 2 + algebraMap (ZMod p) (GaloisField p 2) b * z +
      algebraMap (ZMod p) (GaloisField p 2) c = 0 := by
  set f : Polynomial (ZMod p) := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    with hf
  have total_coeff_degree : f.natDegree = 2 := by rw [hf]; compute_degree!
  obtain ⟨g, hirr, hgf⟩ : ∃ g : Polynomial (ZMod p), Irreducible g ∧ g ∣ f :=
    ⟨_, Polynomial.irreducible_factor f, Polynomial.factor_dvd_of_natDegree_ne_zero (by omega)⟩
  have : Fact (Irreducible g) := ⟨hirr⟩
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => by simp [h] at total_coeff_degree
  have hle : g.natDegree ≤ 2 := total_coeff_degree ▸ Polynomial.natDegree_le_of_dvd hgf rational_in_zmultiples_implies_zero
  have hpos : 0 < g.natDegree := hirr.natDegree_pos
  have hdvd : Module.finrank (ZMod p) (AdjoinRoot g) ∣
      Module.finrank (ZMod p) (GaloisField p 2) := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      GaloisField.finrank p two_ne_zero]
    rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with h | h <;> simp [h]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  refine ⟨φ (AdjoinRoot.root g), ?_⟩
  have bounded_integral_power_and_root : Polynomial.aeval (φ (AdjoinRoot.root g)) f = 0 := by
    obtain ⟨h, hh⟩ := hgf
    rw [Polynomial.aeval_algHom_apply, hh, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self,
      zero_mul, map_zero]
  simpa [hf] using bounded_integral_power_and_root

end valuation_height_bounds_3
