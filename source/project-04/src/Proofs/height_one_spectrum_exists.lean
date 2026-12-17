module

public import Proofs.diophantine_approx_bounds_2

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open IsDedekindDomain NumberField Polynomial

theorem height_one_spectrum_exists_element (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ g, disc_and_norm_bound F S g :=
  ⟨max (discr F).natAbs (∏ v ∈ S, Ideal.absNorm v.asIdeal),
    (le_max_left _ _).trans Nat.lt_two_pow_self.le, (le_max_right _ _).trans Nat.lt_two_pow_self.le⟩

theorem specific_rational_bound : bounded_degree_integer_polynomial_annihilator 1 3 (2 / 3 : ℚ) := by
  refine ⟨C 3 * X + C (-2), fun h => ?_, natDegree_linear_le, fun i => ?_, ?_⟩
  · simpa using congrArg (fun P : ℤ[X] => P.coeff 0) h
  · rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    norm_num

theorem multisequence_property_implies {m : ℕ → ℕ → ℕ} (h : cardinality_bound_by_m m) :
    finiteness_of_good_reduction_j := fun F _ _ S => by
  obtain ⟨g, hg⟩ := height_one_spectrum_exists_element F S
  exact Set.finite_of_encard_le_coe (h F S g hg)

end valuation_height_bounds_4.diophantine_approximation_and_torsion
