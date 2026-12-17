import Proofs.height_one_spectrum_conjecture
import Proofs.minimal_height_bound

namespace bounded_height_framework.scheme_height_bounds

open NumberField IsDedekindDomain

def exists_height_one_spectrum_conditions : Prop := ∃ (C : smooth_proper_integral_curve ℚ) (l : HeightOneSpectrum (𝓞 ℚ)), 3 ≤ C.genus_2 ∧ count_in_N C l ≠ 0 ∧
  minimal_height_bound C l ≤ 3 / 2 ∧ 3 ≤ threshold_power C l

theorem polynomial_derivations_and_arithmetic_geometry.modified_energy_functional (h : minimal_height_bound_properties) : conjecture_height_one_spectrum_property → exists_height_one_spectrum_conditions := by
  rintro ⟨C, l, h3, h1, h0, -⟩
  have h4 : 1 ≤ count_in_N C l := le_iInf₂ fun ν hν => by
    exact_mod_cast Nat.pos_of_ne_zero fun e => h0 (e ▸ hν)
  refine ⟨C, l, h3, (zero_lt_one.trans_le h4).ne', ((h ℚ C l (by omega)).2.2 _ h1).trans ?_, ?_⟩
  · have : (3 : ℝ) ≤ C.genus_2 := by exact_mod_cast h3
    rw [genus_slope_function, if_pos (by linarith)]
    norm_num
  · refine ENat.toNat_le_toNat (m := 3) (le_min ?_ (le_mul_of_one_le_right' h4))
      ((min_le_left _ _).trans_lt (ENat.coe_lt_top _)).ne
    exact_mod_cast (by omega : 3 ≤ 2 * C.genus_2 - 2)

end bounded_height_framework.scheme_height_bounds
