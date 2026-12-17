import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.kummer_subgroup_structure

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem primitive_root_implies_complex_place_congruence_subgroups_and_frobenius {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (v : InfinitePlace K) : v.IsComplex := by
  by_contra h
  have hr : v.IsReal := not_isComplex_iff_isReal.mp h
  set ψ : K →+* ℝ := embedding_of_isReal hr with hψ
  have hp : IsPrimitiveRoot (ψ ζ) n := hζ.map_of_injective ψ.injective
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by omega
  have h1 : |ψ ζ| ^ n = 1 := by rw [← abs_pow, hp.pow_eq_one, abs_one]
  have h2 : |ψ ζ| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) quadratic_form_real_part_nonnegativity).mp h1
  have h3 : ψ ζ ^ 2 = 1 := by rw [← sq_abs, h2, one_pow]
  have h4 : n ∣ 2 := (hp.pow_eq_one_iff_dvd 2).mp h3
  have h5 := Nat.le_of_dvd (by norm_num) h4
  omega

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
