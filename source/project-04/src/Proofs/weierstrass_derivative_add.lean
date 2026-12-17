module

public import Proofs.weierstrass_addition_formula_2

public section

namespace valuation_height_bounds_4

open Filter Topology

private theorem weierstrass_p_injective_mod_lattice_valuation_height_bounds_5_4 {L : PeriodPair} {z w : ℂ}
    (h : L.weierstrassP z ≠ L.weierstrassP w) : z + w ∉ L.lattice := by
  intro hzw
  apply h
  have hw : w = -z + ((⟨z + w, hzw⟩ : L.lattice) : ℂ) := by simp
  rw [hw, L.weierstrassP_add_coe, L.weierstrassP_neg]

theorem weierstrass_parametrization_main_valuation_height_bounds_5_3 : weierstrass_parametrization_main_valuation_height_bounds_5_2 := by
  intro hderiv bound_add_diophantine_approximation_bounds_7 L z w hz hw hzw
  obtain ⟨hP, hP'⟩ := hderiv L z hz
  have hsum : HasDerivAt (fun u ↦ L.weierstrassP (u + w)) (L.derivWeierstrassP (z + w)) z :=
    (hderiv L (z + w) (weierstrass_p_injective_mod_lattice_valuation_height_bounds_5_4 hzw)).1.comp_add_const z w
  have eventually_near_zero_3 := (hP'.sub_const (L.derivWeierstrassP w)).div (hP.sub_const (L.weierstrassP w))
    (sub_ne_zero.2 hzw)
  have hrhs := (((eventually_near_zero_3.pow 2).div_const 4).sub hP).sub_const (L.weierstrassP w)
  have heq : (fun u ↦ weierstrass_addition_slope L u w ^ 2 / 4 - L.weierstrassP u - L.weierstrassP w) =ᶠ[𝓝 z]
      fun u ↦ L.weierstrassP (u + w) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      hP.continuousAt.eventually_ne hzw] with u hu kernel_nonzero
    exact (bound_add_diophantine_approximation_bounds_7 L u w hu hw kernel_nonzero).symm
  rw [hsum.unique (hrhs.congr_of_eventuallyEq heq.symm), bound_add_diophantine_approximation_bounds_7 L z w hz hw hzw]
  have h₁ := L.derivWeierstrassP_sq z hz
  have h₂ := L.derivWeierstrassP_sq w hw
  have hd := sub_ne_zero.2 hzw
  simp only [weierstrass_addition_slope, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize L.weierstrassP z = x₁, L.weierstrassP w = x₂, L.derivWeierstrassP z = y₁,
    L.derivWeierstrassP w = y₂ at *
  field_simp
  linear_combination (y₁ - y₂) * (h₂ - h₁)

end valuation_height_bounds_4
