module
public import Proofs.squarefree_value_density_3

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3

theorem smooth_divisor_existence_instance : smooth_divisor_existence := by
  intro d Y Z hY h_diff_at_3 morphism_evaluation_at_points
  have moller_character_formula : d ≠ 0 := by omega
  have hex : ∃ e, e ∣ d ∧ Y < e := ⟨d, dvd_refl d, h_diff_at_3⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨hed, tau_im_bound⟩ := Nat.find_spec hex
  rw [← he] at hed tau_im_bound
  refine ⟨e, hed, tau_im_bound, ?_⟩
  have he1 : e ≠ 1 := by omega
  set p := e.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime he1
  have hpe : p ∣ e := Nat.minFac_dvd e
  have prime_int_p : p ≤ Z :=
    morphism_evaluation_at_points p (Nat.mem_primeFactors.2 ⟨hpp, hpe.trans hed, moller_character_formula⟩)
  have h_fourth_component_3 : e / p ∣ d := (Nat.div_dvd_of_dvd hpe).trans hed
  have h_prime_zeta_trunc : e / p < e := Nat.div_lt_self (by omega) hpp.one_lt
  have h_root_exists : e / p ≤ Y := by
    by_contra h
    exact Nat.find_min hex (he ▸ h_prime_zeta_trunc) ⟨h_fourth_component_3, by omega⟩
  calc e = e / p * p := (Nat.div_mul_cancel hpe).symm
    _ ≤ Y * Z := Nat.mul_le_mul h_root_exists prime_int_p

end bounded_height_framework.squarefree_value_density_3
