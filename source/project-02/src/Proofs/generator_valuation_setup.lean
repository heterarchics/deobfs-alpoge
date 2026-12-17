import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem generator_valuation_properties_from_setup : implication_prop_f_g_to_j := by
  intro grothendieck_group K L Ω F _ _ _ _ _ _ t ht X b S M hP β n q
  have cl := grothendieck_group.def_X
  obtain ⟨f2, v1, v2, one_le_I1⟩ := K.eval_term L Ω F t ht X b S M hP β
  have go := fun h => (K.cond_reduced_basis_2 L Ω F t ht X b S M hP β h).2
  generalize M.gen X β = g at *
  have g_at_base : g ≠ 0 := fun h => by simp [h, reduction_problem_data.minimal_bound_implies_main] at v1
  have e : ∀ i, q * g ^ n = q / X.D (M.z i) ^ n * (g / X.D (M.z i) ^ (-1 : ℤ)) ^ n := fun i => by
    have := zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have psi_beta : ∀ i, M.minimal_bound_implies_main X (-1) i g = 1 → M.v i (q * g ^ n) = M.minimal_bound_implies_main X n i q := fun i h => by
    rw [e i, map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one, reduction_problem_data.minimal_bound_implies_main]
  have s0 := ((K.skel L S).2.2.1 β).1
  have u0 := div_ne_zero (show M.scaled_reduction X (-1) g β.1 ≠ 0 from (hP.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one v1.le).1 v1) s0
  refine ⟨psi_beta _ v1, psi_beta _ v2, fun q0 x hx => ?_, _, zpow_ne_zero n u0, ?_, fun h => ?_, fun h => ?_⟩
  · rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ q0 (zpow_ne_zero _ g_at_base), x.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio g_at_base, f2 x hx]
  · rw [β.2.valuation_int_pow_scales cl.valuation_log_index_multiplicative_height_valuation_decompositio u0, one_le_I1, mul_zero]
  · rw [β.2.valuation_of_power_valuation_power_properties cl u0 one_le_I1, β.2.val_one_eq cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx (c := 1) (by simpa using go h),
      one_zpow]
  · rw [e β.1, hP.cast_zmod_mul _ _ _ h (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]), hP.tocompatible_valuation_axioms.valuation_pow_unit v1,
      mul_assoc, ← mul_zpow, mul_div_cancel₀ _ s0]
    rfl

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
