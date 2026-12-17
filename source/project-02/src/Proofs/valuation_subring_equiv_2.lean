import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V WithZero smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data ultraproduct_valuation_hierarchy
open scoped Classical

theorem local_theorem_b_valuation_subring_equivalence (_h : prop_level_10_valuation_approximation_hierarchy_2) : valuation_approximation_hierarchy.valuation_subring_equivalence_valuation_approximation_hierarchy := by
  intro K L _ _ _ _ Φ d S U γ κ ⟨h_gamma_nonneg, i, j, hi, hj, e⟩
  have index_three : 0 < U.valuation (S.B j) := by
    obtain ⟨j', h'⟩ := Function.ne_iff.1 S.nonzero_condition_2
    exact (zero_lt_iff.2 ((map_ne_zero _).2 h')).trans_le (hj j')
  have mem : ∀ i' j', S.A i' ≠ 0 → (κ ^ Φ.k * S.B j' / S.A i' ∈ (U : Set L) ↔
      U.valuation κ ^ Φ.k * U.valuation (S.B j') ≤ U.valuation (S.A i')) := fun i' j' a => by
    rw [SetLike.mem_coe, ← U.valuation_le_one_iff, map_div₀, map_mul, map_pow,
      div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a))]
  constructor
  · rintro ⟨i', a, h'⟩
    have := (((mem i' j a).1 (h' j)).trans (hi i')).trans_eq e
    exact (pow_le_pow_iff_left₀ zero_le zero_le Φ.pos.ne').1 (le_of_mul_le_mul_right this index_three)
  · intro le
    have a : S.A i ≠ 0 := (map_ne_zero U.valuation).1 (by
      rw [e]; exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 h_gamma_nonneg)) index_three.ne')
    exact ⟨i, a, fun j' => (mem i j' a).2 (e ▸ mul_le_mul' (pow_le_pow_left₀ zero_le le _) (hj j'))⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
