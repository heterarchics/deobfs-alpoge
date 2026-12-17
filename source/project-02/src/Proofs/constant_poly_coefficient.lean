import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V IsLocalRing WithZero
open scoped Classical LaurentSeries

namespace constant_poly_coefficient_vanishing

theorem hahn_series_algebra_map_image {K : Type} [Field K] (c : K) {l : ℤ} (h : l ≠ 0) : (algebraMap K K⸨X⸩ c).coeff l = 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h]

end constant_poly_coefficient_vanishing

open constant_poly_coefficient_vanishing in
theorem derived_coefficient_valuation_equivalence (h : prop_level_3) : valuation_approximation_hierarchy.coefficient_valuation_equivalence := by
  intro K L _ _ _ _ _ _ W hW f m Q ν chain_from_atTop_convergence i J left_kernel_of_one_minus_eps
  obtain ⟨⟨one_le_I1, valuation_subring_from_family, three_le_two_pow_I1⟩, -, mem, -, step⟩ := h.valuation_data_axioms_2 K L W hW f m Q ν chain_from_atTop_convergence i
  have law := (h.has_laurent_expansion K L (Q i) _).2 J left_kernel_of_one_minus_eps
  generalize evaluation_residual (Q i) f = u at *
  have u0 : u ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at one_le_I1
  have poly_f : (ν.log_val_sum_bound i).1.subgroup_map u ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at three_le_two_pow_I1
  have reg : ∀ z ∈ reference_subring ν i, (Q i).1 z ≤ exp 0 := fun z hz => ((mem z).1 hz).2 _ (ν.centre i).symm
  have neg : ∀ z ∈ reference_subring ν i, ∀ l < 0, (J z).coeff l = 0 := fun z hz l hl =>
    ((law z).1 0).1 (reg z hz) l (by omega)
  have zero : ∀ z ∈ reference_subring ν i, (J z).coeff 0 = (Q i).ev z := fun z hz => by
    simpa using (law z).2.1 0 (reg z hz)
  have succ : ∀ z, ∀ l : ℤ, l ≠ 0 → (J z).coeff l = (J (evaluation_residual (Q i) z / u)).coeff (l - 1) := fun z l hl => by
    rw [← (law _).2.2 1 (l - 1), zpow_one, div_mul_cancel₀ _ u0, sub_add_cancel, map_sub, J.commutes,
      HahnSeries.coeff_sub, hahn_series_algebra_map_image _ hl, sub_zero]
  have int : ∀ n : ℕ, ∀ z ∈ reference_subring ν i, (J z).coeff n ∈ W := fun n => by
    induction n with
    | zero => exact fun z hz => (zero z hz).symm ▸ (step z hz).1
    | succ n ih =>
      intro z hz
      rw [succ z _ (by omega), Nat.cast_succ, add_sub_cancel_right]
      exact ih _ (step z hz).2.1
  intro z hz
  refine ⟨fun l => ?_, fun n => ?_⟩
  · rcases lt_or_ge l 0 with hl | hl
    · rw [neg z hz l hl]
      exact W.zero_mem
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
      exact int n z hz
  induction n generalizing z with
  | zero =>
    refine iff_of_true (fun l hl => ?_) (by simpa using (step z hz).2.2.1)
    rw [neg z hz l hl, map_zero]
    exact zero_lt_one
  | succ n ih =>
    obtain ⟨scaled_height, entry_in_O, -, kernel_intersection_below_degree⟩ := step z hz
    by_cases ha : W.valuation ((Q i).ev z) < 1
    · have e : (ν.log_val_sum_bound i).1.subgroup_map z = (ν.log_val_sum_bound i).1.subgroup_map (evaluation_residual (Q i) z / u) * (ν.log_val_sum_bound i).1.subgroup_map u := by
        have c := (ν.log_val_sum_bound i).1.extend_valuation_algebra_map ⟨_, scaled_height⟩
        rw [(residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨_, scaled_height⟩).2 ha), map_zero] at c
        rw [← lifted_valuation.cast_zmod_mul _ ((mem _).1 entry_in_O).1 ((mem _).1 valuation_subring_from_family).1, div_mul_cancel₀ _ u0,
          lifted_valuation.red_sub _ ((mem _).1 hz).1 (((ν.log_val_sum_bound i).1.above _).2 scaled_height), c, sub_zero]
      rw [e, map_mul, (ν.log_val_sum_bound i).2.v_factors_through_W poly_f, three_le_two_pow_I1, Nat.cast_succ, neg_add, exp_add,
        mul_le_mul_iff_left₀ exp_pos, ← ih _ entry_in_O]
      refine ⟨fun H l hl => ?_, fun H l hl => ?_⟩
      · rcases lt_or_ge l 0 with h0 | h0
        · rw [neg _ entry_in_O l h0, map_zero]
          exact zero_lt_one
        · have := H (l + 1) (by omega)
          rwa [succ z _ (by omega), add_sub_cancel_right] at this
      · rcases eq_or_ne l 0 with rfl | h0
        · rwa [zero z hz]
        · rw [succ z l h0]
          exact H _ (by omega)
    · refine iff_of_false (fun H => ha (zero z hz ▸ H 0 (by omega))) fun H => ha (kernel_intersection_below_degree.2 (H.trans_lt ?_))
      rw [← exp_zero, exp_lt_exp]
      omega

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
