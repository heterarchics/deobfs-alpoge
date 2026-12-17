module
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities
public import Proofs.step_projection_volume

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem step_sum_formula {k : ℕ} (E : h.matrix_family_structure k) {p : L × L} (hp : p ≠ 0) :
    h.conductor_sum (E.prime_power_vanishing.box_sum_over_finite_set p) = ∑ j ∈ Finset.range (2 * E.is_real_vector), -h.normalized_degree ((E.prime_power_vanishing.box_sum_over_finite_set p).step (E.is_real_vector - j)) := by
  classical
  haveI : Infinite L := inferInstance
  obtain ⟨hc, htop, hbot⟩ := matrix_step_filtration_foundations.matrix_step_function_data_structure.bound_at_infinity E.tomatrix_step_function_data_structure hp
  set y := E.prime_power_vanishing.box_sum_over_finite_set p with hy
  set R := E.is_real_vector with hR
  have h0 : h.normalized_degree (⊤ : h.W.M.Sub Unit) = 0 := Ext.height_top_submodule_zero h.toExt
  have h1 : h.normalized_degree (⊥ : h.W.M.Sub Unit) = 0 := Ext.height_bot_submodule_zero h.toExt
  have h_zero_locus_prop : (Finset.range (2 * R)).image (fun j : ℕ => (R : ℤ) - j) = Finset.Ioc (-(R : ℤ)) R := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hn
      exact ⟨(R - n).toNat, by omega, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * R), -h.normalized_degree (y.step (R - j)) =
      ∑ n ∈ Finset.Ioc (-(R : ℤ)) R, -h.normalized_degree (y.step n) := by
    rw [← h_zero_locus_prop, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hsum]
  have existence_special_eigenvector : ∀ a : ℝ, h.normalized_degree (y.step a) = ∑ n ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.normalized_degree (y.step n)) a := by
    intro a
    have hind : ∀ n : ℤ, (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.normalized_degree (y.step n)) a =
        if ⌈a⌉ = n then h.normalized_degree (y.step a) else 0 := by
      intro n
      by_cases hn : ⌈a⌉ = n
      · have hmem : a ∈ Set.Ioc ((n : ℝ) - 1) n := by
          rw [← hn]
          exact ⟨by linarith [Int.ceil_lt_add_one a], Int.le_ceil a⟩
        rw [Set.indicator_of_mem hmem, if_pos hn, hc a, hn]
      · have hmem : a ∉ Set.Ioc ((n : ℝ) - 1) n := by
          rintro ⟨h_coeff_eq_15, h2'⟩
          exact hn ((Int.ceil_eq_iff).2 ⟨by linarith, h2'⟩)
        rw [Set.indicator_of_notMem hmem, if_neg hn]
    rw [Finset.sum_congr rfl (fun n _ => hind n),
      Finset.sum_ite_eq (Finset.Ioc (-(R : ℤ)) R) ⌈a⌉ (fun _ => h.normalized_degree (y.step a))]
    by_cases opaque_X_property_from_group_data : ⌈a⌉ ∈ Finset.Ioc (-(R : ℤ)) R
    · rw [if_pos opaque_X_property_from_group_data]
    · rw [if_neg opaque_X_property_from_group_data]
      rw [Finset.mem_Ioc] at opaque_X_property_from_group_data
      rcases not_and_or.1 opaque_X_property_from_group_data with hlo | hhi
      · have hle : a ≤ -(R : ℝ) := by
          have : ⌈a⌉ ≤ -(R : ℤ) := not_lt.1 hlo
          have : (⌈a⌉ : ℝ) ≤ -(R : ℝ) := by exact_mod_cast this
          linarith [Int.le_ceil a]
        have : y.step a = ⊤ := top_unique (htop ▸ y.anti hle)
        rw [this, h0]
      · have independent_on_Z : (R : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
          have : (R : ℤ) + 1 ≤ ⌈a⌉ := by omega
          exact_mod_cast this
        have : y.step a = ⊥ := by
          rw [hc a]
          exact bot_unique (hbot ▸ y.anti independent_on_Z)
        rw [this, h1]
  rw [show h.conductor_sum y = -∫ a, h.normalized_degree (y.step a) from rfl]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall existence_special_eigenvector)]
  rw [MeasureTheory.integral_finset_sum _ (fun n _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (MeasureTheory.integrableOn_const (by simp)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  simp

end additive_combinatorics_sieve.Field.field_error_bound_existence
