module
public import Proofs.scaled_section_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem step_function_character_composition_integrable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (c : step_function_structure_matrix_step_filtration_foundations M) (f : integral_element_structure M → ℝ) (htop : f (integral_element_structure.const ⊤) = 0)
    (hbot : f (integral_element_structure.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have entry_valuation_bound : ∀ 𝔟 : integral_element_structure M, 𝔟 ≤ integral_element_structure.const ⊤ := fun 𝔟 =>
    integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_top_eval]; exact le_top
  have h_bot_le_all : ∀ 𝔟 : integral_element_structure M, integral_element_structure.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_bot_eval_is_bot]; exact bot_le
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = integral_element_structure.const ⊤ :=
        le_antisymm (entry_valuation_bound _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = integral_element_structure.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (h_bot_le_all _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, house_zero_eq_zero_house_function_and_theta_polynomials a ha, norm_zero]

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem integrated_integrable (c : step_function_structure_matrix_step_filtration_foundations M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) :
    MeasureTheory.Integrable fun a => Z.prime_exponent_existence (c.step a) x q :=
  step_function_character_composition_integrable c (fun 𝔟 => Z.prime_exponent_existence 𝔟 x q) (Z.const_top_zero_additive_combinatorics_sieve x q) (Z.const_bot_zero_additive_combinatorics_sieve x q)

theorem z_function_nonneg (c : step_function_structure_matrix_step_filtration_foundations M) (x : OnePoint (algebraic_closure_zmod P)) (q : ℕ) : 0 ≤ Z.integrated c x q :=
  MeasureTheory.integral_nonneg fun a => Z.nonneg_additive_combinatorics_sieve_5 (c.deg a) x q

theorem z_function_monotone (c : step_function_structure_matrix_step_filtration_foundations M) (x : OnePoint (algebraic_closure_zmod P)) : Monotone fun q => Z.integrated c x q := fun _ _ h_q_3 =>
  MeasureTheory.integral_mono (Z.integrated_integrable c x _) (Z.integrated_integrable c x _)
    fun a => Z.monotone_scaled_section_coefficient_bounds (c.deg a) x h_q_3

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
