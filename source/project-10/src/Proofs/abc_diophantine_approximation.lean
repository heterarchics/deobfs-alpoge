module
public import Proofs.abc_quality_growth_bound
public import Proofs.discriminant_volume_counting

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds

theorem exists_K_satisfying (h : abc_conjecture) : ∃ K : ℕ → ℕ, approximation_property_K K := by
  choose K hK using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈K n⌉₊, fun n a b c ha hb hab habc => ?_⟩
  refine (hK n a b c ha hb hab habc).trans ?_
  gcongr
  exact Nat.le_ceil _

theorem exists_C_satisfying (h : counting_bound_arbitrary_exponent) : ∃ C : ℕ → ℕ, counting_bound_C C := by
  choose C hC using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈C n⌉₊, fun n X Y hX hY S hS => (hC n X Y hX hY S hS).trans ?_⟩
  have : 0 ≤ Y * X ^ (1 / ((n : ℝ) + 1)) := by positivity
  calc C n * Y * X ^ (1 / ((n : ℝ) + 1)) = C n * (Y * X ^ (1 / ((n : ℝ) + 1))) := by ring
    _ ≤ ⌈C n⌉₊ * (Y * X ^ (1 / ((n : ℝ) + 1))) := by gcongr; exact Nat.le_ceil _
    _ = _ := by ring

theorem conjunction_implies (h₁ : abc_quality_triple_properties) (h₂ : abc_quality_triple_implies_nat_bound)
    (h₃ : abc_triple_implies_real_bound_abc_discriminant_gcd_2) (h₄ : growth_bound_holds_for_all_valid_K) (h₅ : abc_triple_implies_multiplicity_bound) (h₆ : prime_power_of_two_subexponential_abc_discriminant_gcd_3)
    (h₇ : counting_bound_implies_constant_bound) (h₈ : constant_bound_implies_growth_property) : card_bound_derived_from_k_and_c :=
  fun K C hK hC => h₈ (h₃ h₁ (h₂ h₁)) K C (h₄ K hK)
    (h₇ (h₃ h₁ (h₂ h₁)) (h₅ h₁) h₆ K C hK (h₄ K hK) hC)

theorem implies_2 (h : card_bound_derived_from_k_and_c) (h₆ : prime_power_of_two_subexponential_abc_discriminant_gcd_3)
    (h₉ : implies_lattice_point_bound) (h₁₀ : box_cardinality) (h₁₁ : combined_bounds_implies_property) : nonzero_bound_derived_from_k_and_c :=
  fun K C hK hC => h₁₁ _ (h K C hK hC) (h₉ h₆) h₁₀

theorem implies_x (h : card_bound_derived_from_k_and_c) (h' : nonzero_bound_derived_from_k_and_c)
    (h₁₂ : height_norm_inequality) (h₁₃ : combined_conditions_implies_final_property) : nonzero_z_bound_from_kc :=
  fun K C hK hC => h₁₃ _ _ (h K C hK hC) (h' K C hK hC) h₁₂

theorem implies_3 (h : card_bound_derived_from_k_and_c) (h₁ : volume_asymptotic_formula)
    (h₂ : tail_volume_bound_abc_discriminant_gcd_3) (h₃ : fiber_count_approximation) (h₄ : sum_approximates_volume) (h₅ : set_finiteness)
    (h₆ : first_implication_chain_abc_discriminant_gcd) (h₇ : mobius_inversion_formula_abc_discriminant_gcd) (h₈ : zeta_partial_sum_convergence_abc_discriminant_gcd_2)
    (h₉ : second_implication_chain_abc_discriminant_gcd_2) (h₁₀ : bound_transfer_abc_discriminant_gcd_3) (h₁₁ : final_deduction) :
    composite_diophantine_approximation_property_abc_discriminant_gcd_3 :=
  fun K C hK hC => h₁₁ _ (h₉ h₁ h₂ (h₆ h₃ h₄ h₅) h₅ h₇ h₈) h₁ h₅ (h₁₀ _ (h K C hK hC))

theorem implies_card_bound_from_kc (h : card_bound_derived_from_k_and_c) : epsilon_bound_implication_z_version := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_K_satisfying hA
  obtain ⟨C, hC⟩ := exists_C_satisfying hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨amplified_bound_n K C n, fun X Z hX morphism_evaluation_at_points S hS => (h K C hK hC n X Z hX morphism_evaluation_at_points S hS).trans ?_⟩
  gcongr

theorem implies_nonzero_bound_from_kc (h : nonzero_bound_derived_from_k_and_c) : epsilon_bound_implication_nonzero_version := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_K_satisfying hA
  obtain ⟨C, hC⟩ := exists_C_satisfying hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨bound_with_offset (amplified_bound_n K C) n, fun X hX S hS => (h K C hK hC n X hX S hS).trans ?_⟩
  gcongr

theorem nonzero_z_bound_from_epsilon_implication (h : nonzero_z_bound_from_kc) : epsilon_bound_implication_nonzero_z_abc_discriminant_gcd_3 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_K_satisfying hA
  obtain ⟨C, hC⟩ := exists_C_satisfying hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨sum_of_two_params (amplified_bound_n K C) (bound_with_offset (amplified_bound_n K C)) n,
    fun X Z hX morphism_evaluation_at_points S hS => (h K C hK hC n X Z hX morphism_evaluation_at_points S hS).trans ?_⟩
  gcongr

theorem diophantine_approximation_implies_lattice_counting (h : composite_diophantine_approximation_property_abc_discriminant_gcd_3) : implies_counting_lattice_points_abc_discriminant_gcd_3 := by
  intro hA hC σ hσ ε hε
  obtain ⟨K, hK⟩ := exists_K_satisfying hA
  obtain ⟨C, hC⟩ := exists_C_satisfying hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨constant_plus_param (amplified_bound_n K C) n, fun X hX => ?_⟩
  obtain ⟨S, hS, hb⟩ := h K C hK hC σ hσ n X hX
  refine ⟨S, hS, hb.trans ?_⟩
  gcongr

end valuation_height_bounds_4.abc_discriminant_gcd
