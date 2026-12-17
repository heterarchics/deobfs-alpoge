module
public import Proofs.weierstrass_parametrization_2

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization

open Polynomial Module

namespace root_adjoining_finite_extension

theorem root_adjoins_finite_extension_root_adjoining_finite_extension (M : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [FiniteDimensional ℚ M]
    (g : hypothesis_bundle_discriminant_height_main[X]) (hg : g ≠ 0) (hc : ∀ i, g.coeff i ∈ M) (r : hypothesis_bundle_discriminant_height_main) (hr : g.IsRoot r) :
    ∃ M' : IntermediateField ℚ hypothesis_bundle_discriminant_height_main, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ g.natDegree * finrank ℚ M ∧ r ∈ M' := by
  obtain ⟨g', hg'⟩ : g ∈ Polynomial.lifts (algebraMap M hypothesis_bundle_discriminant_height_main) :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hc n⟩, rfl⟩
  have height_invariance_under_field_embedding : map (algebraMap M hypothesis_bundle_discriminant_height_main) g' = g := hg'
  have total_coeff_degree : g'.natDegree = g.natDegree := by
    rw [← height_invariance_under_field_embedding, natDegree_map_eq_of_injective (algebraMap M hypothesis_bundle_discriminant_height_main).injective]
  have h_hg_at_zero : g' ≠ 0 := by rintro rfl; exact hg (by simp [← height_invariance_under_field_embedding])
  have bounded_integral_power_and_root : aeval r g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, height_invariance_under_field_embedding]; exact hr
  have hint : IsIntegral M r := (show IsAlgebraic M r from ⟨g', h_hg_at_zero, bounded_integral_power_and_root⟩).isIntegral
  set E := IntermediateField.adjoin M ({r} : Set hypothesis_bundle_discriminant_height_main) with hE
  have h_claim_6 : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ M E
  refine ⟨E.restrictScalars ℚ, fun x hx => ?_, hfin, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact E.algebraMap_mem ⟨x, hx⟩
  · have h_generic : Module.Free M E := Module.Free.of_divisionRing M E
    have hmul : finrank ℚ M * finrank M E = finrank ℚ E := Module.finrank_mul_finrank ℚ M E
    have hle : finrank M E ≤ g.natDegree := by
      rw [hE, IntermediateField.adjoin.finrank hint, ← total_coeff_degree]
      exact natDegree_le_of_dvd (minpoly.dvd M r bounded_integral_power_and_root) h_hg_at_zero
    calc finrank ℚ (E.restrictScalars ℚ) = finrank ℚ E := rfl
      _ = finrank ℚ M * finrank M E := hmul.symm
      _ ≤ g.natDegree * finrank ℚ M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
  · exact IntermediateField.mem_adjoin_simple_self M r

theorem all_roots_adjoin_bounded_extension (n : ℕ) : ∀ (M : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [FiniteDimensional ℚ M]
    (f : hypothesis_bundle_discriminant_height_main[X]), f ≠ 0 → f.natDegree ≤ n → (∀ i, f.coeff i ∈ M) →
    ∃ M' : IntermediateField ℚ hypothesis_bundle_discriminant_height_main, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ n.factorial * finrank ℚ M ∧ ∀ r, f.IsRoot r → r ∈ M' := by
  induction n with
  | zero =>
    intro M _ f hf hn _
    refine ⟨M, le_rfl, inferInstance, by simp, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hn)] at hr hf
    exact absurd (by simpa using hr) (by simpa using hf)
  | succ n ih =>
    intro M _ f hf hn hc
    by_cases bounded_integral_power_and_root : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := bounded_integral_power_and_root
      obtain ⟨M₁, hM₁, h_compatibility, q1_nat_degree, hr₁⟩ := root_adjoins_finite_extension_root_adjoining_finite_extension M f hf hc r hr
      set q := f /ₘ (X - C r) with hq
      have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
      have zero_character_bounded_denominator : q ≠ 0 := by rintro h; rw [h, mul_zero] at hfq; exact hf hfq.symm
      have hq_bound : q.natDegree ≤ n := by
        rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
      have hqc : ∀ i, q.coeff i ∈ M₁ := fun i => by
        rw [hq, coeff_divByMonic_X_sub_C]
        exact sum_mem fun j _ => mul_mem (pow_mem hr₁ _) (hM₁ (hc j))
      obtain ⟨M₂, hM₂, fiber_finite, h_total_degree_2, h_inductive_step_3⟩ := ih M₁ q zero_character_bounded_denominator hq_bound hqc
      refine ⟨M₂, hM₁.trans hM₂, fiber_finite, ?_, fun s hs => ?_⟩
      · calc finrank ℚ M₂ ≤ n.factorial * finrank ℚ M₁ := h_total_degree_2
          _ ≤ n.factorial * ((n + 1) * finrank ℚ M) :=
            Nat.mul_le_mul_left _ (q1_nat_degree.trans (Nat.mul_le_mul_right _ hn))
          _ = (n + 1).factorial * finrank ℚ M := by rw [Nat.factorial_succ]; ring
      · rw [← hfq, IsRoot, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at hs
        rcases hs with rfl | hs
        · exact hM₂ hr₁
        · exact h_inductive_step_3 s hs
    · push Not at bounded_integral_power_and_root
      exact ⟨M, le_rfl, inferInstance,
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _), fun r hr => absurd hr (bounded_integral_power_and_root r)⟩

end root_adjoining_finite_extension

open root_adjoining_finite_extension in
theorem root_adjoins_finite_extension_restated : root_adjoining_finite_extension := by
  intro K δ f _ hδ hf total_coeff_degree hc
  have hg : (X ^ 12 - C (δ ^ 12) : hypothesis_bundle_discriminant_height_main[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have alg_elem_in_bot_over_alg_closed : ∀ i, (X ^ 12 - C (δ ^ 12) : hypothesis_bundle_discriminant_height_main[X]).coeff i ∈ K := fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp [hδ, sub_mem, one_mem, zero_mem]
  have hgr : (X ^ 12 - C (δ ^ 12) : hypothesis_bundle_discriminant_height_main[X]).IsRoot δ := by simp
  obtain ⟨K₁, hK₁, h_compatibility, q1_nat_degree, hδ₁⟩ := root_adjoins_finite_extension_root_adjoining_finite_extension K _ hg alg_elem_in_bot_over_alg_closed δ hgr
  rw [natDegree_X_pow_sub_C] at q1_nat_degree
  obtain ⟨L, hL, finite_dim_q, h_discriminant_bound, hroots⟩ := all_roots_adjoin_bounded_extension 3 K₁ f hf total_coeff_degree fun i => hK₁ (hc i)
  refine ⟨L, hK₁.trans hL, finite_dim_q, ?_, hL hδ₁, hroots⟩
  calc finrank ℚ L ≤ Nat.factorial 3 * finrank ℚ K₁ := h_discriminant_bound
    _ ≤ 6 * (12 * finrank ℚ K) := Nat.mul_le_mul (by decide) q1_nat_degree
    _ = 72 * finrank ℚ K := by ring

end valuation_height_bounds_4.main_result_and_hypothesis_chain.torsion_rationality_and_weierstrass_parametrization
