module

public import Proofs.zmod_tuple_bijections
public import Proofs.shear_matrix_equidistribution
public import Proofs.admissible_density_projection
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.vanishing_independence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_vanishing_and_independence (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → (is_norm_on_R2 κ m → ZMod N₁)) (B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q),
      uniform_random_variable (fun o => (X₀ o, D o, B' o)) →
      ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_modular (X₀ o) (D o)).step_mean = 0 ∧ is_nonpositive_on_special_set ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_modular (X₀ o) (D o)) ∧ stabilizer_of_coloring (shifted_pair X₀ D) ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y fun o => shift_modular (X₀ o) (D o)) ∧
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o))).step_mean = 0 ∧
      stabilizer_of_coloring (shifted_pair (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)) D) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o))) := by
  refine ⟨0, 0, ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound _ 𝓔 _ pairwise_ord_bounded _ _ Q _ _ _ J N₁ _ _ _ X₀ D B' hU
  have hU' : uniform_random_variable (shifted_pair B' (shifted_pair X₀ D)) := by
    let e : lifted_state 𝓔 N × ((is_norm_on_R2 κ m → ZMod N₁) × ultrametric_germ_davenport (κ := κ) Q) ≃ ultrametric_germ_davenport (κ := κ) Q × (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype e.bijective) _ hU
  obtain ⟨-, hXD, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 hU'
  have hf : Function.Bijective (fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) => (shift_modular p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 : x.2 = x'.2 := by
        funext α
        have h3 := congrFun (congrArg Prod.snd h1) α
        simp only [shift_modular, zmod_shift_add] at h3
        exact add_right_cancel h3
      have k_nonneg : (shift_modular x d).1 = (shift_modular x' d).1 := congrArg Prod.fst h1
      have h0 : x.1 = x'.1 := k_nonneg
      exact Prod.ext (Prod.ext h0 h2) rfl
    · rintro ⟨z, d⟩
      refine ⟨((z.1, fun α => z.2 α - (((d α).val : ℕ) : ZMod N)), d), ?_⟩
      refine Prod.ext (Prod.ext rfl (funext fun α => ?_)) rfl
      simp only [shift_modular, zmod_shift_add]
      exact sub_add_cancel _ _
  have h_det_unit : uniform_random_variable (fun o => shift_modular (X₀ o) (D o)) :=
    independent_family_measure.indep_fst (E := (fun o => shift_modular (X₀ o) (D o))) (E' := D)
      (uniform_random_variable.comp hXD (bijective_implies_surjective_on_fintype hf))
  let B'' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)
  have hV : uniform_random_variable (shifted_pair B'' (shifted_pair X₀ D)) := by
    have h := uniform_random_variable.add_shift hU' (fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * lifted_eval 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : ultrametric_germ_davenport (κ := κ) Q))
    exact h
  obtain ⟨h_indep_pair_14, h_prob_indep_bounds_2, h_indep_result⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 hV
  obtain ⟨-, h_dual_deriv_2, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 h_prob_indep_bounds_2
  have h_indep_mono_2 : Indep B'' D := h_indep_result.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h; exact h.2)
  have shifted_proper_action : uniform_random_variable (shifted_pair B'' D) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨h_indep_pair_14, h_dual_deriv_2, h_indep_mono_2⟩
  let F : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (Q α.2)) := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction
  let canonical_truncated_mf : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have canonical_lift_data : uniform_random_variable canonical_truncated_mf := by
    have h := uniform_random_variable.add_shift shifted_proper_action (fun d : is_norm_on_R2 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : ultrametric_germ_davenport (κ := κ) Q))
    exact ((indep_pair_iff_probabilistic_independence_bounds_3).1 h).1
  refine ⟨(project_shifted_filter (N := N) 𝓔 F).mean _ h_det_unit, zero_norm_implies_special_property ((project_shifted_filter (N := N) 𝓔 F).mean _ h_det_unit),
    stabilizer_of_coloring.mono ((project_shifted_filter (N := N) 𝓔 F).fix _ h_det_unit) ?_, (approximation_data_field_sieve_construction.iInf_mem_x F).mean canonical_truncated_mf canonical_lift_data, stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.iInf_mem_x F).fix canonical_truncated_mf canonical_lift_data) ?_⟩
  · intro ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    show shift_modular (X₀ ω) (D ω) = shift_modular (X₀ ω') (D ω')
    rw [h.1, h.2]
  · intro ω ω' h
    have h_coeff_eq_5 : (shifted_pair B'' D ω).1 = (shifted_pair B'' D ω').1 := congrArg Prod.fst h
    have h2' : (shifted_pair B'' D ω).2 = (shifted_pair B'' D ω').2 := congrArg Prod.snd h
    have h1 : B'' ω = B'' ω' := h_coeff_eq_5
    have h2 : D ω = D ω' := h2'
    show zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (B'' ω) (D ω) =
      zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (B'' ω') (D ω')
    rw [h1, h2]

end spectral_character_approximation.Filter.vanishing_independence
