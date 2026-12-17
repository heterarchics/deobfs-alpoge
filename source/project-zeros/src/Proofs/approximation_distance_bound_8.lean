module
public import Proofs.diophantine_approximation_stability
public import Proofs.pairing_congruence_lemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_distance_bound_approximation_distance_bounds_3_3 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ι → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, h_intro_14⟩ := main_structure_spectral_character_approximation.stability_under_perturbation (L := L) (κ + 1) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ hasFDeriv_re_of_hasDerivAt _ hF0 _ spectrum_map_composition_2 h_main_result_3 h_norm_bound_9 r_nonneg hR1 hRb hS hS'
    hU => ?_⟩
  have h_comp_ne_zero : E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, h_main_result_3.2.2.2.2⟩
  have hS2 : E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) := option_indexed_families.power_intermediate E hS hS'
  have hJ1 := option_indexed_families.pairing_congruence_via_split E hasFDeriv_re_of_hasDerivAt X Y H H' T hU
  have hJ2 := option_indexed_families.pairing_congruence_via_swap E hasFDeriv_re_of_hasDerivAt X Y H H' T hU
  have h_param_bounds : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (option_indexed_families.option_option_indexed_element s₁ s₀ b i)
      (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact spectrum_map_composition_2
    · exact h_comp_ne_zero
    · exact h_norm_bound_9 z
  have h_param_size_bounds_4 : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (option_indexed_families.option_option_indexed_element s₁ s₀ b i)
      (option_indexed_families.option_option_indexed_nat (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact h_main_result_3
    · exact h_comp_ne_zero
    · exact h_norm_bound_9 z
  rw [option_indexed_families.multiset_join_associativity E m s₁ s₀ b _ _ _ _ _ T h_param_bounds hJ1, option_indexed_families.multiset_join_associativity E m s₁ s₀ b _ _ _ _ _ T h_param_size_bounds_4 hJ2]
  refine h_intro_14 E hE m r _ _ _ _ _ (option_indexed_families.card_D_le_S E hcard) h_param_bounds h_param_size_bounds_4 ?_ ?_ ?_ hJ1 hJ2 ?_
  · rintro (_ | _ | z)
    · exact hR1
    · exact r_nonneg
    · exact hRb z
  · rintro (_ | _ | z)
    · exact hS2
    · exact hS'
    · exact hS
  · rintro (_ | _ | z)
    · exact hS'
    · exact hS'
    · exact hS
  · intro i
    have h0 : (fun o => E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q X Y)
        (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
        E.lift_to_power r (option_indexed_families.option_option_family_morphism (q := fun _ => E.P ^ e) (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o) = fun _ => False := by
      funext o
      simp only [option_indexed_families.swap_commutes E hasFDeriv_re_of_hasDerivAt X Y H H' T i o, ne_eq, not_true_eq_false]
    rw [h0]
    have hτ : 0 < E.sc.τ := E.sc.tau_positive_2
    simp only [probability_x, Set.ofPred_false, measureReal_empty]
    linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2

end
