module
public import Proofs.diophantine_approximation_stability
public import Proofs.zmod_gauss_sum
public import Proofs.option_finset_decomposition
public import Proofs.independence_option_split
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_distance_bound_approximation_distance_bounds_3_2 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ι → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H H' : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ (E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_mod_q X Y)) ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hM⟩ := stability_under_perturbation (L := L) (κ + 2) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr hasFDeriv_re_of_hasDerivAt hs rational_in_zmultiples_implies_zero h_equiv_eq hf1 main_hypothesis hfb r_nonneg hR1 hRb hS0 alg_dep_matroid_closure hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hS2 : E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) := option_independence.power_intermediate hS0 alg_dep_matroid_closure
  have h_param_size_2 : E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 4) := option_independence.exponent_swap rational_in_zmultiples_implies_zero main_hypothesis
  have hres : E.lift_to_power r (E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_mod_q X Y)) =
      E.lift_to_power r Y := option_independence.composition_simplification E hasFDeriv_re_of_hasDerivAt (Dvd.intro _ rfl) (Dvd.intro _ rfl) X Y H'
  have hD : E.w.W.IsDense := E.w.tomasking_structure.is_dense_field_ext
  let a : Option (Option ι) → bounded_measurable_function L := fun i => match i with
    | none => s₁ | some none => s₀ | some (some z) => b z
  let q := option_independence.option_triple_case_map (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (E.P ^ e)
  let q' := option_independence.option_triple_case_map (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (E.P ^ e)
  let option_option_family_morphism : ∀ i, product_finite_type → vec_mod_q E.w.D (q i) := option_independence.option_option_case_split (E.add_mod_q X Y) Y T
  let doubly_stochastic_matrix : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i) := option_independence.option_option_case_split (E.add_mod_q X Y)
    (E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_mod_q X Y)) T
  have left_kernel_of_one_minus_eps : E.family_independence option_option_family_morphism :=
    option_independence.indep_preserved_under_option_option_split _ _ _ (option_independence.indep_replace_first_component E X Y H H' T hU)
  have hJ' : E.family_independence doubly_stochastic_matrix :=
    option_independence.indep_preserved_under_option_option_split _ _ _ (option_independence.indep_with_derived_second_component E r e hasFDeriv_re_of_hasDerivAt X Y H H' T hU)
  have h_good_regime : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, rational_in_zmultiples_implies_zero, hfb z]
  have param_size_bound : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, h_param_size_2, hfb z]
  have reg : ∀ {qq : Option (Option ι) → ℕ} [∀ i, NeZero (qq i)] (shifted_basis_vector : ∀ i, product_finite_type → vec_mod_q E.w.D (qq i)),
      E.family_independence shifted_basis_vector → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (qq i)) →
      E.product_construction_diophantine_approximation_main_10 a qq shifted_basis_vector = E.ℛ.sieve_map_definition (a none) (qq none) (shifted_basis_vector none) ⊞₂ E.ℛ.sieve_map_definition (a (some none)) (qq (some none)) (shifted_basis_vector (some none)) ⊞₂
        span_of_finset_pairwise Finset.univ fun z => E.ℛ.sieve_map_definition (a (some (some z))) (qq (some (some z))) (shifted_basis_vector (some (some z))) := by
    intro qq _ shifted_basis_vector hX hF
    have hX' := indep_pi_iff.1 hX
    have hx : ∀ i, is_nonpositive_on_special_set (E.ℛ.sieve_map_definition (a i) (qq i) (shifted_basis_vector i)) ∧ stabilizer_of_coloring (shifted_basis_vector i) (E.ℛ.sieve_map_definition (a i) (qq i) (shifted_basis_vector i)) := by
      intro i
      have hT : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a i) :=
        ⟨(hF i).1, (hF i).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (hF i).2.2.2.1⟩
      exact ⟨E.ℛ.apply_satisfies (shifted_basis_vector i) hT (hF i).2.2.2.2 (hX'.1 i), E.ℛ.fix (shifted_basis_vector i) hT (hF i).2.2.2.2 (hX'.1 i)⟩
    obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family hX'.2 hx
    exact option_independence.double_option_univ_decomposition cone_indep_bounds _ hmem
  have e1 := reg option_option_family_morphism left_kernel_of_one_minus_eps h_good_regime
  have e2 := reg doubly_stochastic_matrix hJ' param_size_bound
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hcard : (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 2) := by
    simp only [Fintype.card_option]
    push_cast
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (10000 : ℝ) * E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hpr : ∀ i, probability_x (fun o => E.lift_to_power r (option_option_family_morphism i) o ≠ E.lift_to_power r (doubly_stochastic_matrix i) o) ≤ E.sc.τ / 8 := by
    intro i
    have h0 : probability_x (fun o => E.lift_to_power r (option_option_family_morphism i) o ≠ E.lift_to_power r (doubly_stochastic_matrix i) o) = 0 := by
      rcases i with _ | _ | z
      · show probability_x (fun o => E.lift_to_power r (E.add_mod_q X Y) o ≠ E.lift_to_power r (E.add_mod_q X Y) o) = 0
        simp [probability_x]
      · show probability_x (fun o => E.lift_to_power r Y o ≠
          E.lift_to_power r (E.add_mod_q (E.lift_mod_n r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.add_mod_q X Y)) o) = 0
        rw [hres]
        simp [probability_x]
      · show probability_x (fun o => E.lift_to_power r (T z) o ≠ E.lift_to_power r (T z) o) = 0
        simp [probability_x]
    rw [h0]
    have := E.sc.tau_positive_2
    linarith
  have depth_bound_hypothesis : ∀ i, E.good_norm_condition m r (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have h_left_kernel_5 : ∀ i, E.good_norm_condition m r (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, alg_dep_matroid_closure, hS0]
  have chi_exists : ∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (a i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, r_nonneg, hRb z]
  have key := hM E hE m r a q q' option_option_family_morphism doubly_stochastic_matrix hcard h_good_regime param_size_bound chi_exists depth_bound_hypothesis h_left_kernel_5 left_kernel_of_one_minus_eps hJ' hpr
  rw [e1, e2] at key
  exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_distance_bounds_2

end
