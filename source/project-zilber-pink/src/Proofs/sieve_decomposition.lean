module
public import Proofs.extended_index_valuation
public import Proofs.truncated_sum_lattice
public import Proofs.foldr_filter_sum_bounds
public import Proofs.bounded_weight_predicate
public import Proofs.secondary_bound_estimates
public import Proofs.asymptotic_error

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def nontrivial_index_condition {κ : Type} {Ps : Finset (transcendental_witness L)} (σ : L ≃ₐ[ℚ] L) (n : ℕ) : extended_index_type_main_existence_theorem κ Ps n → Prop
  | Sum.inl _ => True
  | Sum.inr x => σ ≠ 1 ∧ x.2.2 ≠ Fin.last (2 * n)

open Classical in
theorem existence_of_sieve_decomposition (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ sc₂ : sieve_parameter_context, scaled_schedule_condition w sc sc₂ g c₂ cF → ∀ sc₁ : sieve_parameter_context,
      (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) → sc₁.T = sc₂.T → sc₁.τ = sc₂.τ →
      sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ → sc.e ≤ sc₁.e → sc.G ≤ sc₁.G → sc₂.T ^ 3 * sc₁.G ≤ sc₂.G →
      Real.log (sc₁.G / sc₁.e) ≤ sc₂.T →
      (∀ (scaled_ker_projection : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (N : ℕ) [NeZero N], decreasing_truncated_sequence_prop sc.n a →
        (increase_K_by_log_T g sc.T).consistent_weighting a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N →
        (Fintype.card w.D : ℝ) * Real.log N ≤ sc₂.T →
        ∃ J' : w.field_sieve_data sc₁ scaled_ker_projection N a, ∀ X', proper_analytic_action_data X' → w.approximation_sequence (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) →
      ∀ (_ : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, NeZero (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ)),
      ∃ Λ : w.compatible_family_truncated_gauge_approximation sc₂ (extended_index_type_main_existence_theorem κ Ps sc.n) (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S)
          (sc₂.T ^ 5)⁻¹,
        (∀ α (X' : saturation_set → uniform_ball w.D (q α)), Λ.part (Sum.inl α) X' = w.product_over_galois_family (J α) X') ∧
        (∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0) ∧
        ∀ x (X' : saturation_set → uniform_ball w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr x))), proper_analytic_action_data X' →
          ∃ y : (L ≃ₐ[ℚ] L) → w.W.M.F, Λ.part (Sum.inr x) X' = span_of_finset_pairwise Finset.univ y ∧
            ∀ τ', y τ' = 0 ∨ (is_nonpositive_on_special_set (y τ') ∧ w.approximation_sequence (y τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e) := by
  obtain ⟨c₀, hc₀⟩ := field_secondary_bound_estimates.existence_of_secondary_bounds (L := L) cH c₂ cF
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s h sc₂ hI sc₁ h₁ hT₁ hτ₁ he₁ hee h_iso hG₂
    nonvanishing_log_representation h_sum_eq_4 kernel_nonzero => ?_⟩
  haveI := kernel_nonzero
  have hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (J α 1).log_q_le_t
  obtain ⟨height_product_bound_height_invariance_and_dependence, depth_bound_hypothesis, hcard, h_moller_2⟩ := hc₀ c hc w sc g σ κ iA commuting_subalgebra_def S q Θ X V Ps s h hq sc₂ hI
  clear hc₀
  obtain ⟨⟨hω₂, hn₂, -, h_map_im_eq, hT₂⟩, he₂, ⟨hτ₂, -, -⟩, -, -, h_card_pos_2⟩ := hI
  obtain ⟨hω₁, hn₁, h_inv_n_pos, pos_def_preserved⟩ := h₁
  have hW₂ : w.scaled_approximation_condition_field_sieve_construction c₂ sc₂ (increase_K_by_log_T g sc.T) sc₂.T := h_card_pos_2.2
  have hω : w.monotone_predicate_le sc₂.ω := hW₂.2.1.omega_is_valid
  have hW : w.scaled_approximation_condition_field_sieve_construction c sc g sc.T := h.jacobian_u_bound_exp.2
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := hW.2.2
  let restrict_theta_to_j : Finset (extended_index_type_main_existence_theorem κ Ps sc.n × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun i => nontrivial_index_condition σ sc.n i.1
  have ha0 : ∀ i ∉ restrict_theta_to_j, valuation_weight_function g σ sc.n iA commuting_subalgebra_def S i = 0 := by
    rintro ⟨γ, τ'⟩ hi
    have hi' : ¬ nontrivial_index_condition σ sc.n γ := fun hl => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
    rcases γ with α | x
    · exact (hi' trivial).elim
    · by_cases hσ : σ = 1
      · simp [valuation_weight_function, hσ]
      · have hj : x.2.2 = Fin.last (2 * sc.n) := by
          by_contra hj
          exact hi' ⟨hσ, hj⟩
        obtain ⟨p, α, j⟩ := x
        simp only at hj
        subst hj
        exact field_inr_case_bounds.last_index_vanishes σ iA commuting_subalgebra_def S h.depth p α τ'
  have hT : sc.T ≤ sc₁.T := by
    rw [hT₁, hT₂]
    exact le_self_pow₀ (by linarith [sc.sc_T_lower_bound]) (by norm_num)
  have param_ineq_result : ∀ α τ', ∃ J' : w.field_sieve_data sc₁ τ' (q α) ((combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join),
      J'.Y = (J α τ').Y := fun α τ' =>
    main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (J α τ') hω₁ hn₁ h_inv_n_pos pos_def_preserved hT hee h_iso (by rw [hτ₁]; exact hτ₂)
      (by rw [hτ₁, pos_def_preserved, hn₁]; exact height_product_bound_height_invariance_and_dependence α)
  have j_prime_eq_j : ∀ (x : Ps × κ × Fin (2 * sc.n + 1)) (τ' : L ≃ₐ[ℚ] L),
      ∃ J' : w.field_sieve_data sc₁ τ' (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr x)) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S (Sum.inr x, τ')),
        ∀ X', proper_analytic_action_data X' → w.approximation_sequence (J'.Y X') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := fun x τ' =>
    h_sum_eq_4 τ' _ _ (field_inr_case_bounds.predicate_holds_for_inr_case σ iA commuting_subalgebra_def S h.depth sc.n_at_least_one x τ')
      (field_inr_case_bounds.weight_predicate_for_inr_case σ iA commuting_subalgebra_def S sc.T x τ') (field_inr_case_bounds.evaluation_bounded_by_one_inr σ iA commuting_subalgebra_def S x τ')
      (depth_bound_hypothesis x).1 (depth_bound_hypothesis x).2
  let finset_image_x : ∀ (γ : extended_index_type_main_existence_theorem κ Ps sc.n) (τ' : L ≃ₐ[ℚ] L),
      w.field_sieve_data sc₁ τ' (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S (γ, τ')) := fun γ τ' =>
    Sum.rec (motive := fun γ => w.field_sieve_data sc₁ τ' (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S (γ, τ')))
      (fun α => (param_ineq_result α τ').choose) (fun x => (j_prime_eq_j x τ').choose) γ
  let congruence_vanishing_with_moment_data : ∀ i : restrict_theta_to_j, w.field_sieve_data sc₁ i.1.2 (extended_index_modulus (Ps := Ps) g sc.T sc.n q i.1.1) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S i.1) :=
    fun i => finset_image_x i.1.1 i.1.2
  have w_mem : (restrict_theta_to_j.card : ℝ) ≤ sc.T ^ 5 := by
    have h1 : restrict_theta_to_j.card ≤ Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Fintype.card_prod]; exact Finset.card_le_univ _
    calc (restrict_theta_to_j.card : ℝ) ≤ (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) := by exact_mod_cast h1
      _ ≤ sc.T ^ 5 := by push_cast; linarith [hcard]
  obtain ⟨hε, he, hN, hG, h_eq_image, ho, hc⟩ := field_asymptotic_error_estimates.asymptotic_error_bounds_2 sc.sc_T_lower_bound hT₂ he₁ he₂ sc₂.degree_bound_under_map_over_morphism w_mem
    h_moller_2 supported_by_k_3 (by linarith [sc₁.t_upper_bound, sc₁.sc_T_lower_bound]) hG₂
  have hst : ∀ i : extended_index_type_main_existence_theorem κ Ps sc.n × (L ≃ₐ[ℚ] L), decreasing_truncated_sequence_prop sc₂.n (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S i) := by
    rintro ⟨γ | x, τ'⟩
    · rw [hn₂]; exact (J γ τ').iterative_join
    · rw [hn₂]; exact field_inr_case_bounds.predicate_holds_for_inr_case σ iA commuting_subalgebra_def S h.depth sc.n_at_least_one x τ'
  obtain ⟨Λ, valuation_bound_estimate_discriminant_solution_decomposition, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := main_construction_data_additive_combinatorics_sieve.compatible_family_truncated_gauge_approximation.existence_of_lattice_part w (sc := sc₂) (sc' := sc₁) restrict_theta_to_j ha0 congruence_vanishing_with_moment_data hω (hT₁ ▸ hc)
    (hω₁.trans hω₂.symm) (hn₁.trans hn₂.symm) hτ₁ (pos_def_preserved.trans h_map_im_eq.symm) hT₁.ge hst hε he nonvanishing_log_representation hN hG h_eq_image
    (by rw [hT₁]; exact ho)
  refine ⟨Λ, fun α X' => ?_, fun p α => house_zero_eq_zero_house_function_and_theta_polynomials _ fun τ' => ?_, fun x X' hX' => ?_⟩
  · refine (valuation_bound_estimate_discriminant_solution_decomposition (Sum.inl α) X').trans ?_
    unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator main_construction_data_additive_combinatorics_sieve.product_over_galois_family
    refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun τ' => ?_)
    rw [dif_pos (show (Sum.inl α, τ') ∈ restrict_theta_to_j from Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)]
    exact congrFun (param_ineq_result α τ').choose_spec X'
  · exact fun hm => ((Finset.mem_filter.mp hm).2 : σ ≠ 1 ∧ _ ≠ _).2 rfl
  · rw [show Λ.part (Sum.inr x) X' = w.truncated_sum_operator restrict_theta_to_j congruence_vanishing_with_moment_data (Sum.inr x) X' from valuation_bound_estimate_discriminant_solution_decomposition _ X']
    unfold main_construction_data_additive_combinatorics_sieve.truncated_sum_operator
    refine ⟨_, rfl, fun τ' => ?_⟩
    by_cases hm : (Sum.inr x, τ') ∈ restrict_theta_to_j
    · right
      simp only [dif_pos hm]
      exact ⟨(congruence_vanishing_with_moment_data ⟨_, hm⟩).valid_implies_well_formed X' hX', (j_prime_eq_j x τ').choose_spec X' hX'⟩
    · left
      simp only [dif_neg hm]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.iterative_sequence_structure
