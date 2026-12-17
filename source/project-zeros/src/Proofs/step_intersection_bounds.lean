module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.multidim_sieve_data
public import Proofs.shifted_sum_membership
public import Proofs.cone_divergence_independence
public import Proofs.coboundary_entropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem y_component_of_decomposition {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
    {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ)
    (B' : product_finite_type → Box Q) (Z : product_finite_type → Box N) (h : uniform_random_variable (shifted_pair B' Z)) :
    (step_intersection e J u N).Y Z = preserves_truncation Z (span_of_finset_pairwise Finset.univ (fun α => (J α).Y fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) α) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := by
  unfold step_intersection
  rw [approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ B' Z h]
  rfl

theorem y_component_bounded_by_g5 (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : product_finite_type → Box N, uniform_random_variable Z →
        w.approximation_sequence ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹ := by
  refine ⟨3 * c₁ + 30, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u _ Z one_point_weighted_sum_probabilistic_independence_bounds
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hβ
  have h_continuous_3 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans hG
  have hPG : (sc.T ^ c₁) ^ 3 * sc.T ^ 30 ≤ sc.G := by
    refine le_trans (le_of_eq ?_) ((pow_le_pow_right₀ analytic_approx hc).trans h_continuous_3)
    rw [← pow_mul, ← pow_add]
    ring_nf
  have he : sc.e ≤ (sc.T ^ c₁ * sc.T ^ 2)⁻¹ := by
    refine hR.1.1.trans (inv_anti₀ (by positivity) ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ analytic_approx (by omega)
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_set_eq_singleton.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', hi⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (Box Q) one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_omega_bound_2 : uniform_random_variable (shifted_pair B' Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hB', one_point_weighted_sum_probabilistic_independence_bounds, hi⟩
  have hV : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (box_pair_to_product_map (Q := Q) (N := N)) _ h_omega_bound_2
  have hW : uniform_random_variable fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) _ hV
  have hX : ∀ α, uniform_random_variable fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) α := fun α =>
    independent_projection_additive_combinatorics_sieve (X := fun α o => e.rel_update u (zmod_shift_add (B' o) (Z o)) α) hW α
  have hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H B' ≤ sc.T ^ 2 := by
    rw [entropy_eq_log_card_uniform hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_set_eq_singleton.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  rw [y_component_of_decomposition e _ u B' Z h_omega_bound_2]
  exact shifted_sum_membership.shifted_sum_membership_2 w _ B' Z hB'.1 one_point_weighted_sum_probabilistic_independence_bounds.1 hT (one_le_pow₀ analytic_approx) hPG hK hH he
    (fun α => (J α).toapproximation_structure_field_sieve_construction.mean _ (hX α)) (fun α => (J α).toapproximation_structure_field_sieve_construction.approx _ (hX α))

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness
