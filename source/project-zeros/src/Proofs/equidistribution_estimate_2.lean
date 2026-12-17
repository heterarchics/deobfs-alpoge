module

public import Proofs.sieve_transcendence_existence
public import Proofs.uniform_random_extension

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.index_cast_equidistribution
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_pair_reorder {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] {X : product_finite_type → A}
    {Y : product_finite_type → B} {T : product_finite_type → C} {H : product_finite_type → D} (h : uniform_random_variable fun ω => ((X ω, Y ω, T ω), H ω)) :
    uniform_random_variable fun ω => (X ω, Y ω, H ω, T ω) :=
  independent_family_measure.indep_equiv_map h
    { toFun := fun p => (p.1.1, p.1.2.1, p.2, p.1.2.2)
      invFun := fun p => ((p.1, p.2.1, p.2.2.2), p.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem metric_lipschitz_bound {V : Type*} [MetricSpace V] [normed_smul_metric_space V] [katet_metric_space V] (A B F : V) (M δ N : ℝ)
    (hd : dist A B ≤ δ) (hm : |inner_product_form F B - M| ≤ δ) (hN : norm_from_origin F ≤ N) : inner_product_form A F ≤ M + δ + N * δ := by
  have h1 := abs_le.1 (normed_smul_metric_space.cross_inner_product_approx F A B)
  have h2 := abs_le.1 hm
  have h3 : norm_from_origin F * dist A B ≤ N * δ := mul_le_mul hN hd dist_nonneg ((normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 F).trans hN)
  rw [normed_smul_metric_space.inner_symm_normed_cone_structure A F]
  linarith [h1.2, h2.2]

theorem main_equidistribution_estimate_index_cast_equidistribution : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ν → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (T : ν → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => (X ω, Y ω, fun z => T z ω)) → norm_from_origin (E.S.field_access X) ^ 2 ≤ E.Z ^ (2 * κ + 8) →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) (E.S.field_access X) ≤
        automorphism_family_weight m s₀ + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := star (L := L) κ (k + κ + 5)
  refine ⟨k₁, c₁, ?_⟩
  intro E hE ν _ _ m r e s₀ s₁ b X Y T hν hr hasFDeriv_re_of_hasDerivAt hs f₁ f₂ f₃ f₄ fb r₀ r₁ bool_flag_fin4 h_main_hyp_2 h_aux_hypothesis hU hF
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  obtain ⟨H, hH⟩ := approximation_distance_bounds_2.extension_of_property (Θ := vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  obtain ⟨hd, hm⟩ := h₁ E hE m r e s₀ s₁ b X Y H T hν hr hasFDeriv_re_of_hasDerivAt hs f₁ f₂ f₃ f₄ fb r₀ r₁ bool_flag_fin4 h_main_hyp_2 h_aux_hypothesis
    (independent_pair_reorder hH)
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hW : (1 : ℝ) ≤ E.Z ^ (κ + 4) := one_le_pow₀ (by linarith)
  have hN : norm_from_origin (E.S.field_access X) ≤ E.Z ^ (κ + 4) := by
    have h2 : E.Z ^ (2 * κ + 8) = (E.Z ^ (κ + 4)) ^ 2 := by ring
    rw [h2] at hF
    nlinarith [normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (E.S.field_access X)]
  have key := metric_lipschitz_bound _ _ _ _ _ _ hd hm hN
  have hz : 0 < E.Z ^ k := by positivity
  have h_z_nonneg : 0 < E.Z := by linarith
  have hk₁ : E.Z ^ (k + κ + 5) = E.Z ^ k * (E.Z ^ (κ + 4) * E.Z) := by ring
  have sep_implies_finite : 1 + E.Z ^ (κ + 4) ≤ E.Z ^ (κ + 4) * E.Z := by nlinarith
  have h_j_bound_2 : (1 + E.Z ^ (κ + 4)) * (E.Z ^ (k + κ + 5))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [hk₁]
    calc (1 + E.Z ^ (κ + 4)) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹
        ≤ (E.Z ^ (κ + 4) * E.Z) * (E.Z ^ k * (E.Z ^ (κ + 4) * E.Z))⁻¹ :=
          mul_le_mul_of_nonneg_right sep_implies_finite (by positivity)
      _ = (E.Z ^ k)⁻¹ := by
          have h0 : E.Z ^ (κ + 4) * E.Z ≠ 0 := by positivity
          field_simp
  linarith [key, h_j_bound_2]

end spectral_character_approximation.main_structure_spectral_character_approximation.index_cast_equidistribution

end
