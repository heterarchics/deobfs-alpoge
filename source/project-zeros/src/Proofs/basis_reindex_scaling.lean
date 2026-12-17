module

public import Proofs.shifted_pairwise_equivalence
public import Proofs.extremal_on_restriction
public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction

open normed_smul_metric_space full_equivalence_data

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {L : Type}

theorem flat_rep_sum_commutes {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (h)
    (s : Finset L) (u : L → M.F) :
    finite_strict_complete_distance.lift_filter_from_submodule φ h (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun l => finite_strict_complete_distance.lift_filter_from_submodule φ h (u l) := by
  unfold span_of_finset_pairwise; induction s.toList <;> simp_all [finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation]

theorem basis_F_decomposition (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (d : finsupp_zmod_p p) :
    B.F γ d = finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) ((B.B.weighted_step_function ⟨γ, hγ⟩).F d) := by
  simp [admissible_data_probabilistic_independence_bounds.F, hγ]

theorem basis_H_decomposition (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (φ : witt_vector_height_bounds p) :
    B.H γ φ = finite_strict_complete_distance.lift_filter_from_submodule B.φ (B.is_pow_of_succ Unit) ((B.B.weighted_step_function ⟨γ, hγ⟩).H φ) := by
  simp [admissible_data_probabilistic_independence_bounds.H, hγ]

theorem basis_reindex_existence (B : admissible_data_probabilistic_independence_bounds p M) (ι : ℕ ↪ ℕ) : ∃ B' : admissible_data_probabilistic_independence_bounds p M, ∀ γ, measurable_bdd_above_on_Ico p γ →
    (∀ d, B'.F γ d = B.F γ (lmap_domain_finsupp ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (comap_domain_linear ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.lift_to_power ι, B.B.lift_to_power B.mass ι, B.φ, B.is_pow_of_succ⟩,
    fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩ <;>
  simp only [basis_F_decomposition _ hγ, basis_H_decomposition _ hγ, hilbert_space_like_structure.commutes_with_basis_map_pairwise_distance_and_global_maps_3 B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

def box_encoding_g {c : ℝ≥0} (hc : 0 < c) (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ compose_power_map p c), (composition_preserves_admissibility (p := p) γ.2 hc).smul _⟩

theorem gamma_indicator_power_form {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : bounded_measurable_function (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (box_encoding_g hc γ).1 μ = 0 ∨ ∃ n : ℤ, (box_encoding_g hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [box_encoding_g, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : compose_power_map p c μ ∈ I
  · refine Or.inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have h_rotation_invariant : 0 ≤ compose_power_map p c μ := by unfold compose_power_map; have := hμ.1; positivity
    simp only [Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ h_rotation_invariant]
    unfold compose_power_map; rw [zpow_neg]; field_simp
  · simp [Set.indicator_of_notMem hI]

theorem integral_scaled_pairing_identity {c : ℝ≥0} (hc : 0 < c) (γ γ' : bounded_measurable_function (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (compose_power_map p c) =
      n * ∫ μ, ((box_encoding_g hc γ).1 μ * (box_encoding_g hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ => ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (power_map_measurable (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [box_encoding_g, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

theorem measure_preserving_embedding_exists (B : admissible_data_probabilistic_independence_bounds p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : approximable_by_cones t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : admissible_data_probabilistic_independence_bounds p M, ∀ γ, measurable_bdd_above_on_Ico p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • span_of_finset_pairwise Finset.univ fun l => B.F (γ ∘ compose_power_map p c) (lmap_domain_finsupp (t l) d)) ∧
      ∀ φ, is_nonzero_vanishing_eventually p φ →
        B'.H γ φ = c⁻¹ • span_of_finset_pairwise Finset.univ fun l => B.H (γ ∘ compose_power_map p c) (comap_domain_linear (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := decomposition_below_low (p := p) ht Finset.univ
  have := B.B.fin
  let Y : bounded_measurable_function (p := p) → L → full_equivalence_data (B.a.comp δ) := fun γ l =>
    sigma_reindexed_sum ht hδ (B.B.weighted_step_function (box_encoding_g hc γ)) l
  have h_continuous_ext : ∀ γ γ' l l', (Y γ l).all_four_evals_vanish (Y γ' l') := fun γ γ' l l' =>
    pairwise_of_shifted ht hδ (B.B.sub_right_in _ _) l l'
  choose Z h_witness_36 h_restricted_prod h_proper_analytic_11 hZU using fun γ => exists_unit_matching_right_action B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j => h_continuous_ext γ γ i j)
  have map_eq_target : ∀ γ γ' l, (Y γ l).all_four_evals_vanish (Z γ') := fun γ γ' l =>
    ((h_proper_analytic_11 γ' (Y γ l) fun j => h_continuous_ext γ' γ j l).1).symm
  have hZc : ∀ γ γ', (Z γ).all_four_evals_vanish (Z γ') := fun γ γ' => (h_proper_analytic_11 γ (Z γ') (map_eq_target γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (compose_power_map p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', pushforward_complement_zero B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).f_zero_distance (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).f_zero_distance (Z γ') = (B.B.weighted_step_function (box_encoding_g hc γ)).f_zero_distance (B.B.weighted_step_function (box_encoding_g hc γ')) :=
      fun l => by
      rw [full_equivalence_data.f_zero_distance, normed_smul_metric_space.inner_symm_normed_cone_structure, ← full_equivalence_data.f_zero_distance, (h_proper_analytic_11 γ' (Y γ l) fun j => h_continuous_ext γ' γ j l).2]
      simp [Y, pairwise_shift_inner_product ht hδ (B.B.sub_right_in _ _), full_equivalence_data.f_zero_distance, normed_smul_metric_space.inner_symm_normed_cone_structure]
    rw [(h_proper_analytic_11 γ (Z γ') (map_eq_target γ γ')).2, integral_scaled_pairing_identity hc γ γ' B.B.m]
    simp [hl, B.B.invariant_x]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (bounded_measurable_function.const 1), build_measure_from_family Z m' hsupp hZc hip
      (fun I γ hγ => hZU γ (fun i j hij => by simp [Y, pairwise_shift_inner_product ht hδ (B.B.sub_right_in _ _), hij])
        fun i => (B.B.dyadic_support_implies_property B.mass _ fun μ hμ => gamma_indicator_power_form hc hγ hμ).lift_to_power B.mass (t i)),
      B.φ, B.is_pow_of_succ⟩,
    fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩ <;>
  have h_rotation_invariant := composition_preserves_admissibility hγ hc' <;>
  have h_int_exists := B.B.smul c⁻¹ ⟨γ ∘ compose_power_map p c, h_rotation_invariant⟩ (box_encoding_g hc ⟨γ, hγ⟩) fun μ => rfl
  · rw [basis_F_decomposition _ hγ]; refine (congrArg _ (h_witness_36 ⟨γ, hγ⟩ d)).trans ?_
    simp only [flat_rep_sum_commutes, scalar_mul_sum_commutes, basis_F_decomposition B h_rotation_invariant]
    exact congrArg _ (funext fun l => (congrArg _ (h_int_exists.F (embedding_nonzero_scaled_gamma_and_measure_construction hd))).trans
      (finite_strict_complete_distance.map_preserves_smul _ _ _ _))
  · rw [basis_H_decomposition _ hγ]; refine (congrArg _ (h_restricted_prod ⟨γ, hγ⟩ φ)).trans ?_
    simp only [flat_rep_sum_commutes, scalar_mul_sum_commutes, basis_H_decomposition B h_rotation_invariant]
    exact congrArg _ (funext fun l => (congrArg _ (h_int_exists.H (hφ.comap_domain_linear _))).trans
      (finite_strict_complete_distance.map_preserves_smul _ _ _ _))

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
