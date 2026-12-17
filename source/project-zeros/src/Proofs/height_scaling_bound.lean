module

public import Proofs.independent_set_progress
public import Proofs.fiber_type_selection
public import Proofs.weighted_triple_approx_bound
public import Proofs.configuration_extension_properties
public import Proofs.diagonal_pair_relation
public import Proofs.convex_finsum_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem height_bound_with_scaling_corrected_maps_and_height_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b F.B (E.S.base_point (corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ F.sigma_weighted_sum)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.base_point (F.sigma_weighted_sum)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := extension_existence_and_fiber_construction.flat hH
  obtain ⟨c₂, h₂⟩ := extension_existence_and_fiber_construction.small hH
  obtain ⟨c₃, h₃⟩ := extension_existence_and_fiber_construction.reduced_matrix_construction hH
  refine ⟨0, max (k + 2) (max c₁ (max c₂ c₃)), ?_⟩
  intro E hE F _
  have hk : E.valid_encoding_structure_conditional_midpoint_protocol (k + 2) := hE.mono (le_max_left _ _)
  have hc₁ : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc₂ : E.valid_encoding_structure_conditional_midpoint_protocol c₂ :=
    hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have hc₃ : E.valid_encoding_structure_conditional_midpoint_protocol c₃ :=
    hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨𝒦, cone_indep_bounds, hR, hτ⟩ := h₁ E hc₁ F
  obtain ⟨hB, hw⟩ := h₂ E hc₂ F
  have hap := h₃ E hc₃ F
  have h_poly_coeff_nonneg : E.A ≠ 0 := by
    have hβ := E.g.beta_pos_x
    have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
    exact (Real.toNNReal_pos.mpr (mul_pos hβ one_point_weighted_sum_probabilistic_independence_bounds)).ne'
  have hR' : ∀ i, extension_existence_and_fiber_construction.conditional_expectation_term F i ∈ 𝒦 := by
    intro i
    by_cases hi : i < F.S.r
    · exact hR i hi
    · rw [extension_existence_and_fiber_construction.conditional_expectation_term, dif_neg hi]
      exact cone_indep_bounds.zero
  have hmem : ∀ u : ℕ → E.w.W.M.F, (∀ i, u i ∈ 𝒦) → ∀ n, span_of_finset_pairwise (Finset.range n) u ∈ 𝒦 := by
    intro u hu n
    induction n with
    | zero => simpa using cone_indep_bounds.zero
    | succ n ih =>
      rw [convex_finset_sum_and_digit_independence.finsum_range_succ cone_indep_bounds (fun i _ => hu i)]
      exact cone_indep_bounds.box _ ih _ (hu n)
  have main_result_with_hypotheses_padic_matrix_lie_algebra : ∀ j, extension_existence_and_fiber_construction.tail_sum_term F j ∈ 𝒦 := fun j => hmem _ (fun i => hR' _) _
  have ht : (E.A)⁻¹ • F.sigma_weighted_sum ∈ 𝒦 := cone_indep_bounds.smul _ _ hτ
  have h_final_property_2 : ∀ x y z : E.w.W.M.F, x ∈ 𝒦 → y ∈ 𝒦 → z ∈ 𝒦 → (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
    intro x y z hx hy hz
    have e := convex_finset_sum_and_digit_independence.shift_rearrangement cone_indep_bounds hx hy cone_indep_bounds.zero hz
    simpa using e
  have hsplit : ∀ j < F.S.r, extension_existence_and_fiber_construction.tail_sum_term F j = extension_existence_and_fiber_construction.conditional_expectation_term F j ⊞₂ extension_existence_and_fiber_construction.tail_sum_term F (j + 1) := by
    intro j hj
    obtain ⟨n, hn⟩ : ∃ n, F.S.r - j = n + 1 := ⟨F.S.r - j - 1, by omega⟩
    have hn' : F.S.r - (j + 1) = n := by omega
    unfold extension_existence_and_fiber_construction.tail_sum_term
    rw [hn, hn', convex_finset_sum_and_digit_independence.finsum_range_succ_zero cone_indep_bounds (fun i _ => hR' _), zero_add]
    congr 1
    apply convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions
    intro i _
    congr 1
    omega
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.m_le_z_2
  have key : E.S.b F.B (E.S.base_point (E.A • (extension_existence_and_fiber_construction.tail_sum_term F 0 ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum))) -
      (F.S.r : ℝ) * ((E.A : ℝ) * E.γ) ≤
      E.S.b F.B (E.S.base_point (E.A • (extension_existence_and_fiber_construction.tail_sum_term F F.S.r ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum))) :=
    extension_existence_and_fiber_construction.independent_set_progress_bound E.indep F.B hB F.S.r (extension_existence_and_fiber_construction.conditional_expectation_term F) (extension_existence_and_fiber_construction.conditional_expectation_term F) (extension_existence_and_fiber_construction.wt F)
      (fun j => E.S.base_point (E.A • (extension_existence_and_fiber_construction.tail_sum_term F j ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum)))
      (fun j hj => extension_existence_and_fiber_construction.tree_weight_function E F j hj) hw hap
      (fun j hj => by
        show E.S.base_point (E.A • (extension_existence_and_fiber_construction.tail_sum_term F j ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum)) =
          E.S.base_point (E.A • (extension_existence_and_fiber_construction.conditional_expectation_term F j ⊞₂ (extension_existence_and_fiber_construction.tail_sum_term F (j + 1) ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum)))
        rw [hsplit j hj, h_final_property_2 _ _ _ (hR' j) (main_result_with_hypotheses_padic_matrix_lie_algebra _) ht])
      (fun j _ => rfl)
  have err := extension_existence_and_fiber_construction.energy_decay_bound_extension_existence_and_fiber_construction k E hk F.S.r h_lin_indep_3
  have hlast : E.A • (extension_existence_and_fiber_construction.tail_sum_term F F.S.r ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum) = F.sigma_weighted_sum := by
    simp [extension_existence_and_fiber_construction.tail_sum_term, smul_smul, mul_inv_cancel₀ h_poly_coeff_nonneg]
  have first_map_eq : E.A • (extension_existence_and_fiber_construction.tail_sum_term F 0 ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum) = corrected_maps_and_height_bounds.scaled_composite_construction F ⊞₂ F.sigma_weighted_sum := by
    rw [smul_dist_add, smul_smul, mul_inv_cancel₀ h_poly_coeff_nonneg, one_smul]
    congr 1
    unfold corrected_maps_and_height_bounds.scaled_composite_construction main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10 extension_existence_and_fiber_construction.tail_sum_term
    congr 1
    simp only [Nat.sub_zero, add_zero]
    rw [convex_finset_sum_and_digit_independence.finsum_range_eq_univ_fin cone_indep_bounds (fun i _ => hR' i)]
    apply convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions
    intro i _
    rw [extension_existence_and_fiber_construction.conditional_expectation_term, dif_pos i.isLt]
  rw [hlast, first_map_eq] at key
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds

end
