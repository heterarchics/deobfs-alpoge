module

public import Proofs.transport_compatible_pairing
public import Proofs.extremal_measure_convergence
public import Proofs.finsum_cone_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
open normed_smul_metric_space full_equivalence_data
variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {L : Type}

theorem map_preserves_finset_sum {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (h) (s : Finset L) (u : L → M.F) :
    finite_strict_complete_distance.cone_maps_to_cone φ h (box_finset_sum s u) = box_finset_sum s fun l => finite_strict_complete_distance.cone_maps_to_cone φ h (u l) := by
  unfold box_finset_sum
  induction s.toList with
  | nil => exact isometry_maps_zero_to_zero_matroid_filtration_valuation φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, isometry_preserves_addition_matroid_filtration_valuation, ih, List.map_cons, List.foldr_cons]

theorem F_invariant_via_module_hom (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (d : finsupp_zmod_p p) :
    B.F γ d = finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) ((B.B.invariant_extends_to_all_levels ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem H_invariant_via_module_hom (B : admissible_data_probabilistic_independence_bounds p M) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (φ : monic_homogeneous_degree_condition p) :
    B.H γ φ = finite_strict_complete_distance.cone_maps_to_cone B.φ (B.log_cubed_bound Unit) ((B.B.invariant_extends_to_all_levels ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem exists_map_embedding (B : admissible_data_probabilistic_independence_bounds p M) (ι : ℕ ↪ ℕ) : ∃ B' : admissible_data_probabilistic_independence_bounds p M, ∀ γ, measurable_bdd_above_condition p γ →
    (∀ d, B'.F γ d = B.F γ (lmap_domain_finsupp ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (comap_domain_linear ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.project_x B.mass ι, B.φ, B.log_cubed_bound⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [F_invariant_via_module_hom _ hγ, F_invariant_via_module_hom _ hγ]
    exact congrArg (fun X : full_equivalence_data _ => finite_strict_complete_distance.cone_maps_to_cone B.φ _ (X.F d)) (B.B.embedding_map_fiber_eq B.mass ι ⟨γ, hγ⟩)
  · rw [H_invariant_via_module_hom _ hγ, H_invariant_via_module_hom _ hγ]
    exact congrArg (fun X : full_equivalence_data _ => finite_strict_complete_distance.cone_maps_to_cone B.φ _ (X.H φ)) (B.B.embedding_map_fiber_eq B.mass ι ⟨γ, hγ⟩)

def scaled_gamma_def {c : ℝ≥0} (hc : 0 < c) (γ : bounded_measurable_function (p := p)) : bounded_measurable_function (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ scaled_log_quotient p c), (scaled_log_quotient_preserves_property (p := p) γ.2 hc).smul _⟩

theorem scaled_gamma_indicator_structure {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : bounded_measurable_function (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (scaled_gamma_def hc γ).1 μ = 0 ∨ ∃ n : ℤ, (scaled_gamma_def hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (scaled_gamma_def hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (scaled_log_quotient p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : scaled_log_quotient p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (scaled_log_quotient_preserves_Ico (NNReal.coe_pos.2 hc) hμ).1), scaled_log_quotient, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem integral_scaling_identity {c : ℝ≥0} (hc : 0 < c) (γ γ' : bounded_measurable_function (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (scaled_log_quotient p c) =
      n * ∫ μ, ((scaled_gamma_def hc γ).1 μ * (scaled_gamma_def hc γ').1 μ : ℝ) ∂m := by
  have lp_element_measurable : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurable_power_map _).aemeasurable lp_element_measurable.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [scaled_gamma_def, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem exists_scaled_reindexed_B_prime (B : admissible_data_probabilistic_independence_bounds p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : eventually_proj_converges t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : admissible_data_probabilistic_independence_bounds p M, ∀ γ, measurable_bdd_above_condition p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • box_finset_sum Finset.univ fun l => B.F (γ ∘ scaled_log_quotient p c) (lmap_domain_finsupp (t l) d)) ∧
      ∀ φ, is_nonzero_vanishing_eventually p φ → B'.H γ φ = c⁻¹ • box_finset_sum Finset.univ fun l => B.H (γ ∘ scaled_log_quotient p c) (comap_domain_linear (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := height_equality_existence (p := p) ht Finset.univ
  let Y : bounded_measurable_function → L → full_equivalence_data (B.a.comp δ) := fun γ => transport_object ht hδ (B.B.invariant_extends_to_all_levels (scaled_gamma_def hc γ))
  have compat : ∀ γ γ' l l', all_four_evals_vanish (Y γ l) (Y γ' l') := fun γ γ' => transport_preserves_compatibility ht hδ (B.B.Le_implies_mem _ _)
  have prod : ∀ γ γ' l l', f_zero_distance (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((scaled_gamma_def hc γ).1 μ * (scaled_gamma_def hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [transport_pairing_formula ht hδ (B.B.Le_implies_mem _ _), B.B.up_n_eq_low_iff]
  choose Z hF hH hV hU using fun γ => exists_sum_over_fintype B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have sup_icIci_family : ∀ γ γ' l, all_four_evals_vanish (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := build_measure_from_family Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (scaled_log_quotient p c))
    (by rw [Measure.smul_apply, measure_zero_complement_map B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (sup_icIci_family γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.log_cubed_bound⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [F_invariant_via_module_hom _ hγ, finsum_smul_distrib_probabilistic_independence_bounds]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((map_preserves_finset_sum _ _ _ _).trans (finsum_congr_probabilistic_independence_bounds fun l _ => ?_))
      exact (F_invariant_via_module_hom B (scaled_gamma_def hc ⟨γ, hγ⟩).2 _).symm.trans (B.F_nnreal_smul (scaled_log_quotient_preserves_property hγ hc) _ (embedding_preserves_nonzero_shifted_map_pairing_identities_2 hd))
    · rw [H_invariant_via_module_hom _ hγ, finsum_smul_distrib_probabilistic_independence_bounds]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((map_preserves_finset_sum _ _ _ _).trans (finsum_congr_probabilistic_independence_bounds fun l _ => ?_))
      exact (H_invariant_via_module_hom B (scaled_gamma_def hc ⟨γ, hγ⟩).2 _).symm.trans (B.H_nnreal_smul (scaled_log_quotient_preserves_property hγ hc) _ (hφ.comap_domain_linear _))
  · have one : ∀ l, f_zero_distance (Y γ l) (Z γ') = ∫ μ, ((scaled_gamma_def hc γ).1 μ * (scaled_gamma_def hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [f_zero_distance, dist_symm_normed_cone_structure]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (sup_icIci_family γ γ')).2, integral_scaling_identity hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.property_holds_for_power_level_sets B.mass _ fun μ => scaled_gamma_indicator_structure hc hγ).project_x B.mass (t l)

end entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction
