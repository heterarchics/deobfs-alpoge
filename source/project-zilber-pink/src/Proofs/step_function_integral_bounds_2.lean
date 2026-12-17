module
public import Proofs.martingale_integral_filtration
public import Proofs.path_integral_convergence

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace step_approximation_integrability

def neg_step_approximation_integrability (x : transfer_structure_embedding_tower_proportionality Λ M) : EReal := -(x.digit_weighted_with_piecewise_gamma : EReal)

theorem top_generator_is_zero : transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := by
  simpa [transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top] using transfer_structure_embedding_tower_proportionality.degree_zero_membership (Λ := Λ) (⊤ : M.Sub Unit)
theorem bottom_generator_is_zero : transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = 0 := by
  simpa [transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot] using transfer_structure_embedding_tower_proportionality.degree_zero_membership (Λ := Λ) (⊥ : M.Sub Unit)

theorem is_additive_step_approximation_integrability : step_function_structure_entropy_decomposition_determinant.valuation_class_orthogonal_pair_lattice_steps (neg_step_approximation_integrability : transfer_structure_embedding_tower_proportionality Λ M → EReal) := by
  refine ⟨by simp [neg_step_approximation_integrability, bottom_generator_is_zero], by simp [neg_step_approximation_integrability, top_generator_is_zero], fun x => by simp [neg_step_approximation_integrability],
    fun x y => ?_, ?_⟩
  · simp only [neg_step_approximation_integrability]
    rcases eq_or_ne x.digit_weighted_with_piecewise_gamma ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.digit_weighted_with_piecewise_gamma ∞ with hy | hy
    · simp [hy]
    have submatrix_2 := transfer_structure_embedding_tower_proportionality.norm_submodular_inequality_complete_lattice_valuation_rank_3 x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).digit_weighted_with_piecewise_gamma ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans submatrix_2)
    have hi : (x ⊓ y).digit_weighted_with_piecewise_gamma ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans submatrix_2)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 submatrix_2
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.digit_weighted_with_piecewise_gamma.toReal) + -(y.digit_weighted_with_piecewise_gamma.toReal) ≤ -((x ⊔ y).digit_weighted_with_piecewise_gamma.toReal) + -((x ⊓ y).digit_weighted_with_piecewise_gamma.toReal))
  · let _ := valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := transfer_structure_embedding_tower_proportionality Λ M)
    have rank_lower_semi_continuous : LowerSemicontinuous (transfer_structure_embedding_tower_proportionality.digit_weighted_with_piecewise_gamma : transfer_structure_embedding_tower_proportionality Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra kernel_nonzero
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 kernel_nonzero)
      exact (not_le.2 hc)
        (transfer_structure_embedding_tower_proportionality.volume_le_of_limit u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone rank_lower_semi_continuous
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem neg_at_zero : step_function_structure_entropy_decomposition_determinant.quadratic_form_optimality_structure (neg_step_approximation_integrability : transfer_structure_embedding_tower_proportionality Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [neg_step_approximation_integrability, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs <;> simp [neg_step_approximation_integrability, top_generator_is_zero, bottom_generator_is_zero]

theorem codimension_formula (ξ : martingale_type_via_monotone_linear_growth Λ M) : step_function_structure_entropy_decomposition_determinant.codimension_irreducible_component_dimension_3 neg_step_approximation_integrability 0 ξ = ξ.cyclic_vector_property_cartan_subalgebra_spectral := by
  simp [step_function_structure_entropy_decomposition_determinant.codimension_irreducible_component_dimension_3, martingale_type_via_monotone_linear_growth.cyclic_vector_property_cartan_subalgebra_spectral, neg_step_approximation_integrability]

theorem step_function_integral_lower_semicontinuous : LowerSemicontinuous (martingale_type_via_monotone_linear_growth.cyclic_vector_property_cartan_subalgebra_spectral : martingale_type_via_monotone_linear_growth Λ M → ℝ≥0∞) := by
  have e : step_function_structure_entropy_decomposition_determinant.codimension_irreducible_component_dimension_3 (neg_step_approximation_integrability (Λ := Λ) (M := M)) 0 = martingale_type_via_monotone_linear_growth.cyclic_vector_property_cartan_subalgebra_spectral := funext codimension_formula
  exact e ▸ neg_at_zero.degree_integral_lower_semicontinuous is_additive_step_approximation_integrability

theorem step_finite_range_implies_finite_measure {ξ : martingale_type_via_monotone_linear_growth Λ M} (fin : (range ξ.step).Finite) (h : ξ.martingale_integrable) (a : ℝ) : (ξ.step a).digit_weighted_with_piecewise_gamma ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := step_function_structure_entropy_decomposition_determinant.step_eventually_periodic fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem step_integral_eq_ofReal_sum {ξ : martingale_type_via_monotone_linear_growth Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).digit_weighted_with_piecewise_gamma ≠ ∞) :
    ξ.cyclic_vector_property_cartan_subalgebra_spectral = ENNReal.ofReal (∫ a, (ξ.step a).digit_weighted_with_piecewise_gamma.toReal) := by
  have int : Integrable fun a => (ξ.step a).digit_weighted_with_piecewise_gamma.toReal :=
    step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable fin (fun S => S.digit_weighted_with_piecewise_gamma.toReal) (by simp [bottom_generator_is_zero]) (by simp [top_generator_is_zero])
  rw [martingale_type_via_monotone_linear_growth.cyclic_vector_property_cartan_subalgebra_spectral, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem approx_by_finite_steps_with_bound {ξ : martingale_type_via_monotone_linear_growth Λ M} (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) : ∃ y : martingale_type_via_monotone_linear_growth Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).digit_weighted_with_piecewise_gamma ≠ ∞) ∧ dist ξ y < ε ∧ y.digit_weighted_with_piecewise_gamma ≤ ξ.digit_weighted_with_piecewise_gamma := by
  obtain ⟨y, fin, -, Z_satisfies_relation, le⟩ := neg_at_zero.exists_finite_step_approx_within_eps is_additive_step_approximation_integrability ξ hε
  rw [codimension_formula, codimension_formula] at le
  exact ⟨y, fin, step_finite_range_implies_finite_measure fin (ne_top_of_le_ne_top h le), Z_satisfies_relation, ENNReal.toReal_mono h le⟩

theorem step_approximation_dense (ξ : martingale_type_via_monotone_linear_growth Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : martingale_type_via_monotone_linear_growth Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).digit_weighted_with_piecewise_gamma ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : transfer_structure_embedding_tower_proportionality Λ M, a.digit_weighted_with_piecewise_gamma ≠ ∞ → b.digit_weighted_with_piecewise_gamma ≠ ∞ → (a ⊔ b).digit_weighted_with_piecewise_gamma ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (transfer_structure_embedding_tower_proportionality.norm_submodular_inequality_complete_lattice_valuation_rank_3 a b))
  have Z_satisfies_relation : ∀ x : transfer_structure_embedding_tower_proportionality Λ M, ∀ δ > 0, ∃ b : transfer_structure_embedding_tower_proportionality Λ M, b.digit_weighted_with_piecewise_gamma ≠ ∞ ∧ valued_lattice.D1_lt_d x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, Z_satisfies_relation⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (transfer_structure_embedding_tower_proportionality.norm_of_generator_bound f 𝔟 hb), ?_⟩
    exact ((transfer_structure_embedding_tower_proportionality.sup_dist_char_pointwise x (transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 hb) (δ / 2)).2 Z_satisfies_relation).trans_lt (half_lt_self hδ)
  have top : (⊤ : transfer_structure_embedding_tower_proportionality Λ M).digit_weighted_with_piecewise_gamma ≠ ∞ := by simp [top_generator_is_zero]
  have bot : (⊥ : transfer_structure_embedding_tower_proportionality Λ M).digit_weighted_with_piecewise_gamma ≠ ∞ := by simp [bottom_generator_is_zero]
  have dense := step_function_structure_entropy_decomposition_determinant.finite_step_dense_sublattice_is_dense (𝒟 := {x : transfer_structure_embedding_tower_proportionality Λ M | x.digit_weighted_with_piecewise_gamma ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => Z_satisfies_relation x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end step_approximation_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
