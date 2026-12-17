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

def neg_step_approximation_integrability (x : type_c Λ M) : EReal := -(x.sup_value : EReal)

theorem top_generator_is_zero : type_c.sup_value (⊤ : type_c Λ M) = 0 := by
  simpa [type_c.map_sub_top_eq_top] using type_c.norm_of_trivial_sub_zero (Λ := Λ) (⊤ : M.Sub Unit)
theorem bottom_generator_is_zero : type_c.sup_value (⊥ : type_c Λ M) = 0 := by
  simpa [type_c.map_sub_bot_eq_bot] using type_c.norm_of_trivial_sub_zero (Λ := Λ) (⊥ : M.Sub Unit)

theorem is_additive_step_approximation_integrability : step_function_structure_entropy_decomposition_determinant.valuation_class_orthogonal_pair_lattice_steps (neg_step_approximation_integrability : type_c Λ M → EReal) := by
  refine ⟨by simp [neg_step_approximation_integrability, bottom_generator_is_zero], by simp [neg_step_approximation_integrability, top_generator_is_zero], fun x => by simp [neg_step_approximation_integrability],
    fun x y => ?_, ?_⟩
  · simp only [neg_step_approximation_integrability]
    rcases eq_or_ne x.sup_value ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.sup_value ∞ with hy | hy
    · simp [hy]
    have char_coeff_map_range := type_c.norm_submodular_inequality_complete_lattice_valuation_rank_3 x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).sup_value ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans char_coeff_map_range)
    have hi : (x ⊓ y).sup_value ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans char_coeff_map_range)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 char_coeff_map_range
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.sup_value.toReal) + -(y.sup_value.toReal) ≤ -((x ⊔ y).sup_value.toReal) + -((x ⊓ y).sup_value.toReal))
  · let _ := valued_lattice.metric_space_instance_modular_lattice_metric_3 (L := type_c Λ M)
    have rank_lower_semi_continuous : LowerSemicontinuous (type_c.sup_value : type_c Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra kernel_nonzero_2
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 kernel_nonzero_2)
      exact (not_le.2 hc)
        (type_c.volume_le_of_limit u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone rank_lower_semi_continuous
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem neg_at_zero : step_function_structure_entropy_decomposition_determinant.quadratic_form_optimality_structure (neg_step_approximation_integrability : type_c Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [neg_step_approximation_integrability, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs <;> simp [neg_step_approximation_integrability, top_generator_is_zero, bottom_generator_is_zero]

theorem zero_scalar_identity (ξ : martingale_type_via_monotone_linear_growth Λ M) : step_function_structure_entropy_decomposition_determinant.negative_inner_sum neg_step_approximation_integrability 0 ξ = ξ.residual_half_max := by
  simp [step_function_structure_entropy_decomposition_determinant.negative_inner_sum, martingale_type_via_monotone_linear_growth.residual_half_max, neg_step_approximation_integrability]

theorem step_function_integral_lower_semicontinuous : LowerSemicontinuous (martingale_type_via_monotone_linear_growth.residual_half_max : martingale_type_via_monotone_linear_growth Λ M → ℝ≥0∞) := by
  have e : step_function_structure_entropy_decomposition_determinant.negative_inner_sum (neg_step_approximation_integrability (Λ := Λ) (M := M)) 0 = martingale_type_via_monotone_linear_growth.residual_half_max := funext zero_scalar_identity
  exact e ▸ neg_at_zero.degree_integral_lower_semicontinuous is_additive_step_approximation_integrability

theorem step_finite_range_implies_finite_measure {ξ : martingale_type_via_monotone_linear_growth Λ M} (fin : (range ξ.step).Finite) (h : ξ.martingale_integrable) (a : ℝ) : (ξ.step a).sup_value ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := step_function_structure_entropy_decomposition_determinant.step_eventually_periodic fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem step_integral_eq_ofReal_sum {ξ : martingale_type_via_monotone_linear_growth Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).sup_value ≠ ∞) :
    ξ.residual_half_max = ENNReal.ofReal (∫ a, (ξ.step a).sup_value.toReal) := by
  have int : Integrable fun a => (ξ.step a).sup_value.toReal :=
    step_function_structure_entropy_decomposition_determinant.step_function_character_composition_integrable fin (fun S => S.sup_value.toReal) (by simp [bottom_generator_is_zero]) (by simp [top_generator_is_zero])
  rw [martingale_type_via_monotone_linear_growth.residual_half_max, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem approx_by_finite_steps_with_bound {ξ : martingale_type_via_monotone_linear_growth Λ M} (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) : ∃ y : martingale_type_via_monotone_linear_growth Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).sup_value ≠ ∞) ∧ dist ξ y < ε ∧ y.sup_value ≤ ξ.sup_value := by
  obtain ⟨y, fin, -, Z_satisfies_relation, le⟩ := neg_at_zero.exists_finite_step_approx_within_eps is_additive_step_approximation_integrability ξ hε
  rw [zero_scalar_identity, zero_scalar_identity] at le
  exact ⟨y, fin, step_finite_range_implies_finite_measure fin (ne_top_of_le_ne_top h le), Z_satisfies_relation, ENNReal.toReal_mono h le⟩

theorem step_approximation_dense (ξ : martingale_type_via_monotone_linear_growth Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : martingale_type_via_monotone_linear_growth Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).sup_value ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : type_c Λ M, a.sup_value ≠ ∞ → b.sup_value ≠ ∞ → (a ⊔ b).sup_value ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (type_c.norm_submodular_inequality_complete_lattice_valuation_rank_3 a b))
  have Z_satisfies_relation : ∀ x : type_c Λ M, ∀ δ > 0, ∃ b : type_c Λ M, b.sup_value ≠ ∞ ∧ valued_lattice.D1_lt_d x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, Z_satisfies_relation⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨type_c.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (type_c.norm_of_generator_bound f 𝔟 hb), ?_⟩
    exact ((type_c.sup_dist_char_pointwise x (type_c.gen Λ f 𝔟 hb) (δ / 2)).2 Z_satisfies_relation).trans_lt (half_lt_self hδ)
  have top : (⊤ : type_c Λ M).sup_value ≠ ∞ := by simp [top_generator_is_zero]
  have bot : (⊥ : type_c Λ M).sup_value ≠ ∞ := by simp [bottom_generator_is_zero]
  have dense := step_function_structure_entropy_decomposition_determinant.finite_step_dense_sublattice_is_dense (𝒟 := {x : type_c Λ M | x.sup_value ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => Z_satisfies_relation x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end step_approximation_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
