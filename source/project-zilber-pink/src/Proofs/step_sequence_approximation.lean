module
public import Proofs.approximation_integrability

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space valued_lattice
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace step_approximation_integrability

omit [Infinite K] in
theorem integrable_step_composition_step_composition_integrability_3 (c : step_function_structure_matrix_step_filtration_foundations M) (χ : integral_element_structure M → ℝ) (h₀ : χ (integral_element_structure.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (integral_element_structure.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_step_minus_boundary_correction c.anti c.fin
    (fun a ha => le_antisymm (const_le_top _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha => le_antisymm ((c.anti ha).trans_eq hhi) (bot_le_const _)) χ h₀

omit [Infinite K] in
theorem integrable_cocycle (c : step_function_structure_matrix_step_filtration_foundations M) : Integrable fun a => (c.step a).digit_weighted_with_piecewise_gamma := by
  simpa [(integral_element_structure.const_satisfies_with_zero_limit ⊤).2] using integrable_step_composition_step_composition_integrability_3 c integral_element_structure.digit_weighted_with_piecewise_gamma (integral_element_structure.const_satisfies_with_zero_limit ⊥).2

def compose_monotone_step_sequence (y : martingale_type_via_monotone_linear_growth Λ M) (fin : (range y.step).Finite) (F : transfer_structure_embedding_tower_proportionality Λ M → integral_element_structure M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).bdd_above_condition) (top : F ⊤ = integral_element_structure.const ⊤)
        (bot : F ⊥ = integral_element_structure.const ⊥) : step_function_structure_matrix_step_filtration_foundations M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := step_function_structure_entropy_decomposition_determinant.step_eventually_periodic fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

theorem gen_eq_of_const {f : ℕ} {𝔟 : integral_element_structure M} {S : M.Sub Unit} (e : 𝔟 = integral_element_structure.const S) (h : 𝔟.bdd_above_condition) :
    transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h = transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ S := by
  subst e
  exact transfer_structure_embedding_tower_proportionality.ext fun s => congrFun (gen_const_sub_evaluates_to_sub f S h) s

theorem approximate_step_sequence_with_degree_bound_step_approximation_integrability_2 {y : martingale_type_via_monotone_linear_growth Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).digit_weighted_with_piecewise_gamma ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist y (c.martingale_from_chain Λ f) ≤ ε ∧ c.digit_weighted_with_piecewise_gamma / Λ.Q f ≤
        y.digit_weighted_with_piecewise_gamma + ε := by
  obtain ⟨R, hR⟩ := step_function_structure_entropy_decomposition_determinant.finite_range_step_has_bounded_variation fin
  have hR₀ : (0 : ℝ) ≤ R := R.2
  obtain ⟨δ, hδ, h_delta_bound_4⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.digit_weighted_with_piecewise_gamma ≠ ∞ := fun x hx => by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (transfer_structure_embedding_tower_proportionality Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [monotone_approximation_on_chain_with_endpoints fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have h_good_bound : ∀ a, good_function_structure_probabilistic_independence_bounds (y.step a) f (F (y.step a)) δ := fun a =>
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := compose_monotone_step_sequence y fin F mono (fun a => (h_good_bound a).fin) top bot
  have step : ∀ a, (c.martingale_from_chain Λ f).step a = transfer_structure_embedding_tower_proportionality.gen Λ f (F (y.step a)) (h_good_bound a).fin := fun a =>
      step_function_props.step_eval_eq _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : step_function_structure_entropy_decomposition_determinant.bounded_support_step (c.martingale_from_chain Λ f) R :=
      ⟨fun a ha => by rw [step, gen_eq_of_const ((congrArg F (hR.low a ha)).trans top), transfer_structure_embedding_tower_proportionality.map_sub_top_eq_top],
        fun a ha => by rw [step, gen_eq_of_const ((congrArg F (hR.high a ha)).trans bot), transfer_structure_embedding_tower_proportionality.map_sub_bot_eq_bot]⟩
    refine (step_function_structure_entropy_decomposition_determinant.dist_bound_by_epsilon (ε := δ) hR₀ hR hW (fun a => ?_) (fun a => ?_)).trans ?_
    · rw [step]
      exact (rel_le_modular_lattice_metric _ _).trans (h_good_bound a).Z_satisfies_relation
    · rw [step]
      exact (rel_le_modular_lattice_metric _ _).trans ((dist_comm_modular_lattice_metric_3 _ _).trans_le (h_good_bound a).Z_satisfies_relation)
    · exact (Real.sqrt_le_sqrt δ₁).trans_eq (Real.sqrt_sq hε.le)
  ·
    have h_directed : y.digit_weighted_with_piecewise_gamma = ∫ a, (y.step a).digit_weighted_with_piecewise_gamma.toReal := by
      rw [martingale_type_via_monotone_linear_growth.digit_weighted_with_piecewise_gamma, step_integral_eq_ofReal_sum fin hy,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have alg_independent_y : Integrable fun a => (y.step a).digit_weighted_with_piecewise_gamma.toReal := by
      simpa [top_generator_is_zero] using integrable_step_minus_boundary_correction y.anti fin (fun a ha => hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) => hR.high a (by linarith)) (fun x : transfer_structure_embedding_tower_proportionality Λ M => x.digit_weighted_with_piecewise_gamma.toReal)
            (by simp [bottom_generator_is_zero])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [step_function_structure_matrix_step_filtration_foundations.digit_weighted_with_piecewise_gamma, ← integral_div]
    refine (integral_mono (g := fun a =>
        (y.step a).digit_weighted_with_piecewise_gamma.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a)
      ((integrable_cocycle c).div_const _) (alg_independent_y.add ii) fun a => ?_).trans ?_
    · change (F (y.step a)).digit_weighted_with_piecewise_gamma / (Λ.Q f : ℝ) ≤
        (y.step a).digit_weighted_with_piecewise_gamma.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (h_good_bound a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = integral_element_structure.const S := (not_and_or.1 ha).elim
          (fun h => ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h => ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (integral_element_structure.const_satisfies_with_zero_limit S).2, zero_div]
        exact ENNReal.toReal_nonneg
    · rw [integral_add alg_independent_y ii, ← h_directed, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

theorem approximate_step_sequence (ξ : martingale_type_via_monotone_linear_growth Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := step_approximation_dense ξ (half_pos hε)
  filter_upwards [approximate_step_sequence_with_degree_bound_step_approximation_integrability_2 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

theorem approximate_step_sequence_with_degree_bound_step_approximation_integrability_3 {ξ : martingale_type_via_monotone_linear_growth Λ M} (h : ξ.martingale_integrable) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : step_function_structure_matrix_step_filtration_foundations M, dist ξ (c.martingale_from_chain Λ f) ≤ ε ∧ c.digit_weighted_with_piecewise_gamma / Λ.Q f ≤ ξ.digit_weighted_with_piecewise_gamma + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := approx_by_finite_steps_with_bound h (half_pos hε)
  filter_upwards [approximate_step_sequence_with_degree_bound_step_approximation_integrability_2 fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end step_approximation_integrability
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
