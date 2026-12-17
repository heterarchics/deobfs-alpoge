module

public import Proofs.valuation_sub_level_rate
import Proofs.antitone_integrability
import Proofs.chain_measure_bounds
import Proofs.gaussian_integral_bounds
import Proofs.measure_tendsto_sublevel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f)
variable (hQ : closed_property Q) (hf : entropy_admissibility Q f) (hp : additive_on_segments Q f) {x : path_x N}
include hQ hf hp
theorem integral_bounds_for_witt_vector_function {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ) (hs : s.valid_basis_conditions Q) :
    Integrable (fun b => R.T.rank_in_subset (R.T.saturation_2 (R.step_matrix_sub s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.cross_rel (R.step_matrix_sub s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.cross_rel (R.step_matrix_sub s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.loc_scale ξ) ∧
      f (s.loc_scale ξ) ≤ ξ * ∫ b, (R.T.rank_in_subset (R.T.saturation_2 (R.step_matrix_sub s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrable_minus_indicator hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.integrable_div_phi_minus_indicator hQ hf hp hs hφ, ?_⟩⟩
  have hs' : (s.loc_scale ξ).valid_basis_conditions Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale : ∀ g : R.T.Sub ρ → ℝ,
      ∫ b, (g (R.step_matrix_sub (s.loc_scale ξ) b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
        ξ * ∫ b, (g (R.step_matrix_sub s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.step_matrix_sub s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ξ
    simpa only [R.scaling_identity_tangent_valuation_rate_functionals hQ hf hp hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.cross_rel S φ / φ) ▸ R.integral_lower_bound_for_f hQ hf hp hs' hφ,
    rescale (fun S => R.T.rank_in_subset (R.T.saturation_2 S)) ▸ R.integral_upper_bound_for_f hQ hf hp hs'⟩
end valuation_data_entropy_decomposition_determinant_2

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q J) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : zeta_function_structure N ρ κ} {x : path_x N}
include hQ h

private theorem truncation_is_admissible_sub (hs : s.valid_basis_conditions Q) (b : ℝ) : R.T.is_admissible_sub (R.step_matrix_sub s b) := by
  have ho := R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ h.f_is_additive h.pair hs b
  refine (ring_like_structure_on_relation.linear_iff_weight_is_linear (R.in_range hQ h.f_is_additive h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [ring_like_structure_on_relation.cross_rel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ring_like_structure_on_relation.pow_in_class, R.T.rel_eq_zero_of_le_modular_lattice_metric ho, ENNReal.toReal_zero, zero_mul]
  have e := R.rate_matrix_scaling_homogeneity hQ h.f_is_additive h.pair (fun p : {x // Q x} => p.1) (fun p => p.1.loc_scale c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, path_x.scale_zero_is_zero hc⟩ c hc
    (fun v a ξ β hξ boolean_component_weight => by
      rw [← h.scale ⟨v, fun i => (a i).1.loc_scale (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), boolean_component_weight⟩]
      simp only [zeta_function_structure.loc_scale, path_x.scale_scale_mul, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b - s.β i) zero_le_one
  simp only [R.rate_scaling_invariance hQ h.f_is_additive h.pair (hs.1 _) hc, mul_one] at e
  exact e

private theorem integral_formula_for_J_tangent_valuation_rate_functionals (hs : s.valid_basis_conditions Q) :
    J s = ∫ b, (R.T.rank_in_subset (R.step_matrix_sub s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have lift_growth_bounds_height_bound_implication_chain := fun ξ hξ => ((R.integral_bounds_for_witt_vector_function hQ h.f_is_additive h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [lattice_integral_bounds.idempotent_on_valid (R.truncation_is_admissible_sub hQ h hs _), div_one] at lift_growth_bounds_height_bound_implication_chain
  refine le_antisymm ?_ (symmetric_excess_distance.linear_inequality_implies_coefficient_ordering fun ξ hξ => (lift_growth_bounds_height_bound_implication_chain ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (lift_growth_bounds_height_bound_implication_chain 1 one_pos).2

variable (r : R.T.short_element_data ℚ)

private theorem measurable_function_composition (hx : Q x) : step_function_props (L := r.M.Sub Unit) fun b => r.ρ (R.upper_set x b) := by
  have lp_element_measurable : Measurable fun z : ℝ => x.norm * z := by fun_prop
  refine measurable_filtration_measure.antitone_measure_continuity (fun _ _ le => r.ρ.mono (R.rate_antitone hQ h.f_is_additive h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) lp_element_measurable.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.transform_holds hQ h.f_is_additive h.pair hx b
    rw [finite_strict_complete_distance.val_unfold, r.log_cubed_bound_3 _ pure.1 pure.2.1, rk, map_measureReal_apply lp_element_measurable measurableSet_Ici]
    rfl
  · rw [finite_strict_complete_distance.val_eq_M_val, r.mass, map_measureReal_apply lp_element_measurable .univ, Set.preimage_univ, probReal_univ]

end valuation_data_entropy_decomposition_determinant_2

theorem valuation_data_entropy_decomposition_determinant_2.Lp_has_measurable_rep (R : valuation_data_entropy_decomposition_determinant_2 Q J) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) :
    ∃ (M : finite_strict_complete_distance.{0} ℚ) (F : path_x N → M.F), homogeneous_eval_membership_relation Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.lift_exists_rational (R.general_property_transfer hQ h)
  let F : path_x N → r.M.F := fun x => if hx : Q x then step_function_structure_entropy_decomposition_determinant.of_fintype_sum _ (R.measurable_function_composition hQ h r hx) else 0
  have step : ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.upper_set x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, step_function_structure_entropy_decomposition_determinant.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.rate_of_zero_element hQ h.f_is_additive h.pair, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    split_ifs
    · rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id R.T.o, r.rho_top_is_top]
    · exact valued_complete_lattice.val_nonpos_eq_bot ((r.log_cubed_bound_3 _ ring_like_structure_on_relation.bot_is_linear_with_zero.1.1 bot_le).trans ring_like_structure_on_relation.bot_is_linear_with_zero.2).le
  · have pure := fun i b => (R.transform_holds hQ h.f_is_additive h.pair (hs.1 i) b).1
    rw [integral_equiv_reindex, integrated_counting_function, R.integral_formula_for_J_tangent_valuation_rate_functionals hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [counting_function_with_offset, matrix_sub_unit_commutes, step (hs.1 _)]
    rw [← r.rho_commutes_with_linear_combination_induced_map_on_submodules _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.log_cubed_bound_3 _ (R.in_range hQ h.f_is_additive h.pair hs b) (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ h.f_is_additive h.pair hs b)]
    rfl
theorem entropy_axioms_full.Lp_has_measurable_rep (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) :
    ∃ (M : finite_strict_complete_distance.{0} ℚ) (F : path_x N → M.F), homogeneous_eval_membership_relation Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.approximable_set_matroid_filtration_valuation (step_set_of_sub Q F) ι = Set.univ :=
  let ⟨R⟩ := existence_of_tangent_cover hQ h h.derivative_region
  let ⟨_, _, r⟩ := R.Lp_has_measurable_rep hQ h
  r.gen_from_step_converse hQ h

end entropy_decomposition_determinant
