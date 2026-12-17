module
public import Proofs.cone_ray_limit
import Proofs.counting_function_integrability
import Proofs.lattice_integral_bounds_2
import Proofs.antitone_integral_bounds
import Proofs.measure_continuity_integrability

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
theorem integrability_and_integral_bounds {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ) (hs : s.is_basis_x Q) :
    Integrable (fun b => R.T.rank_in_subset (R.T.theta_image_set (R.scaled_y0_plus_theta s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.scaling ξ) ∧
      f (s.scaling ξ) ≤ ξ * ∫ b, (R.T.rank_in_subset (R.T.theta_image_set (R.scaled_y0_plus_theta s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.upper_bound_integrable hQ hf hp hs, fun φ ξ hφ hξ => ?_⟩
  have h_aeval_ne_zero_7 : (s.scaling ξ).is_basis_x Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have sub : ∀ g : ℝ → ℝ, ∫ b, g (b / ξ) = ξ * ∫ b, g b := fun g => by
    simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ
  have lo := R.lower_integral_bound hQ hf hp h_aeval_ne_zero_7 hφ
  have up := R.upper_integral_bound_tangent_valuation_rate_functionals hQ hf hp h_aeval_ne_zero_7
  simp only [R.counting_function_scaling hQ hf hp hs hξ, ← sub, div_lt_iff₀ hξ, zero_mul] at lo up ⊢
  exact ⟨R.lower_bound_integrable hQ hf hp hs hφ, lo, up⟩
end valuation_data_entropy_decomposition_determinant_2

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q J) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : zeta_measure_structure N ρ κ} {x : path_x N}
include hQ h
variable (r : R.T.reduction_data_field_valuation_galois ℚ)

private theorem measurable_auxiliary (hs : s.is_basis_x Q) (b : ℝ) : R.T.is_admissible_sub (R.scaled_y0_plus_theta s b) := by
  have hf := h.f_prime_additive
  have hp := h.pair
  have hx : ∀ o : Option κ, Q (o.elim path_x.integrable_zero_2 s.x) := fun o => by cases o <;> simp [hQ.zero,
      hs.1]
  have hom : ∀ c, 0 < c → ∀ φ, 0 ≤ φ → R.T.cross_rel (R.scaled_y0_plus_theta s b) (c * φ) = c * R.T.cross_rel (R.scaled_y0_plus_theta s b) φ :=
    fun c hc φ hφ => by
    have e := R.scaling_identity_linear_combination hQ hf hp (fun o => o.elim path_x.integrable_zero_2 s.x)
      (fun o => (o.elim path_x.integrable_zero_2 s.x).scaling c) hx (fun o => hQ.scale (hx o) hc)
      ⟨none, rfl, path_x.scale_zero_fixed hc⟩ c hc (by
        intro ρ' κ' _ _ _ v a ξ β hξ boolean_component_weight
        rw [← h.scale ⟨v, fun i => (a i).elim path_x.integrable_zero_2 s.x |>.scaling (ξ i), β⟩ c hc
          ⟨fun i => hQ.scale (hx _) (hξ i), boolean_component_weight⟩]
        simp only [zeta_measure_structure.scaling, path_x.scale_mul, mul_comm])
      s.v some (fun i => b - s.β i) hφ
    simp only [Option.elim_some, fun i β => R.limit_scale_invariance hQ hf hp (hs.1 i) hc β] at e
    exact e
  refine (ring_like_structure_on_relation.linear_iff_weight_is_linear (R.membership_in_T_C_rho hQ hf hp hs b) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs b)).2 fun φ hφ => ?_
  rcases hφ.lt_or_eq with hφ | rfl
  · rw [← mul_one φ, hom φ hφ 1 zero_le_one, mul_one]; rfl
  · simpa [two_mul] using hom 2 two_pos 0 le_rfl

private theorem integral_representation_of_J (hs : s.is_basis_x Q) :
    J s = ∫ b, (R.T.rank_in_subset (R.scaled_y0_plus_theta s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hb := (R.integrability_and_integral_bounds hQ h.f_prime_additive h.pair s hs).2 1
  refine le_antisymm ?_ (symmetric_excess_distance.linear_inequality_implies_le (C := Fintype.card ρ * 1) fun ξ hξ => ?_)
  · simpa only [h.scale s 1 one_pos hs, one_mul,
    fun b => lattice_integral_bounds.id_on_special (R.measurable_auxiliary hQ h hs b)] using (hb 1 one_pos one_pos).2.2
  · simpa only [h.scale s ξ hξ hs, div_one, ring_like_structure_on_relation.cross_rel, ring_like_structure_on_relation.rank_in_subset] using (hb ξ one_pos hξ).2.1

private theorem measurable_from_Q (hx : Q x) : step_function_props (L := r.M.Sub Unit) fun b => r.ρ (R.zero_t x b) := by
  have hm : Measurable fun z : ℝ => x.norm * z := measurable_id.const_mul _
  refine measurable_filtration_measure.antitone_val_converges (fun a b hab => r.ρ.monotone (R.limit_antitone_in_beta hQ h.f_prime_additive h.pair hx hab))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun a => ?_) ?_
  · show MemLp id 2 _
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact (by exact_mod_cast ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2 :
      MemLp id 2 _).const_mul x.norm
  · have hr := R.limit_norm_characterization hQ h.f_prime_additive h.pair hx a
    rw [map_measureReal_apply hm measurableSet_Ici]
    exact (r.log_cubed_bound_4 _ hr.1.1 hr.1.2.1).trans hr.2
  · exact r.mass.trans probReal_univ.symm

end valuation_data_entropy_decomposition_determinant_2

theorem valuation_data_entropy_decomposition_determinant_2.tov_nonempty (R : valuation_data_entropy_decomposition_determinant_2 Q J) (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) :
    ∃ (M : finite_strict_complete_distance.{0} ℚ) (F : path_x N → M.F), structure_lt_m Q J M F := by
  classical
  have hf := h.f_prime_additive
  have hp := h.pair
  obtain ⟨r⟩ := ring_like_structure_on_relation.lift_exists_rational R.T (R.zero_map_to_module hQ h)
  let F : path_x N → r.M.F := fun x => if hx : Q x then step_function_structure_entropy_decomposition_determinant.of_exists_and_bound _ (R.measurable_from_Q hQ h r hx) else 0
  refine ⟨r.M, F, r.mass, step_function_structure_entropy_decomposition_determinant.ext (funext fun b => ?_), ?_⟩
  · simp only [F, hQ.zero, dite_true, R.shift_zero_or_bottom hQ hf hp]
    show r.ρ (if b ≤ 0 then R.T.o else ⊥) = if b ≤ 0 then ⊤ else ⊥
    split_ifs
    · exact top_unique (r.rho_of_top_is_top.ge.trans (r.ρ.monotone fun y hy => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 hy ()))
    · exact valued_complete_lattice.nonpositive_implies_bot ((r.log_cubed_bound_4 _ ring_like_structure_on_relation.bottom_is_valid.1.1 ring_like_structure_on_relation.bottom_is_valid.1.2.1).trans ring_like_structure_on_relation.bottom_is_valid.2).le
  · intro ρ κ _ _ _ s hs
    rw [R.integral_representation_of_J hQ h hs]
    simp only [integrated_step_function, Finite.of_fintype ρ, ↓reduceDIte]
    congr! 3 with b
    rw [← r.log_cubed_bound_4 _ (R.membership_in_T_C_rho hQ hf hp hs b) (R.counting_function_upper_bound_tangent_valuation_rate_functionals hQ hf hp hs b), valuation_data_entropy_decomposition_determinant_2.scaled_y0_plus_theta,
      r.rho_commutes_with_matrix_combination s.v fun i => (R.limit_norm_characterization hQ hf hp (hs.1 i) _).1.imp_right And.left]
    simp only [F, hs.1, dite_true, weighted_sup_of_submodules, matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image, Finset.sup_univ_eq_iSup]
    all_goals congr!
theorem entropy_axioms_full.tov_nonempty (hQ : closed_property Q) (h : entropy_axioms_full Q J Δ) :
    ∃ (M : finite_strict_complete_distance.{0} ℚ) (F : path_x N → M.F), structure_lt_m Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.compatible_subring_structure (z_is_positive Q F) ι = Set.univ := by
  obtain ⟨R⟩ := nonempty_entropy_decomposition_determinant_6 hQ h h.derivative_region
  obtain ⟨M, F, hR⟩ := R.tov_nonempty hQ h
  exact structure_lt_m.bounded_factorization hR hQ h

end entropy_decomposition_determinant
