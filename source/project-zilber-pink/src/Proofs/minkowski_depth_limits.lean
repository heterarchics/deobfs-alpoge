module
public import Proofs.valuation_witness_choice
public import Proofs.measure_divergence_invariance

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

theorem transcendental_witness.base_change_data.tendsto_log_u_div_J {R : ultrafilter_growth_data} {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) :=
  (ultrafilter_growth_data.subexponential_growth_ultrafilter_limit_independence.log_limit_convergence h.2.1).1

theorem transcendental_witness.base_change_data.log_u_eventually_positive_measure_minkowski_constructions_3 {R : ultrafilter_growth_data} {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)

namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

theorem lam_tends_to_atTop_witness_weighted_valuation_4 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.lam_tendsto_atTop_asymptotic_bounds_and_scaling.mono_left R.hU)

theorem lam_and_J_eventually_ge_one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.lam_tends_to_atTop_witness_weighted_valuation_4.eventually_ge_atTop 1).and (R.tendsto_R_J_atTop.eventually_ge_atTop 1)

theorem rescale_log_to_J {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine ((transcendental_witness.base_change_data.tendsto_log_u_div_J h).mul hf).congr' ?_
  filter_upwards [transcendental_witness.base_change_data.log_u_eventually_positive_measure_minkowski_constructions_3 h, S.lam_and_J_eventually_ge_one] with i hu ⟨hl, left_kernel_of_one_minus_eps⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp

theorem rescale_J_to_log {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div (transcendental_witness.base_change_data.tendsto_log_u_div_J h) hd.ne').congr' ?_
  filter_upwards [transcendental_witness.base_change_data.log_u_eventually_positive_measure_minkowski_constructions_3 h, S.lam_and_J_eventually_ge_one] with i hu ⟨hl, left_kernel_of_one_minus_eps⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem structure_lt_m.approx_norm_over_lam {x : S.X} {y} (h : S.structure_lt_m y x.1) :
    Tendsto (fun i => normed_smul_metric_space.p_adic_norm_formula (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (p_adic_norm_formula x)) :=
  (mirror_pair_structure.structure_lt_m.tendsto_norm_smul_seq h).1

theorem structure_lt_m.approx_dist_over_lam {x z : S.X} {y y'} (h : S.structure_lt_m y x.1) (h' : S.structure_lt_m y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) :=
  mirror_pair_structure.structure_lt_m.lift_distance_convergence h h'

theorem exists_bounded_approximation_witness_weighted_valuation_3 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bounded_on a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.structure_lt_m y x.1 ∧ S.ht y = S.D x ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (c * S.lam i) := by
  obtain ⟨y, hy, hD, hl⟩ := S.witness_bounded_by_ceiling hx
  refine ⟨y, hy, hD, fun i => ?_⟩
  have hle : ⌈(a : ℝ) * S.lam i⌉₊ ≤ c * S.lam i := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _))
  obtain ⟨h₁, h₂, h₃⟩ := hl i
  refine ⟨h₁, top_le_iff.1 (h₂.ge.trans ((y i).anti ?_)),
    le_bot_iff.1 (((y i).anti ?_).trans h₃.le)⟩
  · exact neg_le_neg (by exact_mod_cast hle)
  · exact_mod_cast Nat.add_le_add_right hle 1

theorem in_double_ball (a : ℝ≥0) (x : S.X) : S.is_rat_trunc a x ∈ S.bounded_on (2 * a) :=
  S.scaled_action_maps_to_scaled_set a x.1 x.2

namespace embedding_data_witness_weighted_valuation_2.entropy_admissibility
variable {v : S.embedding_data_witness_weighted_valuation_2} (h : v.entropy_admissibility)
include h

theorem zero_left_eval_right_branch_continuity (p : v.B) : v.eval_right_branch 0 p = 0 := by
  have h₀ := h.b_scales_linearly 0 0 p
  rwa [normed_lattice_class.zero_smul', NNReal.coe_zero, zero_mul] at h₀

theorem lipschitz_bound_eval_right_branch_continuity_3 (x y : S.X) (p q : v.B) :
    v.eval_right_branch x p - v.eval_right_branch y q ≤ dist x y * dist p (v.ν 0) + p_adic_norm_formula y * dist p q := by
  have h₁ := h.bilinear_lipschitz_bound x y p (v.ν 0)
  have h₂ := h.bilinear_lipschitz_bound y 0 p q
  rw [h.bilinear_form_vanishes_at_origin, h.bilinear_form_vanishes_at_origin] at h₁
  rw [zero_left_eval_right_branch_continuity h, zero_left_eval_right_branch_continuity h] at h₂
  linarith

theorem continuous_eval_right_branch_continuity {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.eval_right_branch (x a) (p a)) l (𝓝 (v.eval_right_branch x₀ p₀)) := by
  have hlo : Tendsto (fun a => v.eval_right_branch x₀ p₀ -
      (dist x₀ (x a) * dist p₀ (v.ν 0) + p_adic_norm_formula (x a) * dist p₀ (p a))) l (𝓝 (v.eval_right_branch x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.eval_right_branch x₀ p₀)).sub
      ((((tendsto_const_nhds (x := x₀)).dist hx).mul tendsto_const_nhds).add
        ((hx.dist (tendsto_const_nhds (x := (0 : S.X)))).mul ((tendsto_const_nhds (x := p₀)).dist hp)))
  have bound_monotone_exponent : Tendsto (fun a => v.eval_right_branch x₀ p₀ +
      (dist (x a) x₀ * dist (p a) (v.ν 0) + p_adic_norm_formula x₀ * dist (p a) p₀)) l (𝓝 (v.eval_right_branch x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.eval_right_branch x₀ p₀)).add
      (((hx.dist (tendsto_const_nhds (x := x₀))).mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add
        (tendsto_const_nhds.mul (hp.dist (tendsto_const_nhds (x := p₀)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo bound_monotone_exponent (fun a => ?_) (fun a => ?_)
  · have := lipschitz_bound_eval_right_branch_continuity_3 h x₀ (x a) p₀ (p a)
    dsimp only
    linarith
  · have := lipschitz_bound_eval_right_branch_continuity_3 h (x a) x₀ (p a) p₀
    dsimp only
    linarith

theorem nu_map_continuity : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact h.lipschitz_2 x y).continuous

theorem tendsto_scaled_pair_eval (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.eval_right_branch (S.is_rat_trunc a y) (v.ν (ξ • S.is_rat_trunc a z))) atTop (𝓝 (v.eval_right_branch y (v.ν (ξ • z)))) := by
  have hs : Continuous fun w : S.X => ξ • w :=
    (LipschitzWith.of_dist_le_mul fun a b => (normed_lattice_class.dist_smul_nnreal ξ a b).le).continuous
  exact continuous_eval_right_branch_continuity h (S.trunc_tendsto y)
    (((nu_map_continuity h).comp hs).tendsto z |>.comp (S.trunc_tendsto z))
end embedding_data_witness_weighted_valuation_2.entropy_admissibility
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
