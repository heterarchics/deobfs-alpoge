module

public import Proofs.measurable_function_basics
import Proofs.step_function_convolution_2
import Proofs.step_norm_pseudometric
import Proofs.dynkin_simple_class

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace filtration_pair
variable (m : filtration_pair M)
def choose_approximation_element_filtration_pair_tov_chain (k : ℕ) : orthogonal_decomposition_probabilistic_independence_bounds M := (m.existence_of_graded_object two_ne_zero k).choose
def averaging_map (k : ℕ) (φ : weighted_family M) : weighted_family M := ((m.choose_approximation_element_filtration_pair_tov_chain k).exists_unit_matching_right_action fun i => (m.choose_approximation_element_filtration_pair_tov_chain k).π i * φ).choose
def stable_part (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i).sub_map_by_endomorphism ((m.choose_approximation_element_filtration_pair_tov_chain k).π i)
def convergent_stabilization (φ φ₀ : weighted_family M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => finite_strict_complete_distance.rank_in_subset (m.averaging_map k φ - φ₀)) atTop (𝓝 0)
def converges_to_zero_at_step (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => valued_lattice.D1_lt_d (m.stable_part k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ h_iso_2 : weighted_family M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem eq_step_div (m : filtration_pair M) (k : ℕ) (i : ℤ) : (m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i = m.up.step (i / 2 ^ k) := by
  simpa [choose_approximation_element_filtration_pair_tov_chain] using (m.existence_of_graded_object two_ne_zero k).choose_spec.2.2.1 i
private theorem approx_step_bound (m : filtration_pair M) (k : ℕ) (i : ℤ) :
    (m.choose_approximation_element_filtration_pair_tov_chain k).lower_tail_sup i ≤ m.eval_composed_with_w_nonzero.step (-(i / 2 ^ k)) := by
  rw [show (m.choose_approximation_element_filtration_pair_tov_chain k).lower_tail_sup i = _ from (m.existence_of_graded_object two_ne_zero k).choose_spec.2.2.2 i]
  exact iSup₂_le fun b hb => m.eval_composed_with_w_nonzero.anti (by push_cast at hb ⊢; exact hb.le)
private theorem stabilizer_of_shift (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) :
    Stab φ ((m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i) := by
  rw [eq_step_div]; exact h _
private theorem approx_pi_stability (h : m.is_orthogonal_at_level S) (k : ℕ) (i : ℤ) : Stab ((m.choose_approximation_element_filtration_pair_tov_chain k).π i) S := by
  rw [show (m.choose_approximation_element_filtration_pair_tov_chain k).π i = _ from (m.existence_of_graded_object two_ne_zero k).choose_spec.1 i]; exact stab_of_distinguished h _
private theorem approx_phi_commutes (m : filtration_pair M) (k : ℕ) (φ : weighted_family M) :
    m.averaging_map k φ = graded_stable_part.averaging_map (m.choose_approximation_element_filtration_pair_tov_chain k) φ := rfl
private theorem approx_subunit_commutes (m : filtration_pair M) (k : ℕ) (S : M.Sub Unit) :
    m.stable_part k S = graded_stable_part.stable_part (m.choose_approximation_element_filtration_pair_tov_chain k) S := rfl

theorem subunit_monotone (h : S ≤ T) : m.stable_part k S ≤ m.stable_part k T :=
  graded_stable_part.subunit_monotone _ h

theorem convergent_stabilization.stab_one : m.convergent_stabilization 1 1 :=
  ⟨fun _ => Stab.stab_one _, by simp [approx_phi_commutes, graded_stable_part.map_one_eq_one_graded_stable_part, finite_strict_complete_distance.seminorm_faithful]⟩

private theorem convergent_stabilization.zero_2 : m.convergent_stabilization 0 0 :=
  ⟨fun _ => Stab.zero_2 _, by simp [approx_phi_commutes, graded_stable_part.map_zero_eq_zero_graded_stable_part, finite_strict_complete_distance.seminorm_faithful]⟩

theorem convergent_stabilization.mul (h : m.convergent_stabilization φ φ₀) (h' : m.convergent_stabilization ψ h_iso_2) : m.convergent_stabilization (φ * ψ) (φ₀ * h_iso_2) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [approx_phi_commutes, graded_stable_part.filter_map_mul (stabilizer_of_shift h.1 k) (stabilizer_of_shift h'.1 k),
    show ∀ a b c d : weighted_family M, a * b - c * d = (a - c) * b + c * (b - d) from fun a b c d => by
      simp only [sub_mul, mul_sub]; abel]
  exact (finite_strict_complete_distance.measure_subadditivity_drop_distance_truncation _ _).trans (add_le_add (finite_strict_complete_distance.seminorm_submultiplicative _ _).1 (finite_strict_complete_distance.seminorm_submultiplicative _ _).2)

private theorem convergent_stabilization.add (h : m.convergent_stabilization φ φ₀) (h' : m.convergent_stabilization ψ h_iso_2) : m.convergent_stabilization (φ + ψ) (φ₀ + h_iso_2) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [approx_phi_commutes, graded_stable_part.map_additive_graded_stable_part, add_sub_add_comm]
  exact finite_strict_complete_distance.measure_subadditivity_drop_distance_truncation _ _

private theorem convergent_stabilization.smul (c : K) (h : m.convergent_stabilization φ φ₀) : m.convergent_stabilization (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_) h.2⟩
  rw [approx_phi_commutes, graded_stable_part.filter_map_smul_graded_stable_part, ← smul_sub]
  exact graded_stable_part.seminorm_smul_le _ _

private theorem convergent_stabilization.approx_limit_filtration_pair_tov_chain_3 {a a₀ : ℕ → weighted_family M} (h : ∀ n, m.convergent_stabilization (a n) (a₀ n))
    (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (a n - φ)) atTop (𝓝 0))
    (h_tendsto_inv : Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (a₀ n - φ₀)) atTop (𝓝 0)) : m.convergent_stabilization φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun ε hε => .of_forall fun _ => hε.trans_le (finite_strict_complete_distance.step_norm_nonneg _),
    fun ε hε => ?_⟩⟩
  have eval_rename_sum_inr_eq_aeval_map : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, hn₀⟩ :=
    ((lim.eventually (gt_mem_nhds eval_rename_sum_inr_eq_aeval_map)).and (h_tendsto_inv.eventually (gt_mem_nhds eval_rename_sum_inr_eq_aeval_map))).exists
  filter_upwards [(h n).2.eventually (gt_mem_nhds eval_rename_sum_inr_eq_aeval_map)] with k hk
  have e1 := graded_stable_part.hilbert_series_degree_bound (stabilizer_of_shift (fun b => (hφ b).comp_2 ((h n).1 b)) k)
  rw [graded_stable_part.filter_map_add, graded_stable_part.pseudometric_symmetry φ, ← approx_phi_commutes, ← approx_phi_commutes] at e1
  linarith [graded_stable_part.lead_weight_bounded_by_B (m.averaging_map k φ) (m.averaging_map k (a n)) φ₀,
    graded_stable_part.lead_weight_bounded_by_B (m.averaging_map k (a n)) (a₀ n) φ₀]

theorem converges_to_zero_at_step.zero_base_norm_bound_properties (h : m.good_matrix_predicate x) : m.converges_to_zero_at_step x x := fun a =>
  (tendsto_congr fun k => by
    rw [approx_subunit_commutes, graded_stable_part.stab_fixed_point (approx_pi_stability (h a) k), valued_lattice.dist_self_eq_zero_modular_lattice_metric]).2 tendsto_const_nhds

private theorem step_shift_bound_filtration_pair_tov_chain (h : m.good_matrix_predicate x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.stable_part k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  have hz : m.good_matrix_predicate (x₀ ⊞₂ m.up) := m.top_relation.between_add_closed h m.top_relation.mirror_point_n
  refine iSup_le fun i => ?_
  have h₁ : (x.step a ⊓ (m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i).sub_map_by_endomorphism ((m.choose_approximation_element_filtration_pair_tov_chain k).π i) ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) :=
    (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (by rw [eq_step_div, ← e]; exact step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step _ _ _ _)).trans
      (approx_pi_stability (hz _) k i)
  have h₂ : (x.step a ⊓ (m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i).sub_map_by_endomorphism ((m.choose_approximation_element_filtration_pair_tov_chain k).π i) ≤ m.eval_composed_with_w_nonzero.step (-((i + 1 : ℤ) / 2 ^ k)) :=
    (sub_norm_le_global_norm _ _).trans (((m.choose_approximation_element_filtration_pair_tov_chain k).pi_le (lt_add_one i)).trans (approx_step_bound m k (i + 1)))
  have h₃ := (le_inf h₁ h₂).trans (step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step _ _ _ _)
  rwa [m.top_relation.between_add_n_identity h,
    show a + (i : ℝ) / 2 ^ k + -(((i + 1 : ℤ) : ℝ) / 2 ^ k) = a - 1 / 2 ^ k by
    push_cast; ring] at h₃

private theorem step_continuity (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun i j hij =>
    x.anti (by gcongr <;> norm_num)
  have e : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                                                       linarith))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div_pow] at hk
    exact (iInf_le _ k).trans (x.anti (by linarith))
  simpa only [e] using valued_complete_lattice.antitone_val_tendsto_iInf anti

theorem converges_to_zero_at_step.relation_from_equivalence (h : m.good_matrix_predicate x₀) (law : x.pushforward_measure = x₀.pushforward_measure) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) :
    m.converges_to_zero_at_step x x₀ := fun a => by
  have boolean_component_weight : val (x.step a) = val (x₀.step a) := by rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, law]
  refine squeeze_zero (fun _ => valued_lattice.dist_nonneg_modular_lattice_metric _ _) (fun k => ?_)
    (by simpa only [sub_self, mul_zero] using
      ((step_continuity x₀ a).sub_const (val (x₀.step a))).const_mul 2)
  have valuation_extension_property_via_adjoin : val (m.stable_part k (x.step a)) = val (x.step a) := graded_stable_part.hilbert_series_length_preserved _ _
  have le₂ : x₀.step a ≤ x₀.step (a - 1 / 2 ^ k) :=
    x₀.anti (by have : (0 : ℝ) < 1 / 2 ^ k := by positivity
                linarith)
  have t := valued_lattice.edist_triangle_inequality (m.stable_part k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [valued_lattice.dist_of_le (step_shift_bound_filtration_pair_tov_chain h e k a),
    valued_lattice.dist_comm_modular_lattice_metric_3 (x₀.step (a - 1 / 2 ^ k)) (x₀.step a),
    valued_lattice.dist_of_le le₂, valuation_extension_property_via_adjoin, boolean_component_weight] at t
  linarith

section section_name_25
variable (N : filtration_pair M) (a : ℝ)

private theorem indicator_one_sq_eq_self :
    N.of_Over_pair ((Set.Ici a).indicator 1) * N.of_Over_pair ((Set.Ici a).indicator 1) =
      N.of_Over_pair ((Set.Ici a).indicator 1) := by
  rw [filtration_pair.of_Over_pair, ← integral_mul_module_map_teichmuller (.pred_dom_indicator measurableSet_Ici) (.pred_dom_indicator measurableSet_Ici),
    ← Set.inter_indicator_one, Set.inter_self]

private theorem one_minus_measure_le_step :
    sub_of_unit (1 - N.of_Over_pair ((Set.Ici a).indicator 1)) ≤ N.eval_composed_with_w_nonzero.step (-a) := by
  have e : 1 - N.of_Over_pair ((Set.Ici a).indicator 1) =
      N.of_Over_pair ((Set.Iic (- -a)).indicator 1) * N.of_Over_pair ((Set.Iio a).indicator 1) := by
    rw [neg_neg, filtration_pair.of_Over_pair, filtration_pair.of_Over_pair, filtration_pair.of_Over_pair,
      ← integral_mul_module_map_teichmuller (.pred_dom_indicator measurableSet_Iic) (.pred_dom_indicator measurableSet_Iio),
      ← Set.inter_indicator_one, Set.inter_eq_right.2 Set.Iio_subset_Iic_self, sub_eq_iff_eq_add',
      ← integral_add_module_map_teichmuller (.pred_dom_indicator measurableSet_Ici) (.pred_dom_indicator measurableSet_Iio), ← Set.compl_Ici,
      Set.indicator_self_add_compl, integral_one_module_map_teichmuller]
  rw [e, ← N.icci_neg_indicator_eq_step]
  exact support_mul_le_left _ _

private theorem one_minus_measure_eq_step (ha : N.up.pushforward_measure {a} = 0) :
    sub_of_unit (1 - N.of_Over_pair ((Set.Ici a).indicator 1)) = N.eval_composed_with_w_nonzero.step (-a) := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_3 (one_minus_measure_le_step N a) ?_
  have h₁ : finite_strict_complete_distance.is_pow_of_succ (sub_of_unit (N.of_Over_pair ((Set.Ici a).indicator 1))) +
      finite_strict_complete_distance.is_pow_of_succ (sub_of_unit (1 - N.of_Over_pair ((Set.Ici a).indicator 1))) = M.top_val :=
    finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (matroid_structure_entropy_decomposition_determinant_4.Sub.top_seminorm_is_compl (indicator_one_sq_eq_self N a))
  have h₂ := finite_strict_complete_distance.rank_add_rank_eq_total_of_compl (N.top_relation.is_compl ha)
  rw [N.icci_indicator_eq_step] at h₁
  linarith
end section_name_25

private theorem convergent_stabilization.cauchy_indicator_of_ae {N N₀ : filtration_pair M} (h : N.good_matrix_predicate m.up) (up : m.converges_to_zero_at_step N.up N₀.up)
    (eval_composed_with_w_nonzero : m.converges_to_zero_at_step N.eval_composed_with_w_nonzero N₀.eval_composed_with_w_nonzero)
    {a : ℝ} (ha : N₀.up.pushforward_measure {a} = 0) :
    m.convergent_stabilization (N.of_Over_pair ((Set.Ici a).indicator 1)) (N₀.of_Over_pair ((Set.Ici a).indicator 1)) := by
  have st : ∀ b, Stab (N.of_Over_pair ((Set.Ici a).indicator 1)) (m.up.step b) := fun b => stab_of_distinguished (h b) _
  refine ⟨st, squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_)
    (by simpa using (up a).add (eval_composed_with_w_nonzero (-a)))⟩
  refine (graded_stable_part.pseudometric_triangle_idempotent (indicator_one_sq_eq_self N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [N₀.icci_indicator_eq_step]
    refine (valued_lattice.rel_monotone_left ?_ _).trans (graded_stable_part.rel_le_modular_lattice_metric _ _)
    rw [← N.icci_indicator_eq_step a]
    exact graded_stable_part.hilbert_series_support_bound (stabilizer_of_shift st k)
  · rw [one_minus_measure_eq_step N₀ a ha]
    refine (valued_lattice.rel_monotone_left ?_ _).trans (graded_stable_part.rel_le_modular_lattice_metric _ _)
    rw [approx_phi_commutes, ← graded_stable_part.map_one_eq_one_graded_stable_part (m.choose_approximation_element_filtration_pair_tov_chain k), ← graded_stable_part.filter_map_add]
    exact (graded_stable_part.hilbert_series_support_bound (stabilizer_of_shift (fun b => (Stab.stab_one _).comp_2 (st b)) k)).trans
      (graded_stable_part.subunit_monotone _ (one_minus_measure_le_step N a))

theorem convergent_stabilization.of_Over_pair {N N₀ : filtration_pair M} (h : N.good_matrix_predicate m.up) (up : m.converges_to_zero_at_step N.up N₀.up)
    (eval_composed_with_w_nonzero : m.converges_to_zero_at_step N.eval_composed_with_w_nonzero N₀.eval_composed_with_w_nonzero) (f : ℝ → K) :
    m.convergent_stabilization (N.of_Over_pair f) (N₀.of_Over_pair f) := by
  by_cases hf : countably_valued_measurable f
  swap
  · have z : ∀ C : measure_cell_structure ℝ (M.Sub Unit), simple_func_integral C f = 0 := fun C =>
      (integral_exists_multiplicative C).choose_spec.2.2.2.2 f hf
    rw [filtration_pair.of_Over_pair, filtration_pair.of_Over_pair, z, z]
    exact convergent_stabilization.zero_2
  have cl : graded_stable_part.ring_like_structure_on_relation fun f => m.convergent_stabilization (N.of_Over_pair f) (N₀.of_Over_pair f) :=
    { one := by rw [filtration_pair.of_Over_pair, filtration_pair.of_Over_pair, integral_one_module_map_teichmuller, integral_one_module_map_teichmuller]; exact convergent_stabilization.stab_one
      add := fun f g hf hg p q => by simpa only [filtration_pair.of_Over_pair, integral_add_module_map_teichmuller hf hg] using p.add q
      mul := fun f g hf hg p q => by simpa only [filtration_pair.of_Over_pair, integral_mul_module_map_teichmuller hf hg] using p.mul q
      smul := fun c f hf p => by simpa only [filtration_pair.of_Over_pair, simple_func_integral_smul_module_map_teichmuller_3 c hf] using p.smul c
      lim := fun f g hf hg p lim => convergent_stabilization.approx_limit_filtration_pair_tov_chain_3 p (fun b => stab_of_distinguished (h b) f)
        (graded_stable_part.seminorm_limit_convergence _ hf hg lim) (graded_stable_part.seminorm_limit_convergence _ hf hg lim) }
  refine cl.dense_indicator_extension
    ((Measure.countable_meas_level_set_pos (μ := N₀.up.pushforward_measure) measurable_id).dense_compl ℝ)
    (fun a ha => convergent_stabilization.cauchy_indicator_of_ae h up eval_composed_with_w_nonzero ?_) hf
  simpa [Set.setOf_eq_eq_singleton] using ha

private theorem convergent_stabilization.tendsto_comap_submodule (h : m.convergent_stabilization φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => valued_lattice.D1_lt_d (m.stable_part k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => valued_lattice.D1_lt_d (L := M.Sub Unit) ((m.stable_part k S).sub_map_by_endomorphism (m.averaging_map k φ))
      (S₀.sub_map_by_endomorphism φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => valued_lattice.dist_nonneg_modular_lattice_metric _ _) (fun k => (valued_lattice.edist_triangle_inequality _
    ((m.stable_part k S).sub_map_by_endomorphism φ₀) _).trans (add_le_add (finite_strict_complete_distance.fix_monotone_in_distance _ _ _)
    (graded_stable_part.fix_monotone_in_distance _ _ _))) ?_
  simpa using (h.2.const_mul 2).add hS

theorem converges_to_zero_at_step.stdBasis_x {u u₀ : (weighted_family M)ˣ} (h : m.convergent_stabilization u.1 u₀.1) (h' : m.convergent_stabilization u⁻¹.1 u₀⁻¹.1)
    (hx : m.converges_to_zero_at_step x x₀) :
    m.converges_to_zero_at_step (units_to_order_iso_sub u • x) (units_to_order_iso_sub u₀ • x₀) := fun a => by
  simp only [units_action_step_commutes]
  refine (h.tendsto_comap_submodule (hx a)).congr fun k => ?_
  rw [approx_subunit_commutes, approx_phi_commutes, graded_stable_part.hilbert_series_unit_annihilator_eq (stabilizer_of_shift h.1 k) (stabilizer_of_shift h'.1 k)]
  try rfl

theorem cauchy_bilinear_preserved (h : m.convergent_stabilization φ φ₀) (hx : m.converges_to_zero_at_step x x₀) (hy : m.converges_to_zero_at_step y y₀)
    (s : rmk_exp_scaling φ x y c) :
    rmk_exp_scaling φ₀ x₀ y₀ c := fun a =>
  valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_3 (h.tendsto_comap_submodule (hx a)) (hy (a - c)) (.of_forall fun k =>
    (graded_stable_part.hilbert_series_annihilator_bound (stabilizer_of_shift h.1 k) _).trans (subunit_monotone (s a)))

theorem relation_preservation_under_equivalence_2 (hx : m.converges_to_zero_at_step x x₀) (hy : m.converges_to_zero_at_step y y₀) (s : corner_distance_structure x y c) : corner_distance_structure x₀ y₀ c :=
  ⟨fun a => valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_3 (hx a) (hy (a - c)) (.of_forall fun _ => subunit_monotone (s.1 a)),
    fun a => valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_3 (hy a) (hx (a - c)) (.of_forall fun _ => subunit_monotone (s.2 a))⟩
end filtration_pair

end entropy_decomposition_determinant.module_map_teichmuller
