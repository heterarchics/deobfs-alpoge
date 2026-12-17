module

public import Proofs.simple_func_measurable
import Proofs.step_function_infimum
import Proofs.graded_seminorm_triangle_bounds
import Proofs.simple_function_predicate

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

namespace filtration_pair
variable (m : filtration_pair M)
def choose_approximation_element_filtration_pair_tov_chain (k : ℕ) : orthogonal_decomposition_probabilistic_independence_bounds M := (m.filtration_from_filtration_pair two_ne_zero k).choose
def averaging_map (k : ℕ) (φ : weighted_family M) : weighted_family M := ((m.choose_approximation_element_filtration_pair_tov_chain k).exists_sum_over_fintype fun i => (m.choose_approximation_element_filtration_pair_tov_chain k).π i * φ).choose
def stable_part (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i).map_algEndo ((m.choose_approximation_element_filtration_pair_tov_chain k).π i)
def convergent_stabilization (φ φ₀ : weighted_family M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => finite_strict_complete_distance.rank_in_subset (m.averaging_map k φ - φ₀)) atTop (𝓝 0)
def converges_to_zero_at_step (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => valued_lattice.discr_abs_ge_one (m.stable_part k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ h_iso_2 : weighted_family M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem pi_eq_2 (m : filtration_pair M) (k : ℕ) (i : ℤ) : (m.choose_approximation_element_filtration_pair_tov_chain k).π i = m.probability_x 2 k i :=
  (m.filtration_from_filtration_pair two_ne_zero k).choose_spec.1 i
private theorem eq_step_div (m : filtration_pair M) (k : ℕ) (i : ℤ) : (m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i = m.up.step (i / 2 ^ k) := by
  simpa [choose_approximation_element_filtration_pair_tov_chain] using (m.filtration_from_filtration_pair two_ne_zero k).choose_spec.2.2.1 i
private theorem le_neg_step (m : filtration_pair M) (k : ℕ) (i : ℤ) : (m.choose_approximation_element_filtration_pair_tov_chain k).B_lt_C i ≤ m.eval_composed_with_w_nonzero.step (-(i / 2 ^ k)) := by
  have lt : (m.choose_approximation_element_filtration_pair_tov_chain k).B_lt_C i = _ := (m.filtration_from_filtration_pair two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.eval_composed_with_w_nonzero.anti (by simpa using hb.le))
private theorem stab_of_scalar_action (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i) :=
  eq_step_div m k i ▸ h _
private theorem stab_pi_of_stab_S (h : m.is_orthogonal_at_level S) (k : ℕ) (i : ℤ) : Stab ((m.choose_approximation_element_filtration_pair_tov_chain k).π i) S := pi_eq_2 m k i ▸ stab_lift h _
private theorem eq_approx_filtration_pair_tov_chain_2 (m : filtration_pair M) (k : ℕ) (φ : weighted_family M) : m.averaging_map k φ = graded_stable_part.averaging_map (m.choose_approximation_element_filtration_pair_tov_chain k) φ := rfl
private theorem eq_approx_filtration_pair_tov_chain_3 (m : filtration_pair M) (k : ℕ) (S : M.Sub Unit) : m.stable_part k S = graded_stable_part.stable_part (m.choose_approximation_element_filtration_pair_tov_chain k) S := rfl

theorem stable_part_monotone (h : S ≤ T) : m.stable_part k S ≤ m.stable_part k T := graded_stable_part.stable_part_monotone (m.choose_approximation_element_filtration_pair_tov_chain k) h
theorem stable_part_preserves_length (S : M.Sub Unit) : finite_strict_complete_distance.r_log_bound (m.stable_part k S) = finite_strict_complete_distance.r_log_bound S := graded_stable_part.stable_part_preserves_length (m.choose_approximation_element_filtration_pair_tov_chain k) S
theorem fixpoint_x (h : m.is_orthogonal_at_level S) : m.stable_part k S = S := graded_stable_part.fixpoint_x (stab_pi_of_stab_S h k)
theorem induced_map_mul_graded_stable_part (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.averaging_map k (φ * ψ) = m.averaging_map k φ * m.averaging_map k ψ := graded_stable_part.induced_map_mul_graded_stable_part (stab_of_scalar_action h k) (stab_of_scalar_action h' k)
theorem stable_part_map_le (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.stable_part k S).map_algEndo (m.averaging_map k φ) ≤ m.stable_part k (S.map_algEndo φ) := graded_stable_part.stable_part_map_le (stab_of_scalar_action h k) S

theorem convergent_stabilization.one_2 : m.convergent_stabilization 1 1 :=
  ⟨fun _ => Stab.one_2 _, by simp [eq_approx_filtration_pair_tov_chain_2, graded_stable_part.averaging_map_one, finite_strict_complete_distance.step_norm_eq_zero_iff.2 rfl]⟩

private theorem convergent_stabilization.zero_2 : m.convergent_stabilization 0 0 :=
  ⟨fun _ => Stab.zero_2 _, by simp [eq_approx_filtration_pair_tov_chain_2, graded_stable_part.averaging_map_zero, finite_strict_complete_distance.step_norm_eq_zero_iff.2 rfl]⟩

theorem convergent_stabilization.mul (h : m.convergent_stabilization φ φ₀) (h' : m.convergent_stabilization ψ h_iso_2) : m.convergent_stabilization (φ * ψ) (φ₀ * h_iso_2) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.averaging_map k φ * m.averaging_map k ψ - φ₀ * h_iso_2 = (m.averaging_map k φ - φ₀) * m.averaging_map k ψ + φ₀ * (m.averaging_map k ψ - h_iso_2) := by
    noncomm_ring
  rw [induced_map_mul_graded_stable_part h.1 h'.1, split]
  exact (finite_strict_complete_distance.step_norm_triangle_ineq _ _).trans (add_le_add (finite_strict_complete_distance.step_norm_mul_bound _ _).1 (finite_strict_complete_distance.step_norm_mul_bound _ _).2)

private theorem convergent_stabilization.add (h : m.convergent_stabilization φ φ₀) (h' : m.convergent_stabilization ψ h_iso_2) : m.convergent_stabilization (φ + ψ) (φ₀ + h_iso_2) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [eq_approx_filtration_pair_tov_chain_2, graded_stable_part.averaging_map_additive, add_sub_add_comm]
  exact finite_strict_complete_distance.step_norm_triangle_ineq _ _

private theorem convergent_stabilization.smul (c : K) (h : m.convergent_stabilization φ φ₀) : m.convergent_stabilization (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_) h.2⟩
  rw [eq_approx_filtration_pair_tov_chain_2, graded_stable_part.averaging_map_smul, ← smul_sub]
  exact graded_stable_part.seminorm_smul_le _ _

private theorem convergent_stabilization.le_of_seq_limit {a a₀ : ℕ → weighted_family M} (h : ∀ n, m.convergent_stabilization (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (a n - φ)) atTop (𝓝 0))
    (h_tendsto_inv : Tendsto (fun n => finite_strict_complete_distance.rank_in_subset (a₀ n - φ₀)) atTop (𝓝 0)) : m.convergent_stabilization φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (finite_strict_complete_distance.step_norm_nonneg _), fun ε hε => ?_⟩⟩
  have inequality_n_times_h_over_Q : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const inequality_n_times_h_over_Q).and (h_tendsto_inv.eventually_lt_const inequality_n_times_h_over_Q)).exists
  filter_upwards [(h n).2.eventually_lt_const inequality_n_times_h_over_Q] with k hk
  have small : finite_strict_complete_distance.rank_in_subset (m.averaging_map k φ - m.averaging_map k (a n)) ≤ finite_strict_complete_distance.rank_in_subset (a n - φ) := by
    rw [graded_stable_part.seminorm_symmetric_graded_stable_part, eq_approx_filtration_pair_tov_chain_2, eq_approx_filtration_pair_tov_chain_2, ← graded_stable_part.averaging_map_subtractive]
    exact graded_stable_part.induced_map_length_le (stab_of_scalar_action (fun b => ((h n).1 b).sub_2 (hφ b)) k)
  linarith [graded_stable_part.lead_bound_by_B (m.averaging_map k φ) (m.averaging_map k (a n)) φ₀, graded_stable_part.lead_bound_by_B (m.averaging_map k (a n)) (a₀ n) φ₀]

theorem converges_to_zero_at_step.norm_at_zero_bound (h : m.good_matrix_predicate x) : m.converges_to_zero_at_step x x := fun a => by
  simpa only [fixpoint_x (h a), valued_lattice.dist_self_eq_zero_modular_lattice_metric] using tendsto_const_nhds

private theorem step_bound_filtration_pair_tov_chain (h : m.good_matrix_predicate x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.stable_part k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.choose_approximation_element_filtration_pair_tov_chain k).upper_tail_sup i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [eq_step_div, ← e]
    exact step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step _ _ _ _
  have keep := stab_pi_of_stab_S (m.H_dominates_image.mirror_add h m.H_dominates_image.mirror_point_n (a + i / 2 ^ k)) k i
  have eval_composed_with_w_nonzero := ((m.choose_approximation_element_filtration_pair_tov_chain k).pi_le_lower_tail (lt_add_one i)).trans (le_neg_step m k _)
  refine (le_inf ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ up).trans keep) ((support_action_le_support _ _).trans eval_composed_with_w_nonzero)).trans ?_
  refine (step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step _ _ _ _).trans (le_of_eq ?_)
  rw [m.H_dominates_image.add_right_inv h]
  congr 1
  push_cast
  ring

private theorem step_val_tendsto (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have digit_weight : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (digit_weight.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ valued_complete_lattice.val_antitone_tendsto_iInf anti

theorem converges_to_zero_at_step.eqv_of_eq (h : m.good_matrix_predicate x₀) (law : x.ad_equiv_t_scalar_action = x₀.ad_equiv_t_scalar_action) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.converges_to_zero_at_step x x₀ := by
  intro a
  have lim := ((step_val_tendsto x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => valued_lattice.symmetric_rel_nonneg _ _) (fun k => ?_) lim
  have len : val (m.stable_part k (x.step a)) = val (x₀.step a) :=
    (stable_part_preserves_length _).trans (by rw [← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, law, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step])
  have triangular_map := valued_lattice.triangle_inequality_relation (m.stable_part k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [valued_lattice.dist_eq_rank_sub (step_bound_filtration_pair_tov_chain h e k a), valued_lattice.dist_comm_modular_lattice_metric_2 (x₀.step (a - _)),
    valued_lattice.dist_eq_rank_sub (x₀.anti (sub_le_self a (by positivity))), len] at triangular_map
  linarith

section section_name_86
variable (N : filtration_pair M) (a : ℝ)
private theorem ici_indicator_integrable : countably_valued_measurable ((Set.Ici a).indicator (1 : ℝ → K)) := .admissible_indicator measurableSet_Ici
private theorem iio_indicator_integrable : countably_valued_measurable ((Set.Iio a).indicator (1 : ℝ → K)) := .admissible_indicator measurableSet_Iio

private theorem ici_indicator_idempotent :
    N.fin_succ_is_type_fn ((Set.Ici a).indicator 1) * N.fin_succ_is_type_fn ((Set.Ici a).indicator 1) = N.fin_succ_is_type_fn ((Set.Ici a).indicator 1) := by
  rw [fin_succ_is_type_fn, ← simple_func_integral_mul (ici_indicator_integrable a) (ici_indicator_integrable a), ← Set.inter_indicator_one, Set.inter_self]

private theorem complement_integral_bound : implies_of_pred (1 - N.fin_succ_is_type_fn ((Set.Ici a).indicator 1)) ≤ N.eval_composed_with_w_nonzero.step (-a) := by
  have compl : 1 - N.fin_succ_is_type_fn ((Set.Ici a).indicator 1) = N.fin_succ_is_type_fn ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', fin_succ_is_type_fn, fin_succ_is_type_fn, ← simple_func_integral_add (ici_indicator_integrable a) (iio_indicator_integrable a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, simple_func_integral_one]
  rw [compl, ← N.indicator_Iic_eq_step, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, fin_succ_is_type_fn, simple_func_integral_mul (.admissible_indicator measurableSet_Iic) (iio_indicator_integrable a)]
  exact support_mul_le_left _ _

private theorem complement_integral_eq (ha : N.up.ad_equiv_t_scalar_action {a} = 0) :
    implies_of_pred (1 - N.fin_succ_is_type_fn ((Set.Ici a).indicator 1)) = N.eval_composed_with_w_nonzero.step (-a) := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 (complement_integral_bound N a) ?_
  have idem : IsCompl (implies_of_pred _) (implies_of_pred _) := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_idempotent_compl (ici_indicator_idempotent N a)
  have add := finite_strict_complete_distance.compl_measure_additivity idem
  rw [indicator_Ici_gives_up_step] at add
  linarith [finite_strict_complete_distance.compl_measure_additivity (N.H_dominates_image.ker_range_is_compl ha)]
end section_name_86

private theorem convergent_stabilization.approx_ici_indicator {N N₀ : filtration_pair M} (h : N.good_matrix_predicate m.up) (up : m.converges_to_zero_at_step N.up N₀.up) (eval_composed_with_w_nonzero : m.converges_to_zero_at_step N.eval_composed_with_w_nonzero N₀.eval_composed_with_w_nonzero)
    {a : ℝ} (ha : N₀.up.ad_equiv_t_scalar_action {a} = 0) :
    m.convergent_stabilization (N.fin_succ_is_type_fn ((Set.Ici a).indicator 1)) (N₀.fin_succ_is_type_fn ((Set.Ici a).indicator 1)) := by
  have stab_u := fun b => stab_lift (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨stab_u, squeeze_zero (fun _ => finite_strict_complete_distance.step_norm_nonneg _) (fun k => ?_) (by simpa using (up a).add (eval_composed_with_w_nonzero (-a)))⟩
  refine (graded_stable_part.idempotent_seminorm_triangle (ici_indicator_idempotent N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [indicator_Ici_gives_up_step, ← N.indicator_Ici_gives_up_step]
    exact (valued_lattice.rel_mono_left_modular_lattice_metric_2 (graded_stable_part.kernel_stable_part_le (stab_of_scalar_action stab_u k)) _).trans (graded_stable_part.rel_le_graded_stable_part _ _)
  · rw [complement_integral_eq N₀ a ha, eq_approx_filtration_pair_tov_chain_2, ← graded_stable_part.averaging_map_one (m.choose_approximation_element_filtration_pair_tov_chain k), ← graded_stable_part.averaging_map_subtractive]
    refine (valued_lattice.rel_mono_left_modular_lattice_metric_2 ?_ _).trans (graded_stable_part.rel_le_graded_stable_part _ _)
    exact (graded_stable_part.kernel_stable_part_le (stab_of_scalar_action (fun b => (Stab.one_2 _).sub_2 (stab_u b)) k)).trans
      (stable_part_monotone (complement_integral_bound N a))

theorem convergent_stabilization.fin_succ_is_type_fn {N N₀ : filtration_pair M} (h : N.good_matrix_predicate m.up) (up : m.converges_to_zero_at_step N.up N₀.up) (eval_composed_with_w_nonzero : m.converges_to_zero_at_step N.eval_composed_with_w_nonzero N₀.eval_composed_with_w_nonzero) (f : ℝ → K) :
    m.convergent_stabilization (N.fin_succ_is_type_fn f) (N₀.fin_succ_is_type_fn f) := by
  by_cases hf : countably_valued_measurable f
  · have closed : graded_stable_part.ring_like_structure_on_relation fun f : ℝ → K => m.convergent_stabilization (simple_func_integral N.canonical_chain f) (simple_func_integral N₀.canonical_chain f) :=
      { one := by simpa only [simple_func_integral_one] using convergent_stabilization.one_2
        add := fun f g hf hg p q => by simpa only [simple_func_integral_add hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [simple_func_integral_mul hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [simple_func_integral_smul_module_map_teichmuller_2 c hf] using p.smul c
        lim := fun f g hf hg p lim => convergent_stabilization.le_of_seq_limit p (fun b => stab_lift (h b) f)
          (graded_stable_part.integral_tendsto_zero _ hf hg lim) (graded_stable_part.integral_tendsto_zero _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.ad_equiv_t_scalar_action {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.predicate_dense_set_extension (atoms.dense_compl ℝ) (fun a ha => convergent_stabilization.approx_ici_indicator h up eval_composed_with_w_nonzero (by simpa using ha)) hf
  · have zero : ∀ n : filtration_pair M, n.fin_succ_is_type_fn f = 0 := fun n => (simple_func_integral_exists n.canonical_chain).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact convergent_stabilization.zero_2

private theorem convergent_stabilization.approx_step_tendsto (h : m.convergent_stabilization φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => valued_lattice.discr_abs_ge_one (m.stable_part k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => valued_lattice.discr_abs_ge_one (L := M.Sub Unit) ((m.stable_part k S).map_algEndo (m.averaging_map k φ)) (S₀.map_algEndo φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => valued_lattice.symmetric_rel_nonneg _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (valued_lattice.triangle_inequality_relation _ ((m.stable_part k S).map_algEndo φ₀) _).trans (add_le_add ?_ (graded_stable_part.mul_metric_monotone _ _ _))
  simpa using finite_strict_complete_distance.mul_metric_monotone (m.averaging_map k φ) φ₀ (m.stable_part k S)

theorem converges_to_zero_at_step.mem_and_inv_mem_implies_reduction_nonzero {u u₀ : (weighted_family M)ˣ} (h : m.convergent_stabilization u.1 u₀.1) (h' : m.convergent_stabilization u⁻¹.1 u₀⁻¹.1) (hx : m.converges_to_zero_at_step x x₀) :
    m.converges_to_zero_at_step (units_to_order_iso u • x) (units_to_order_iso u₀ • x₀) := fun a =>
  (h.approx_step_tendsto (hx a)).congr fun k => by
    rw [unit_smul_step_eval, unit_smul_step_eval, eq_approx_filtration_pair_tov_chain_3, eq_approx_filtration_pair_tov_chain_3, eq_approx_filtration_pair_tov_chain_2,
      graded_stable_part.stable_part_unit_map_eq (stab_of_scalar_action h.1 k) (stab_of_scalar_action h'.1 k)]

theorem relation_preservation_under_equivalence (h : m.convergent_stabilization φ φ₀) (hx : m.converges_to_zero_at_step x x₀) (hy : m.converges_to_zero_at_step y y₀) (s : good_shift_structure φ x y c) :
    good_shift_structure φ₀ x₀ y₀ c := fun a =>
  valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_2 (h.approx_step_tendsto (hx a)) (hy (a - c))
    (.of_forall fun _ => (stable_part_map_le h.1 _).trans (stable_part_monotone (s a)))

theorem relation_preservation_under_equivalence_2 (hx : m.converges_to_zero_at_step x x₀) (hy : m.converges_to_zero_at_step y y₀) (s : witt_congruence_pair x y c) : witt_congruence_pair x₀ y₀ c :=
  ⟨fun a => valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_2 (hx a) (hy (a - c)) (.of_forall fun _ => stable_part_monotone (s.1 a)),
    fun a => valued_lattice.tendsto_le_of_eventually_le_modular_lattice_metric_2 (hy a) (hx (a - c)) (.of_forall fun _ => stable_part_monotone (s.2 a))⟩
end filtration_pair

end entropy_decomposition_determinant.module_map_teichmuller
