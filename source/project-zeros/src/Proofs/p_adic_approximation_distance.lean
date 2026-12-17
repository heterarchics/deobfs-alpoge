module

public import Proofs.witt_vector_frobenius
public import Proofs.zeta_measure_existence
public import Proofs.sup_convolution_approximation
public import Proofs.step_function_operations
public import Proofs.metric_space_integral_dist

@[expose] public section

open Filter Topology
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

namespace p_adic_separation_and_convergence
variable {L : Type} [valued_complete_lattice L]

theorem dist_bound_by_epsilon {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (hδ : 0 ≤ δ) (h : corner_distance_structure x y δ) : dist x y ≤ δ * √(top_val L) :=
  step_function_structure_entropy_decomposition_determinant.mutual_approx_bound hδ (fun a => h.1 a) fun a => h.2 a

theorem sublevel_set_is_closed (x : step_function_structure_entropy_decomposition_determinant L) (δ : ℝ) : IsClosed {z : step_function_structure_entropy_decomposition_determinant L | corner_distance_structure x z δ} := by
  have eq : {z : step_function_structure_entropy_decomposition_determinant L | corner_distance_structure x z δ} = {z | x.translate_step (-δ) ≤ z} ∩ {z | z ≤ x.translate_step δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (step_function_structure_entropy_decomposition_determinant.le_relation_closed.preimage (continuous_const.prodMk continuous_id)).inter
    (step_function_structure_entropy_decomposition_determinant.le_relation_closed.preimage (continuous_id.prodMk continuous_const))

theorem geometric_decay_to_zero (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem ultrametric_separation (p : ℕ) [Fact p.Prime] {y y' : step_function_structure_entropy_decomposition_determinant L} {c : ℝ}
    (h : ∀ᶠ D in atTop, corner_distance_structure y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (geometric_decay_to_zero p |c|).mul_const √(top_val L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_bound_by_epsilon (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end p_adic_separation_and_convergence

open p_adic_separation_and_convergence in
theorem instance_of_algebraic_number_theory_minkowski : p_adic_separation_and_convergence := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have cauchy_schwarz_pos_def : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((geometric_decay_to_zero p |c|).mul_const √(top_val (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_bound_by_epsilon (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := step_function_structure_entropy_decomposition_determinant.space_is_complete_orthogonal_pair_lattice_steps (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cauchy_schwarz_pos_def
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (sublevel_set_is_closed (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine ultrametric_separation p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_bound_by_epsilon hc h
    rwa [show top_val (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end spectral_character_approximation.witt_vector_p_adic_framework
