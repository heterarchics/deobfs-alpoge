module

public import Proofs.step_function_copair_integral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

structure distinguished_subset {L : Type*} [valued_complete_lattice L] (𝒟 : Set L) : Prop where
  top : ⊤ ∈ 𝒟
  bot : ⊥ ∈ 𝒟
  sup : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊔ b ∈ 𝒟
  inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟
  lim : ∀ a, (∀ ε > 0, ∃ b ∈ 𝒟, valued_lattice.join_meet_val_diff a b < ε) → a ∈ 𝒟

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem joint_law_of_step_product (x y : step_function_structure_entropy_decomposition_determinant L) (a b : ℝ) :
    (joint_step_measure x y).real (Ici a ×ˢ Iio b) = rel (x.step a) (y.step b) := by
  have h := measureReal_union (μ := joint_step_measure x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, pair_measure_half_line, pair_measure_quadrant_formula] at h
  rw [rel, h, add_sub_cancel_right]

theorem step_distance_lower_bound (x y : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * rel (x.step a) (y.step (a - r)) ≤ dist x y ^ 2 := by
  have int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (joint_step_measure x y) :=
    ((fst_memLp2_coupling x y).sub (snd_memLp2_coupling x y)).integrable_sq
  rw [← joint_law_of_step_product, rep_distance_squared]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg r))
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => sq_nonneg _) int (r ^ 2))
  have h₁ : a ≤ p.1 := hp.1
  have h₂ : p.2 < a - r := hp.2
  exact pow_le_pow_left₀ hr.le (by linarith) 2

theorem step_value_approximation (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have dir : Directed (· ≥ ·) fun b : Iio a => x.step b := fun b c =>
    ⟨max b c, x.anti (le_max_left b c), x.anti (le_max_right b c)⟩
  have neighborhood_property_conclusion := valued_complete_lattice.val_iInf_is_glb dir
  rw [iInf_subtype'', ← x.left a] at neighborhood_property_conclusion
  obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := neighborhood_property_conclusion.exists_between (lt_add_of_pos_right _ hε)
  exact ⟨b, b.2, hb⟩
end step_function_structure_entropy_decomposition_determinant

namespace distinguished_subset
open normed_smul_metric_space valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {𝒟 : Set L} (h : distinguished_subset 𝒟)
include h

theorem distinguished_subset_closed_under_iSup {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨆ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := valued_complete_lattice.val_iSup_approx_by_finset a hε
  refine ⟨s.sup a, Finset.sup_induction h.bot h.sup fun i _ => ha i, ?_⟩
  rw [dist_comm_modular_lattice_metric_2, dist_eq_rank_sub (Finset.sup_le fun i _ => le_iSup a i)]
  linarith

theorem iInf_mem_D {ι : Type*} {a : ι → L} (ha : ∀ i, a i ∈ 𝒟) : ⨅ i, a i ∈ 𝒟 := h.lim _ fun ε hε => by
  obtain ⟨s, hs⟩ := valued_complete_lattice.exists_finset_inf_approximates_iInf a hε
  refine ⟨s.inf a, Finset.inf_induction h.top h.inf fun i _ => ha i, ?_⟩
  rw [dist_eq_rank_sub (Finset.le_inf fun i _ => iInf_le a i)]
  linarith

theorem zero_step_eq_ite (t : ℝ) : (0 : step_function_structure_entropy_decomposition_determinant L).step t ∈ 𝒟 := by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  split_ifs
  exacts [h.top, h.bot]

theorem smul_step_eq_step_div (c : ℝ≥0) {x : step_function_structure_entropy_decomposition_determinant L} (hx : ∀ t, x.step t ∈ 𝒟) (t : ℝ) : (c • x).step t ∈ 𝒟 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]; exact h.zero_step_eq_ite t
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc]; exact hx _

theorem add_step {x y : step_function_structure_entropy_decomposition_determinant L} (hx : ∀ t, x.step t ∈ 𝒟) (hy : ∀ t, y.step t ∈ 𝒟) (t : ℝ) :
    (x ⊞₂ y).step t ∈ 𝒟 := by
  rw [step_function_structure_entropy_decomposition_determinant.add_step, ← iInf_subtype'']
  exact h.iInf_mem_D fun c => h.distinguished_subset_closed_under_iSup fun a => h.inf _ (hx _) _ (hy _)

theorem is_closed_step_in_domain : IsClosed {y : step_function_structure_entropy_decomposition_determinant L | ∀ t, y.step t ∈ 𝒟} := by
  refine isClosed_of_closure_subset fun y hy t => h.lim _ fun ε hε => ?_
  obtain ⟨b, hb, frame_derivative_formula⟩ := step_value_approximation y t (half_pos hε)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = t - r - r := ⟨(t - b) / 2, by linarith, by ring⟩
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (r * √(ε / 4)) (by positivity)
  have hsq : dist y z ^ 2 < r ^ 2 * (ε / 4) := by
    have := pow_lt_pow_left₀ hd dist_nonneg two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have h₁ : rel (y.step t) (z.step (t - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((step_distance_lower_bound y z t hr).trans_lt hsq) (sq_nonneg r)
  have h₂ : rel (z.step (t - r)) (y.step (t - r - r)) < ε / 4 :=
    lt_of_mul_lt_mul_left ((step_distance_lower_bound z y _ hr).trans_lt (dist_comm y z ▸ hsq)) (sq_nonneg r)
  have h₃ : rel (y.step (t - r - r)) (y.step t) < ε / 2 := by
    rw [rel, inf_eq_right.2 (y.anti hb.le)]
    linarith
  refine ⟨z.step (t - r), hz _, ?_⟩
  rw [symmetric_rel_decomposition]
  linarith [rel_triangle_inequality_modular_lattice_metric_3 (z.step (t - r)) (y.step (t - r - r)) (y.step t)]
end distinguished_subset

end entropy_decomposition_determinant
