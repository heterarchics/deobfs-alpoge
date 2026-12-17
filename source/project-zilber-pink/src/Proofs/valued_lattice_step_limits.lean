module

public import Proofs.step_function_integral_3

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant
open valued_lattice

private theorem val_triangle_inequality {L : Type*} [valued_complete_lattice L] (p q : L) : val p ≤ val q + rel p q := by
  have := val_monotone_orthogonal_pair_lattice_steps_3 (inf_le_right : p ⊓ q ≤ q); unfold rel; linarith

variable {L : Type*} [valued_complete_lattice L] (hm : lift_sum_formula L = 1)
include hm

theorem step_rel_dist_bound (x y : step_function_structure_entropy_decomposition_determinant L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have hi := rel_integrable x y
  have existence_special_eigenvector : ∀ c ∈ Icc b a, rel (x.step a) (y.step b) ≤ rel (x.step c) (y.step c) :=
    fun c hc => (rel_mono_left_modular_lattice_metric_3 (x.anti hc.2) _).trans (rel_antitone_right_submodule_relation_properties _ (y.anti hc.1))
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        simp [Real.volume_real_Icc_of_le h]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc existence_special_eigenvector
    _ ≤ ∫ c, rel (x.step c) (y.step c) :=
        setIntegral_le_integral hi (Eventually.of_forall fun c => rel_nonneg_modular_lattice_metric_3 _ _)
    _ ≤ dist x y := rel_integral_bounded_by_dist hm x y

variable {I : Type*} {l : Filter I} {x : I → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L} (h : Tendsto x l (𝓝 y))
include h

theorem rel_step_tendsto_zero {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have hd : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  have hab : 0 < a - b := sub_pos.2 lt
  refine ⟨squeeze_zero (fun _ => rel_nonneg_modular_lattice_metric_3 _ _) (fun i => ?_) hd,
    squeeze_zero (fun _ => rel_nonneg_modular_lattice_metric_3 _ _) (fun i => ?_) hd⟩
  · rw [le_div_iff₀ hab, mul_comm]; exact step_rel_dist_bound hm _ _ lt.le
  · rw [le_div_iff₀ hab, mul_comm, dist_comm]; exact step_rel_dist_bound hm _ _ lt.le

theorem val_step_limit_identification [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) :
    val (y.step b) = G b := by
  have up : ∀ c d, c < d → val (y.step d) ≤ G c := fun c d hcd =>
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (lim c).add (rel_step_tendsto_zero hm h hcd).2)
      fun i => val_triangle_inequality _ _
  have bounded_of_succ : ∀ c d, c < d → G d ≤ val (y.step c) := fun c d hcd =>
    le_of_tendsto_of_tendsto' (lim d)
      (by simpa using tendsto_const_nhds.add (rel_step_tendsto_zero hm h hcd).1)
      fun i => val_triangle_inequality _ _
  apply le_antisymm
  · exact ge_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio b) fun c hc => up c b hc)
  · exact le_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi b) fun d hd => bounded_of_succ b d hd)

theorem step_tendsto_zero_orthogonal_pair_lattice_steps_3 {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => D1_lt_d ((x i).step b) (y.step b)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h_local_choice⟩ := Metric.continuousAt_iff.1 cont (ε / 4) (by positivity)
  have Z_satisfies_relation : ∀ c, |c - b| < δ → |val (y.step c) - val (y.step b)| < ε / 4 := fun c hc => by
    simpa [Real.dist_eq] using h_local_choice (by simpa [Real.dist_eq] using hc)
  have h1 := Z_satisfies_relation (b - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := Z_satisfies_relation (b + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have e1 := (rel_step_tendsto_zero hm h (a := b) (b := b - δ / 2) (by linarith)).1
  have e2 := (rel_step_tendsto_zero hm h (a := b + δ / 2) (b := b) (by linarith)).2
  filter_upwards [(tendsto_order.1 e1).2 (ε / 4) (by positivity),
    (tendsto_order.1 e2).2 (ε / 4) (by positivity)] with i r1 r2
  have t1 := rel_triangle_ineq ((x i).step b) (y.step (b - δ / 2)) (y.step b)
  have t2 := rel_triangle_ineq (y.step b) (y.step (b + δ / 2)) ((x i).step b)
  have s1 : rel (y.step (b - δ / 2)) (y.step b) = val (y.step (b - δ / 2)) - val (y.step b) := by
    rw [rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_eq_left.2 (y.anti (by linarith))]
  have s2 : rel (y.step b) (y.step (b + δ / 2)) = val (y.step b) - val (y.step (b + δ / 2)) := by
    rw [rel_eq_val_join_sub_val_modular_lattice_metric_3, sup_eq_left.2 (y.anti (by linarith))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg_modular_lattice_metric _ _), dist_eq_rel_add]
  rw [abs_lt] at h1 h2
  linarith

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
