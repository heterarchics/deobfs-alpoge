module

public import Proofs.coupling_measure_entropy_2
import Proofs.integral_convergence_telescoping

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.iterative_join_energy
open shift_admissible_point shifted_valued_lattice valued_lattice
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]

theorem rel_shift_invariant_iterative_join_energy (s : ℝ) (a b : L) : join_meet_val_diff (shifted_valued_lattice.shift s a) (shifted_valued_lattice.shift s b) = join_meet_val_diff a b := by
  rw [symmetric_rel_decomposition, symmetric_rel_decomposition, rel_shift_invariant_shift_action_properties, rel_shift_invariant_shift_action_properties]

theorem rel_lipschitz_iterative_join_energy_2 (a a' b b' : L) : |rel a b - rel a' b'| ≤ join_meet_val_diff a a' + join_meet_val_diff b b' := by
  have h₁ := rel_triangle_inequality_modular_lattice_metric_3 a a' b
  have h₂ := rel_triangle_inequality_modular_lattice_metric_3 a' b' b
  have h₃ := rel_triangle_inequality_modular_lattice_metric_3 a' a b'
  have h₄ := rel_triangle_inequality_modular_lattice_metric_3 a b b'
  rw [symmetric_rel_decomposition, symmetric_rel_decomposition, abs_le]
  constructor <;> linarith [rel_nonneg_modular_lattice_metric_2 a a', rel_nonneg_modular_lattice_metric_2 a' a, rel_nonneg_modular_lattice_metric_2 b b', rel_nonneg_modular_lattice_metric_2 b' b]

private theorem integrable_rel_bound {A : ℕ → shift_admissible_point L} {a : L} (lim : Tendsto (fun n => join_meet_val_diff (A n).pt a) atTop (𝓝 0))
    (H : shift_admissible_point L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shifted_valued_lattice.shift r a) + rel a (shifted_valued_lattice.shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shifted_valued_lattice.shift r a) + rel a (shifted_valued_lattice.shift r H.pt)) ≤ c / 2 := by
  refine monotone_convergence_integral_bound (f := fun n r => cross_rel H (A n) r + cross_rel (A n) H r)
    (fun n => (integrable_on_positive_reals_of_pair_function ..).add (integrable_on_positive_reals_of_pair_function ..))
    (fun n r => add_nonneg (distance_nonneg_orthogonal_pair_lattice_steps ..) (distance_nonneg_orthogonal_pair_lattice_steps ..)) (fun r => Tendsto.add ?_ ?_)
    (hc.mono fun n hn => by rw [rep_distance_squared] at hn; linarith)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, cross_rel, dist_self_eq_zero_modular_lattice_metric, zero_add, rel_shift_invariant_iterative_join_energy] using
      rel_lipschitz_iterative_join_energy_2 H.pt H.pt (shifted_valued_lattice.shift r (A n).pt) (shifted_valued_lattice.shift r a)
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    simpa only [Real.dist_eq, cross_rel, dist_self_eq_zero_modular_lattice_metric, add_zero] using
      rel_lipschitz_iterative_join_energy_2 (A n).pt a (shifted_valued_lattice.shift r H.pt) (shifted_valued_lattice.shift r H.pt)

theorem distance_squared_bound_from_limit {A : ℕ → shift_admissible_point L} {B : shift_admissible_point L} (lim : Tendsto (fun n => join_meet_val_diff (A n).pt B.pt) atTop (𝓝 0))
    (H : shift_admissible_point L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  have := (integrable_rel_bound lim H hc).2
  rw [rep_distance_squared]
  simp only [cross_rel]
  linarith

theorem existence_of_limit_point {A : ℕ → shift_admissible_point L} {a : L} (lim : Tendsto (fun n => join_meet_val_diff (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : shift_admissible_point L, B.pt = a := by
  have chain : ∀ s, 0 ≤ s → a ≤ shifted_valued_lattice.shift s a := fun s hs =>
    tendsto_le_of_eventually_le_modular_lattice_metric_2 (b := fun n => shifted_valued_lattice.shift s (A n).pt) lim (by simpa only [rel_shift_invariant_iterative_join_energy] using lim)
      (Eventually.of_forall fun n => (A n).chain s hs)
  have int := (integrable_rel_bound lim o hc).1
  exact ⟨⟨a, chain, integrable_on_rel_shift _ shift_ge_base int fun r => le_add_of_nonneg_left (rel_nonneg_modular_lattice_metric_2 ..),
    integrable_on_rel_shift _ chain int fun r => le_add_of_nonneg_right (rel_nonneg_modular_lattice_metric_2 ..)⟩, rfl⟩

theorem complete_space_instance_iterative_join_energy : CompleteSpace (shift_admissible_point L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun A hA => ?_
  have cauchy_schwarz_pos_def := Metric.cauchySeq_iff.1 hA
  obtain ⟨a, lim⟩ := full_limit_construction (fun n => (A n).pt) fun ε hε => by
    have pos : 0 < √(rank L) + 1 := by positivity
    obtain ⟨k, hk⟩ := cauchy_schwarz_pos_def (ε / (√(rank L) + 1)) (div_pos hε pos)
    refine ⟨k, fun m hm n hn => (pt_bound_by_dist ..).trans_lt ?_⟩
    have := (lt_div_iff₀ pos).1 (hk m hm n hn)
    linarith [dist_nonneg (x := A m) (y := A n)]
  obtain ⟨R, -, hR⟩ := hA.isBounded_range.subset_closedBall_lt 0 o
  obtain ⟨B, rfl⟩ := existence_of_limit_point lim (c := R ^ 2) (Eventually.of_forall fun n =>
    pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.1 (hR (mem_range_self n))) 2)
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := cauchy_schwarz_pos_def (ε / 2) (half_pos hε)
  refine ⟨k, fun n hn => ?_⟩
  have := distance_squared_bound_from_limit lim (A n) (c := (ε / 2) ^ 2) ((eventually_ge_atTop k).mono fun m hm =>
    pow_le_pow_left₀ dist_nonneg (hk n hn m hm).le 2)
  exact (le_of_sq_le_sq (by simpa using this) (half_pos hε).le).trans_lt (half_lt_self hε)

end entropy_decomposition_determinant.iterative_join_energy
