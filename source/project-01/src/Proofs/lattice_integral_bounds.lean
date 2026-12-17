module

public import Proofs.empty_module_placeholder_6
import Proofs.lub_degree_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.lattice_integral_bounds
open ring_like_structure_on_relation scaled_increment_density

theorem antitone_step_function_lattice_integral_bounds_2 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_bound_monotone_V {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have pair_snd_has_int_bound : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub pair_snd_has_int_bound) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) pair_snd_has_int_bound, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have witt_poly_var := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top witt_poly_var
  linarith

theorem integral_bound_with_tail {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_bound_monotone_V mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_step_function_lattice_integral_bounds_2 hm).intervalIntegrable,
    integral_discretization hc' hc (antitone_step_function_lattice_integral_bounds_2 hm), intervalIntegral.integral_div]
  linarith

variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def sub_lattice_eval (n : T.Sub ι) (t : ℝ) : ℝ := T.tonorm_structure_entropy_decomposition_determinant.atom_2 (n ⊓ T.power_sum_product_bound (-t) (T.o.pow ι))

private theorem sub_lattice_closed_under_meet (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.power_sum_product_bound t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (eval_of_le_member_in_le t (T.T_o_in_C_unit ι))

private theorem sub_lattice_eval_monotone (hn : n ∈ T.L ι) : Monotone (sub_lattice_eval n) := fun _ _ h =>
  measure_monotone_on_subtrees (sub_lattice_closed_under_meet hn _) (sub_lattice_closed_under_meet hn _) (inf_le_inf_left n (shift_antitone_in_t (neg_le_neg h) pow_in_class))

private theorem lattice_increment_bound (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.power_sum_product_bound (-t) S ≤ n) (hφ : 0 ≤ φ) : T.cross_rel S φ ≤ sub_lattice_eval n t - sub_lattice_eval n (t - φ) := by
  have low : T.power_sum_product_bound (-(t - φ)) (T.o.pow ι) ≤ T.power_sum_product_bound (-t) (T.o.pow ι) := shift_antitone_in_t (by linarith) pow_in_class
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (sub_lattice_eval_monotone hn (sub_le_self t hφ))) ?_
  rw [sub_lattice_eval, sub_lattice_eval, ← relation_as_measure_difference (sub_lattice_closed_under_meet hn _) (sub_lattice_closed_under_meet hn _) (inf_le_inf_left n low),
    ← rel_scaled_by_t (-t) hS (scaled_power_in_carrier φ), scaled_power_additivity, show -t + φ = -(t - φ) by ring]
  refine (T.rel_mono_left_modular_lattice_metric_2 (le_inf le ((shift_le_iff _ hS pow_in_class).2 ho)) _).trans_eq (T.rel_eq_of_inf_eq ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem lattice_eval_tail_decay (hn : n ∈ T.L ι) :
    Tendsto (fun t => sub_lattice_eval n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := eval_of_le_member_in_le t (T.T_o_in_C_unit ι)
    rw [Function.comp_apply, ← T.rel_inf_eq_rel, inf_comm, relation_as_measure_difference ht (sub_lattice_closed_under_meet hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (measure_monotone_on_subtrees ht (sub_lattice_closed_under_meet hn t) inf_le_right)), eval_shifts_degree_by_card t (T.T_o_in_C_unit ι),
      norm_structure_entropy_decomposition_determinant.rank_of_zero_is_zero, sub_lattice_eval, neg_neg]
    ring

theorem lattice_integral_inequality (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.power_sum_product_bound (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.cross_rel (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.cross_rel (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.tonorm_structure_entropy_decomposition_determinant.atom_2 n :=
  integral_bound_with_tail (sub_lattice_eval_monotone hn) (fun _ => measure_monotone_on_subtrees hn (sub_lattice_closed_under_meet hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (lattice_eval_tail_decay hn) (fun x _ h => monotone_in_subset (ho x) (anti h) hφ.le)
    (fun b => lattice_increment_bound hn (hA b) (ho b) (le b) hφ.le) int

end entropy_decomposition_determinant.lattice_integral_bounds
