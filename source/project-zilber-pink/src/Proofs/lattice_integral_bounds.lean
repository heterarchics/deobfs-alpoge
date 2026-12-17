module
public import Proofs.empty_module_placeholder_4
import Proofs.antitone_lub_increment_density

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.lattice_integral_bounds
open ring_like_structure_on_relation scaled_increment_density

theorem antitone_step_function_lattice_integral_bounds_3 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 :=
  fun _ _ _ => by dsimp only; split_ifs <;> linarith

theorem integral_bound_monotone_antitone {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have hV : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hV' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    (mono.comp fun _ _ h => sub_le_sub_right h φ).intervalIntegrable
  have h₁ := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((hV a c).sub hV') fun t _ => inc t
  rw [intervalIntegral.integral_sub (hV a c) hV', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
  have up := intervalIntegral.integral_mono_on (by linarith : c - φ ≤ c) (hV _ _) intervalIntegrable_const
    fun t _ => le t
  have low := intervalIntegral.integral_mono_on (by linarith : a - φ ≤ a) intervalIntegrable_const (hV _ _)
    fun _ ht => mono ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
  nlinarith

theorem integral_bound_with_tail_condition {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key : ∀ s, 0 ≤ s → ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := fun s hs => by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitone_step_function_lattice_integral_bounds_3 hm).intervalIntegrable,
      intervalIntegral.integral_div, integral_equals_finite_sum (by linarith) hs (antitone_step_function_lattice_integral_bounds_3 hm)]
    have h := integral_bound_monotone_antitone mono le hφ.le anti inc (by linarith : -s ≤ s)
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def sub_lattice_eval (n : T.Sub ι) (t : ℝ) : ℝ := T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (n ⊓ T.nat_poly_bound_growth_bound_predicates (-t) (T.o.pow ι))

private theorem energy_in_cone (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (eval_of_le_member_in_le t (T.o_in_C_unit ι))

private theorem sub_lattice_eval_monotone (hn : n ∈ T.L ι) : Monotone (sub_lattice_eval n) := fun _ _ h =>
  potential_monotone_on_chain (energy_in_cone hn _) (energy_in_cone hn _) (inf_le_inf_left n (antitone_in_time (neg_le_neg h) pow_in_class))

private theorem tree_function_difference_bound (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.nat_poly_bound_growth_bound_predicates (-t) S ≤ n) (hφ : 0 ≤ φ) : T.cross_rel S φ ≤ sub_lattice_eval n t - sub_lattice_eval n (t - φ) := by
  have sub : T.nat_poly_bound_growth_bound_predicates (-(t - φ)) (T.o.pow ι) ≤ T.nat_poly_bound_growth_bound_predicates (-t) (T.o.pow ι) := antitone_in_time (by linarith) pow_in_class
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (sub_lattice_eval_monotone hn (by linarith))) ?_
  rw [sub_lattice_eval, sub_lattice_eval, ← rel_equals_potential_difference (energy_in_cone hn _) (energy_in_cone hn _) (inf_le_inf_left n sub)]
  calc T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) = T.rel (T.nat_poly_bound_growth_bound_predicates (-t) S) (T.nat_poly_bound_growth_bound_predicates (-(t - φ)) (T.o.pow ι)) := by
        rw [← rel_scaled_by_t (-t) hS (scaled_power_in_carrier φ), additive_composition, show -t + φ = -(t - φ) by ring]
    _ ≤ T.rel (n ⊓ T.nat_poly_bound_growth_bound_predicates (-t) (T.o.pow ι)) (T.nat_poly_bound_growth_bound_predicates (-(t - φ)) (T.o.pow ι)) :=
        T.todistance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 (le_inf le ((strict_mono_iff (-t) hS pow_in_class).2 ho)) _
    _ = _ := T.todistance_structure_entropy_decomposition_determinant.rel_meet_congr (by rw [inf_eq_right.2 (inf_le_inf_left n sub), inf_assoc, inf_eq_right.2 sub])

private theorem tree_tail_tendsto_zero (hn : n ∈ T.L ι) :
    Tendsto (fun t => sub_lattice_eval n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, sub_lattice_eval n (-t) + t * Fintype.card ι = -(T.rel (T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) n).toReal := fun t => by
    have hW := eval_of_le_member_in_le t (T.o_in_C_unit ι)
    have e' : T.rel (T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) n = T.rel (T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) (n ⊓ T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) := by
      rw [← T.todistance_structure_entropy_decomposition_determinant.rel_inf_eq_rel _ n, inf_comm]
    rw [sub_lattice_eval, neg_neg, e', rel_equals_potential_difference hW (energy_in_cone hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (potential_monotone_on_chain hW (energy_in_cone hn t) inf_le_right)),
      translate_degree_shift t (T.o_in_C_unit ι), T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.rank_zero_eq_zero ι]
    ring
  simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nhds_bot_mono' (T.tails n hn) fun _ => le_add_self)).neg

theorem tree_integral_bound (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.nat_poly_bound_growth_bound_predicates (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.cross_rel (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.cross_rel (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n :=
  integral_bound_with_tail_condition (V := sub_lattice_eval n) (sub_lattice_eval_monotone hn)
    (fun _ => potential_monotone_on_chain hn (energy_in_cone hn _) inf_le_left) hφ (Nat.cast_nonneg _) (tree_tail_tendsto_zero hn)
    (fun _ _ h => monotone_in_subset (ho _) (anti h) hφ.le) (fun t => tree_function_difference_bound hn (hA t) (ho t) (le t) hφ.le) int

end entropy_decomposition_determinant.lattice_integral_bounds
