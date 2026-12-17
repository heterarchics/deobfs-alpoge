module

public import Proofs.isometric_lattice_embedding

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L L' : Type*} [Lattice L] [valued_lattice L] [Lattice L'] [valued_lattice L']

theorem rel_le_valuation (a b : L) : rel a b ≤ join_meet_val_diff a b := by linarith [symmetric_rel_decomposition a b, rel_nonneg_modular_lattice_metric_2 b a]

theorem rel_triangle_inequality_modular_lattice_metric_2 (a b a' b' : L) : rel a b ≤ rel a' b' + join_meet_val_diff a a' + join_meet_val_diff b b' := by
  linarith [rel_triangle_inequality_modular_lattice_metric_3 a a' b, rel_triangle_inequality_modular_lattice_metric_3 a' b' b, rel_le_valuation a a', rel_le_valuation b' b, dist_comm_modular_lattice_metric_2 b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ epsilon_closure {b | ∃ b', P b b'})
include short

theorem val_monotone_under_approximation {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : join_meet_val_diff a' b' ≤ join_meet_val_diff a b := by
  rw [symmetric_rel_decomposition, symmetric_rel_decomposition]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem exists_lower_bound_valuation (a : L) : ∃ c : L', ∀ x x', P x x' → join_meet_val_diff c x' ≤ join_meet_val_diff a x := by
  choose b hb of_target using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := full_limit_construction b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [val_monotone_under_approximation short (hb' m) (hb' n), triangle_inequality_relation (b m) a (b n), dist_comm_modular_lattice_metric_2 (b m) a, of_target m, of_target n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (join_meet_val_diff a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [val_monotone_under_approximation short (hb' n) hx, triangle_inequality_relation c (b' n) x', dist_comm_modular_lattice_metric_2 c (b' n), triangle_inequality_relation (b n) a x,
    dist_comm_modular_lattice_metric_2 (b n) a, of_target n]

theorem exists_monotone_section_preserving_valuation (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using exists_lower_bound_valuation short dense
  refine ⟨⟨f, fun a b hab => le_of_rel_nonpos_modular_lattice_metric_2 (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    eq_of_rel_sum_zero (le_antisymm ((hf a a a' h).trans_eq (dist_self_eq_zero_modular_lattice_metric a)) (symmetric_rel_nonneg _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, of_target⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, valuation_inequality_via_constant_substitution⟩ := dense b (ε / 4) (by positivity)
    linarith [rel_triangle_inequality_modular_lattice_metric_2 (f a) (f b) x' y', short hx hy, rel_triangle_inequality_modular_lattice_metric_2 x y a b, rel_eq_zero_of_le_modular_lattice_metric hab, hf a x x' hx,
      hf b y y' hy, dist_comm_modular_lattice_metric_2 x a, dist_comm_modular_lattice_metric_2 y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, of_target⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_2 (f a) x')
    have h₂ := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_2 a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem le_of_step_le_on_dense {s : Set L} (dense : ∀ a, a ∈ epsilon_closure s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, join_meet_val_diff a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, of_target⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [of_target b hab, h b hb]

end valued_lattice

namespace valued_complete_lattice
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L']

theorem monotone_decomposition_of_join {f : L → L'} (hf : Monotone f) (boolean_component_weight : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (valued_lattice.val_antisymm (sup_le (hf ha) (hf hb)) ?_).symm
  have := valued_lattice.val_add_lattice (f a) (f b)
  rw [ind.eq_bot, val_bot, boolean_component_weight, boolean_component_weight] at this
  rw [boolean_component_weight]
  linarith

end valued_complete_lattice

end entropy_decomposition_determinant
