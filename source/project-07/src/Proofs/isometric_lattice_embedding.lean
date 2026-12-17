module

public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology
noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L L' L'' : Type*} [Lattice L] [valued_lattice L] [Lattice L'] [valued_lattice L'] [Lattice L''] [valued_lattice L'']

theorem monotone_valuation_difference_bound {f : L → L'} (hf : Monotone f)
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : join_meet_val_diff (f a) (f b) ≤ join_meet_val_diff a b :=
  (sub_le_sub (val_monotone_modular_lattice_metric_2 (hf.le_map_sup a b)) (val_monotone_modular_lattice_metric_2 (hf.map_inf_le a b))).trans (boolean_component_weight _ _ inf_le_sup)

theorem nonexpansive_agreement_on_dense_set {s : Set L} (dense : ∀ a, a ∈ epsilon_closure s) {f g : L → L'} (hf : ∀ a b, join_meet_val_diff (f a) (f b) ≤ join_meet_val_diff a b)
    (hg : ∀ a b, join_meet_val_diff (g a) (g b) ≤ join_meet_val_diff a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_rel_sum_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (symmetric_rel_nonneg _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := triangle_inequality_relation (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, dist_comm_modular_lattice_metric_2] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ epsilon_closure {b | ∃ b', P b b'})
include val_eq inf

theorem isometry_preserves_distance_modular_lattice_metric {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : join_meet_val_diff a' b' = join_meet_val_diff a b := by
  rw [val_pair_formula, val_pair_formula, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem approximate_isomorphism_existence (a : L) : ∃ c : L', ∀ x x', P x x' → join_meet_val_diff c x' ≤ join_meet_val_diff a x := by
  choose b hb of_target using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := full_limit_construction b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [isometry_preserves_distance_modular_lattice_metric val_eq inf (hb' m) (hb' n)]
    linarith [triangle_inequality_relation (b m) a (b n), dist_comm_modular_lattice_metric_2 (b m) a, of_target m, of_target n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (join_meet_val_diff a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := isometry_preserves_distance_modular_lattice_metric val_eq inf (hb' n) hx
  linarith [triangle_inequality_relation c (b' n) x', dist_comm_modular_lattice_metric_2 c (b' n), triangle_inequality_relation (b n) a x, dist_comm_modular_lattice_metric_2 (b n) a, of_target n]

theorem partial_choice_extension : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using approximate_isomorphism_existence val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_rel_sum_zero (le_antisymm ((hf a a a' h).trans_eq (dist_self_eq_zero_modular_lattice_metric a)) (symmetric_rel_nonneg _ _))
  have realized_L_lipschitz : ∀ a b, join_meet_val_diff (f a) (f b) ≤ join_meet_val_diff a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, of_target⟩ := dense b (ε / 2) (half_pos hε)
    linarith [triangle_inequality_relation (f a) x' (f b), dist_comm_modular_lattice_metric_2 x' (f b), hf a x x' hx, hf b x x' hx, triangle_inequality_relation a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, of_target⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_2 (f a) x')
    have h₂ := abs_le.1 (abs_val_diff_le_dist_modular_lattice_metric_2 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine nonexpansive_agreement_on_dense_set dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (realized_L_lipschitz _ _).trans (dist_inf_le_dist ..)) (fun _ _ => (dist_inf_le_dist ..).trans (realized_L_lipschitz _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine nonexpansive_agreement_on_dense_set dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (realized_L_lipschitz _ _).trans (dist_inf_le_dist ..)) (fun _ _ => (dist_inf_le_dist ..).trans (realized_L_lipschitz _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end valued_lattice

end entropy_decomposition_determinant
