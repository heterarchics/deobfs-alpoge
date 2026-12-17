module

public import Proofs.modular_lattice_metric

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L : Type*} [Lattice L] [valued_lattice L]

theorem val_monotone_modular_lattice_metric_3 {a b : L} (h : a ≤ b) : val a ≤ val b := valued_lattice.strict.monotone h

theorem val_pair_formula (a b : L) : join_meet_val_diff a b = val a + val b - 2 * val (a ⊓ b) := by
  have := valued_lattice.val_add_lattice a b
  rw [join_meet_val_diff]; linarith

theorem val_pair_nonneg (a b : L) : 0 ≤ join_meet_val_diff a b :=
  sub_nonneg.2 (val_monotone_modular_lattice_metric_3 (inf_le_left.trans le_sup_left))

theorem val_pair_bounds_val_diff (a b : L) : |val a - val b| ≤ join_meet_val_diff a b := by
  have h₁ := val_monotone_modular_lattice_metric_3 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := val_monotone_modular_lattice_metric_3 (inf_le_right : a ⊓ b ≤ b)
  rw [val_pair_formula, abs_le]
  constructor <;> linarith

theorem val_pair_sublattice_ineq (a b c : L) : join_meet_val_diff (a ⊔ c) (b ⊔ c) + join_meet_val_diff (a ⊓ c) (b ⊓ c) ≤ join_meet_val_diff a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    val_monotone_modular_lattice_metric_3 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    val_monotone_modular_lattice_metric_3 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := valued_lattice.val_add_lattice (a ⊔ b) c
  have h₄ := valued_lattice.val_add_lattice (a ⊓ b) c
  rw [join_meet_val_diff, join_meet_val_diff, join_meet_val_diff, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem val_pair_four_element_ineq (a b a' b' : L) :
    join_meet_val_diff (a ⊔ a') (b ⊔ b') + join_meet_val_diff (a ⊓ a') (b ⊓ b') ≤ join_meet_val_diff a b + join_meet_val_diff a' b' := by
  have h₁ := val_pair_sublattice_ineq a b a'
  have h₂ := val_pair_sublattice_ineq a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := triangle_inequality_relation (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := triangle_inequality_relation (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem val_meet_abs_diff_bound (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ join_meet_val_diff a b := by
  have h₁ := val_pair_sublattice_ineq a b u
  have h₂ := val_pair_nonneg (a ⊔ u) (b ⊔ u)
  have h₃ := val_pair_bounds_val_diff (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem val_meet_sum_ineq (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := valued_lattice.val_add_lattice (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := val_monotone_modular_lattice_metric_3 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem val_meet_diff_le_val_diff (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := val_meet_abs_diff_bound u a b
  rw [dist_eq_rank_sub h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end valued_lattice

namespace valued_complete_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem val_nonpos_implies_bot_valued_lattice_interval_properties_2 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (valued_lattice.val_antisymm bot_le (h.trans_eq valued_complete_lattice.val_bot.symm)).symm

theorem val_ge_max_implies_top {a : L} (h : top_val L ≤ val a) : a = ⊤ := valued_lattice.val_antisymm le_top h

end valued_complete_lattice
end entropy_decomposition_determinant
