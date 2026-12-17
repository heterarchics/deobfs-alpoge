module

public import Proofs.modular_lattice_metric

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant

namespace valued_lattice
variable {L : Type*} [Lattice L] [valued_lattice L]

theorem val_monotone_modular_lattice_metric_4 {a b : L} (h : a ≤ b) : val a ≤ val b := val_monotone_orthogonal_pair_lattice_steps_3 h

theorem formula_modular_lattice_metric (a b : L) : D1_lt_d a b = val a + val b - 2 * val (a ⊓ b) := by
  have := val_add_modular a b
  unfold D1_lt_d
  linarith

theorem nonneg_modular_lattice_metric (a b : L) : 0 ≤ D1_lt_d a b := dist_nonneg_modular_lattice_metric a b

theorem abs_val_diff_le (a b : L) : |val a - val b| ≤ D1_lt_d a b := abs_val_diff_le_dist_modular_lattice_metric_3 a b

theorem sup_inf_subadditive_modular_lattice_metric (a b c : L) : D1_lt_d (a ⊔ c) (b ⊔ c) + D1_lt_d (a ⊓ c) (b ⊓ c) ≤ D1_lt_d a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := val_add_modular (a ⊔ b) c
  have double_poly_map := val_add_modular (a ⊓ b) c
  have l1 := val_monotone_orthogonal_pair_lattice_steps_3 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have choice_q_H_pi_bound := val_monotone_orthogonal_pair_lattice_steps_3 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold D1_lt_d
  rw [e1, e2]
  linarith

theorem four_element_inequality (a b a' b' : L) :
    D1_lt_d (a ⊔ a') (b ⊔ b') + D1_lt_d (a ⊓ a') (b ⊓ b') ≤ D1_lt_d a b + D1_lt_d a' b' := by
  have h1 := sup_inf_subadditive_modular_lattice_metric a b a'
  have h2 := sup_inf_subadditive_modular_lattice_metric a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := edist_triangle_inequality (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := edist_triangle_inequality (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem abs_val_meet_diff_le (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ D1_lt_d a b := by
  rw [inf_comm u a, inf_comm u b]
  exact (abs_val_diff_le_dist_modular_lattice_metric_3 _ _).trans (dist_inf_le a b u)

theorem meet_sum_inequality (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := val_add_modular (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := val_monotone_orthogonal_pair_lattice_steps_3 (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem inf_val_difference_bound (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := val_add_modular (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := val_monotone_orthogonal_pair_lattice_steps_3 (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end valued_lattice

namespace valued_complete_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem val_nonpos_implies_bot_valued_lattice_interval_properties_3 {a : L} (h : val a ≤ 0) : a = ⊥ := nonpositive_implies_bot h

theorem val_ge_bound_implies_top {a : L} (h : lift_sum_formula L ≤ val a) : a = ⊤ := val_ge_diameter_eq_top h

end valued_complete_lattice
end entropy_decomposition_determinant
