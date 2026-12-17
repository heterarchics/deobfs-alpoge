module

public import Proofs.coupling_measure_metric_space
import Proofs.least_upper_bound_distance
import Proofs.join_energy_complete_space

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_of_boxes
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
theorem gram_det_le_product_of_norms : katet_metric_space (chain_of_boxes L) where
  toCompleteSpace := iterative_join_energy.complete_space_instance_iterative_join_energy
  triangle_ineq_x F G := by
    obtain ⟨M, -, cn⟩ := iterative_join_energy.main_existence_and_distance_bound F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : katet_metric_space (chain_of_boxes L) := gram_det_le_product_of_norms
theorem inter_is_lub_of_shifts (F G : chain_of_boxes L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => shifted_valued_lattice.shift (τ * s) F.pt ⊓ shifted_valued_lattice.shift (-(1 - τ) * s) G.pt)
    (katet_metric_space.holds_commutation_under_algebra_map F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := iterative_join_energy.main_existence_and_distance_bound F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← katet_metric_space.geodesic_uniqueness h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem interpolation_weight_formula (F G : chain_of_boxes L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (katet_metric_space.holds_commutation_under_algebra_map F G τ).atom_2 = (1 - τ) * F.atom_2 + τ * G.atom_2 := by
  by_contra ne
  set M := katet_metric_space.holds_commutation_under_algebra_map F G τ
  set e := (1 - τ) * F.atom_2 + τ * G.atom_2 - M.atom_2 with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 F G (F.shift s) h
    rw [dist_shift_formula, dist_shift_formula, dist_shift_formula, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem level_set_is_closed {c : ℝ} (ne : ∃ F : chain_of_boxes L, F.atom_2 = c) : katet_metric_space.closed_convex_nonempty {F : chain_of_boxes L | F.atom_2 = c} where
  closed := isClosed_eq continuous_coupling_measure_entropy continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [interpolation_weight_formula F G h, hF, hG]; ring
  ne := ne
end chain_of_boxes

end entropy_decomposition_determinant
