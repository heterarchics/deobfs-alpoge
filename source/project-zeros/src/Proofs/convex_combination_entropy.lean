module

public import Proofs.coupling_measure_metric
import Proofs.lub_distance_inequality
import Proofs.complete_metric_shift_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace filtration_data_field_galois_approximation
variable {L : Type*} [Lattice L] [shifted_valued_lattice L]
theorem L_is_katet_metric_space : katet_metric_space (filtration_data_field_galois_approximation L) := by
  refine { toCompleteSpace := iterative_join_energy.complete_space_of_sub, triangle_ineq_x := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := iterative_join_energy.exists_lub_with_distance_bound F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by have := hM H; linarith⟩
instance : katet_metric_space (filtration_data_field_galois_approximation L) := L_is_katet_metric_space

private theorem geodesic_point_characterization {F G M : filtration_data_field_galois_approximation L} {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2
      - τ * (1 - τ) * dist F G ^ 2) : M = katet_metric_space.convex_comb_preserved F G τ := by
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self] at h1 h2
  rw [dist_comm G F] at h2
  have d0 := dist_nonneg (x := F) (y := G)
  apply katet_metric_space.geodesic_uniqueness hτ
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hτ.1 d0) two_ne_zero).1 ?_
    linarith
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [hτ.2]) d0)
      two_ne_zero).1 ?_
    linarith

theorem convex_combination_is_lub (F G : filtration_data_field_galois_approximation L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => shifted_valued_lattice.shift (τ * s) F.pt ⊓ shifted_valued_lattice.shift (-(1 - τ) * s) G.pt)
    (katet_metric_space.convex_comb_preserved F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := iterative_join_energy.exists_lub_with_distance_bound F G h
  rwa [← geodesic_point_characterization h hM]
theorem convex_comb_linear_component (F G : filtration_data_field_galois_approximation L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (katet_metric_space.convex_comb_preserved F G τ).lub_value = (1 - τ) * F.lub_value + τ * G.lub_value := by
  set M := katet_metric_space.convex_comb_preserved F G τ
  have hF : dist M F = τ * dist F G := by rw [dist_comm]; exact katet_metric_space.geodesic_distance_property F G h
  have hG : dist M G = (1 - τ) * dist F G := katet_metric_space.geodesic_dist_to_endpoint F G h
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (M.lub_value - ((1 - τ) * F.lub_value + τ * G.lub_value)) := fun s => by
    have c := katet_metric_space.convex_combination_distance_bound_convex_geometry_busemann_2 F G (M.shift s) h
    rw [dist_shift_quadratic_expansion, dist_shift_quadratic_expansion, dist_shift_quadratic_expansion, dist_self, hF, hG] at c
    nlinarith
  have a := key 1
  have b := key (-1)
  linarith
theorem level_set_zero_is_nonempty {c : ℝ} (ne : ∃ F : filtration_data_field_galois_approximation L, F.lub_value = c) :
    katet_metric_space.closed_convex_nonempty {F : filtration_data_field_galois_approximation L | F.lub_value = c} := by
  refine ⟨isClosed_eq mean_map_continuous continuous_const, ?_, ne⟩
  intro F hF G hG t ht
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  rw [convex_comb_linear_component F G ht, hF, hG]
  ring
end filtration_data_field_galois_approximation

end entropy_decomposition_determinant
