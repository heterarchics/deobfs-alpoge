module

public import Proofs.weighted_log_product

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space spectral_character_approximation.arithmetic_geometry_heights

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

theorem double_sum_reindexing_coprime_edge_log_sum_bounds (M : ℕ) (f : ℕ → Fin k → ℝ) :
    ∑ c : Fin k, ∑ n : Fin M, f n (F.fin_cyclic_shift c n) = ∑ w, ∑ n : Fin M, f n w :=
  calc ∑ c : Fin k, ∑ n : Fin M, f n (F.fin_cyclic_shift c n) = ∑ n : Fin M, ∑ c : Fin k, f n (F.fin_cyclic_shift c n) :=
        Finset.sum_comm
    _ = ∑ n : Fin M, ∑ w, f n w := Finset.sum_congr rfl fun n _ => sum_invariance_under_reindexing_coprime_edge_log_sum_bounds F (fun w => f n w) n
    _ = ∑ w, ∑ n : Fin M, f n w := Finset.sum_comm

theorem graph_energy_expansion (a : ℕ) :
    ∑ w, ∑ n : Fin (k * (2 * F.pair_relation_def)), auxiliary_weighted_sum F a n w =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.pair_relation_def)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n)) +
        (∑ w, F.fiber_weighted_sum w) * (∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n)) -
        ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n := by
  have e : ∑ w, ∑ n : Fin (k * (2 * F.pair_relation_def)), auxiliary_weighted_sum F a n w =
      ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)),
          ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * Real.log a +
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)),
          (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * F.fiber_weighted_sum w -
        ∑ w : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)), ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            F.f_i v n := by
    simp only [auxiliary_weighted_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ _w : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)),
      ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * Real.log a =
      k * (Real.log a * ∑ n : Fin (k * (2 * F.pair_relation_def)),
        ((2 * (n : ℕ) + 1 - (n : ℕ) / k : ℕ) : ℝ) * F.E.density_x (k * (2 * F.pair_relation_def) - n)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  have h2 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)),
      (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) * F.fiber_weighted_sum w =
      (∑ w, F.fiber_weighted_sum w) * ∑ n : Fin (k * (2 * F.pair_relation_def)), (((n : ℕ) : ℝ) / k - 1) * F.E.density_x (k * (2 * F.pair_relation_def) - n) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun n _ => by ring
  have h3 : ∑ w : Fin k, ∑ n : Fin (k * (2 * F.pair_relation_def)), ∑ v ∈ Finset.univ.erase w,
      (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
        F.f_i v n =
      ∑ v, (∑ w ∈ Finset.univ.erase v, (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| +
          1 / |((F.node w - F.node v : ℤ) : ℝ)|)) * ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n := by
    calc _ = ∑ w : Fin k, ∑ v ∈ Finset.univ.erase w,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Fin k, ∑ w ∈ Finset.univ.erase v,
          (Real.log a + Real.log |((F.node w - F.node v : ℤ) : ℝ)| + 1 / |((F.node w - F.node v : ℤ) : ℝ)|) *
            ∑ n : Fin (k * (2 * F.pair_relation_def)), F.f_i v n :=
          Finset.sum_comm' fun w v => by simp [Finset.mem_erase, ne_comm]
      _ = _ := Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  rw [e, h1, h2, h3]

end spectral_character_approximation.arithmetic_geometry_heights.coprime_edge_log_sum_bounds
