import Proofs.adelic_height_polynomial
import Proofs.valuation_matrix_det

open Matrix

namespace ideal_saturation_main_theorems.K

theorem valid_configuration_alias : modular_action_structure := by
  intro L ι σ Λ _ _ _ _ _ v nonarchimedean_valuation_sum_bound
  refine ⟨fun k S h => ⟨fun u => ⟨(iSup_congr fun I => congrArg v (valuation_matrix_bounds.dehomogenization k S I)).trans (valuation_matrix_bounds.sup_valuation_eq_power nonarchimedean_valuation_sum_bound u.1 u.2 fun J : σ → ι => (S.submatrix J id).det), valuation_matrix_bounds.inverse_le_X nonarchimedean_valuation_sum_bound u.1 u.2,
    fun m x => valuation_matrix_bounds.sup_valuation_eq_power nonarchimedean_valuation_sum_bound u.1 u.2 x⟩, ?_, fun l => ?_, fun f z => ?_⟩, fun F κ n g b m => ?_⟩
  · refine Eq.trans (iSup_congr fun I => ?_) (Real.iSup_mul_of_nonneg (v.nonneg h.det) fun I : σ → ι => v (S.submatrix I id).det).symm
    rw [← map_mul, ← det_mul]
    rfl
  · obtain ⟨I, e⟩ := valuation_matrix_bounds.det_update_col_def l
    exact (v.pos e).trans_le (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) I)
  · exact (Real.iSup_le (valuation_matrix_bounds.only z) (v.nonneg _)).antisymm (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) f)
  · obtain ⟨c, ⟨o, k, e, nat_index_eq, pair_two_eq_add⟩, z⟩ := valuation_matrix_bounds.triangular_map (F := F) (κ := κ) nonarchimedean_valuation_sum_bound n Finset.univ (fun i _ _ _ => Finset.mem_univ i) g (fun i j => ⟨m i j, b i j⟩)
      fun _ j u => (u (Finset.mem_univ j)).elim
    exact ⟨k, c, e, pair_two_eq_add, fun i j => (nat_index_eq i j).2, fun i j => (o i j).2, fun i j => ⟨(nat_index_eq i j).1, (o i j).1, z i j⟩⟩

end ideal_saturation_main_theorems.K
