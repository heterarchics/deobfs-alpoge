import Proofs.local_height_subadditivity_2

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
open entropy_decomposition_determinant

namespace local_height_upper_bound

theorem rel_additive_decomposition {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X) (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.rel_sup_right_eq_submodule_relation_properties X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W), T.rel_sup_right_eq_submodule_relation_properties Y W,
    sup_comm X W, T.rel_sup_of_le_right (le_sup_right : W ≤ Y ⊔ W) X]

end local_height_upper_bound

theorem rel_decomposition_corollary : local_height_upper_bound := by
  intro A ℓ a U U' ha
  have hY : A.B.conjugate_tau ℓ (U ⊓ U') ≤ A.B.conjugate_tau ℓ U := (A.B.conjugate_tau ℓ).mono inf_le_left
  have hY' : A.B.conjugate_tau ℓ (U ⊓ U') ≤ A.B.conjugate_tau ℓ U' := (A.B.conjugate_tau ℓ).mono inf_le_right
  have split := local_height_upper_bound.rel_additive_decomposition hY (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.filter_add_step ℓ).T.o)
  rw [A.B.tate_bound ℓ a U ha, A.B.tate_bound ℓ a _ ha] at split
  have finite : (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U)
      (A.B.conjugate_tau ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.filter_add_step ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (mul_nonneg nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _))] at real
  calc A.B.submodule_rel_value ℓ a U U'
      ≤ ((A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ U)
          (A.B.conjugate_tau ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.filter_add_step ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.filter_add_step ℓ).T.rel_antitone_right_submodule_relation_properties _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * valued_lattice.rel U U' := by
        rw [valued_lattice.rel, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, mul_sub]
        linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.strict_complete_distance
