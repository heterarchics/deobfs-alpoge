module

public import Proofs.matrix_eval_decomposition
public import Proofs.matrix_unit_expression

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace FullRankSubmoduleExpression
variable {R : Type} [CommRing R] {A : Type}

theorem exists_eval_join_bound {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → FullRankSubmoduleExpression R A Unit)
    (B : FullRankSubmoduleExpression R A ρ) : ∃ E : FullRankSubmoduleExpression R A ρ, ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (U : A → M.Sub Unit),
      E.eval U = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  unfold matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨B, fun M U => by simp⟩
  | insert i s _ ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨((e i).Sub_sum E).map (fromCols (of fun j _ => v j i) 1) (is_unit_from_cols_identity _), fun M U => ?_⟩
    simp only [FullRankSubmoduleExpression.eval]
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, hE, Finset.sup_insert, sup_assoc]
    rfl
end FullRankSubmoduleExpression

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem is_supremum_in_C.unique_2 {s : Set (T.Sub ι)} (h : T.is_supremum_in_C s S) (h' : T.is_supremum_in_C s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem relation_finite_under_power (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.power_sum_product_bound φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_right]
  exact rel_finite_on_level_set (shift_maps_into_level_set φ hS) (eval_of_le_member_in_le φ (T.T_o_in_C_unit ι))

theorem tendsto_shift_lift_convexity {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair l A fun _ => T.shift_join φ S) : Tendsto (fun t => T.cross_rel (A t) φ) l (𝓝 (T.cross_rel S φ)) := by
  refine (ENNReal.tendsto_toReal (relation_finite_under_power hS φ)).comp ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Tendsto.add_const (T.rel S (T.power_sum_product_bound φ (T.o.pow ι))) h) (fun t => T.rel_mono_left_modular_lattice_metric_2 (le t) _)
    fun t => (T.rel_triangle_inequality_modular_lattice_metric_3 _ (T.shift_join φ S) _).trans_eq ?_
  rw [shift_join, T.rel_sup_right]

theorem matrix_linear_comb_tendsto {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair l (A i) fun _ => T.shift_join φ (B i)) :
    T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair l (fun t => matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v fun i => A i t) fun _ => T.shift_join φ (matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v B) := by
  refine distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_finset_sup fun i hi => .rel_tendsto_zero_of_domination (h i) (.of_forall fun t => ?_)
  refine le_trans (T.rel_antimono_right _ ?_) (T.rel_le_of_monotone_val_preserving (of fun j _ => v j i) _ _)
  rw [shift_join, matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2, ← shift_map_shift_lift_convexity φ _ pow_in_class]
  exact sup_le_sup (Finset.le_sup (f := fun i => matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun j => v j i) (B i)) hi)
    ((shift_le_iff φ (T.map_preserves _ _ pow_in_class) pow_in_class).2 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le _ _))

theorem artin_hasse_coeff_meet_difference (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.cross_rel (T.o.pow ι ⊓ S) φ = (T.rel S (T.power_sum_product_bound φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  have le : T.power_sum_product_bound φ (T.o.pow ι) ≤ T.o.pow ι := T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 φ hφ _ pow_in_class
  have e := T.rel_add (inf_le_inf_left S le) (inf_le_left : S ⊓ T.o.pow ι ≤ S)
  have e' : T.rel (S ⊓ T.o.pow ι) (S ⊓ T.power_sum_product_bound φ (T.o.pow ι)) = T.rel (T.o.pow ι ⊓ S) (T.power_sum_product_bound φ (T.o.pow ι)) := by
    rw [inf_comm S (T.o.pow ι)]
    exact T.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_assoc _ S S, inf_idem])
  rw [T.rel_inf_eq_rel, T.rel_inf_eq_rel, e'] at e
  rw [e, ENNReal.toReal_add (rel_c_pow_finite hS) (relation_finite_under_power ((T.C ι).inf_mem pow_in_class hS) φ), add_sub_cancel_left,
    cross_rel]
end ring_like_structure_on_relation

end entropy_decomposition_determinant
