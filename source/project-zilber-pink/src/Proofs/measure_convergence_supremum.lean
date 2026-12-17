module
public import Proofs.submodule_matrix_evaluation
public import Proofs.matrix_invertibility_evaluation

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace FullRankSubmoduleExpression
variable {R : Type} [CommRing R] {A : Type}

theorem exists_evaluator_for_matrix_sup {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (e : κ → FullRankSubmoduleExpression R A Unit)
    (B : FullRankSubmoduleExpression R A ρ) : ∃ E : FullRankSubmoduleExpression R A ρ, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit),
      E.eval U = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => (e i).eval U) ⊔ B.eval U := by
  classical
  suffices h : ∀ s : Finset κ, ∃ E : FullRankSubmoduleExpression R A ρ, ∀ (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (U : A → M.Sub Unit),
      E.eval U = (s.sup fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) ((e i).eval U)) ⊔ B.eval U from h Finset.univ
  exact fun s => Finset.induction_on s ⟨B, fun M U => by simp⟩ fun i s _ ⟨E, hE⟩ =>
    ⟨.map (Matrix.fromCols (Matrix.of fun j (_ : Unit) => v j i) 1) (is_unit_from_cols_identity _)
        (.sum_submodule (e i) E),
      fun M U => by
        rw [FullRankSubmoduleExpression.eval, FullRankSubmoduleExpression.eval, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, hE, Finset.sup_insert,
          ← sup_assoc]
        rfl⟩
end FullRankSubmoduleExpression

namespace ring_like_structure_on_relation
variable {T : ring_like_structure_on_relation} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem is_supremum_in_C.lift_ae_eq_implies_eq {s : Set (T.Sub ι)} (h : T.is_supremum_in_C s S) (h' : T.is_supremum_in_C s S') : S = S' :=
  le_antisymm (h'.2.2 S h.1 h.2.1) (h.2.2 S' h'.1 h'.2.1)

theorem rel_finite_for_pow_element (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) ≠ ∞ := by
  rw [← T.rel_sup_right_eq_submodule_relation_properties]
  exact relation_finite_on_levels (T.sup_power_mem φ S hS) (eval_of_le_member_in_le φ (T.o_in_C_unit ι))

theorem tendsto_measure_of_le {α : Type} {l : Filter α} {A : α → T.Sub ι} (hS : S ∈ T.C ι) (le : ∀ t, S ≤ A t) {φ : ℝ}
    (h : T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair l A fun _ => T.holds_for_small_eta φ S) : Tendsto (fun t => T.cross_rel (A t) φ) l (𝓝 (T.cross_rel S φ)) := by
  refine (ENNReal.tendsto_toReal (rel_finite_for_pow_element hS φ)).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)))).add h)
    (fun t => T.rel_mono_left_modular_lattice_metric_3 (le t) _) fun t => (T.rel_triangle_ineq _ (T.holds_for_small_eta φ S) _).trans ?_)
  rw [holds_for_small_eta, T.rel_sup_right_eq_submodule_relation_properties, add_comm]

theorem measure_convergence_integer_matrix_linear_combination {α : Type} {l : Filter α} (v : Matrix ι κ ℤ) {A : κ → α → T.Sub Unit} {B : κ → T.Sub Unit} {φ : ℝ}
    (h : ∀ i, T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair l (A i) fun _ => T.holds_for_small_eta φ (B i)) :
    T.todistance_structure_entropy_decomposition_determinant.witt_congruence_pair l (fun t => matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => A i t) fun _ => T.holds_for_small_eta φ (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v B) := by
  refine distance_structure_entropy_decomposition_determinant.witt_congruence_pair.converges_finset_sup (s := Finset.univ)
    (F := fun i t => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (A i t)) fun i _ => ?_
  refine (distance_structure_entropy_decomposition_determinant.witt_congruence_pair.rel_tendsto_zero_imp_converges (A := fun t => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (A i t))
    (B := fun _ => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (T.holds_for_small_eta φ (B i))) (h i) (.of_forall fun t =>
      (T.rel_map_both_sides _ _ _).le.trans (T.rel_antitone_right_submodule_relation_properties _ le_sup_left))).mono
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ?_)
  show matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (B i ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow Unit)) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v B ⊔ T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)
  rw [sub_pow_unit_eq_id, power_le_exp_ge_two φ (by simpa only [sub_pow_unit_eq_id] using (pow_in_class : T.o.pow Unit ∈ T.C Unit))]
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _).le.trans (sup_le_sup
    (Finset.le_sup (f := fun i => matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun j => v j i) (B i)) (Finset.mem_univ i)) ?_)
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.2 fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit.1 hx
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.2 fun k => (T.nat_poly_bound_growth_bound_predicates φ T.o).1.smul_mem (v k i) hw

theorem measure_pow_inf_sub_rel_diff (hS : S ∈ T.C ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.cross_rel (T.o.pow ι ⊓ S) φ = (T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι))).toReal - (T.rel S (T.o.pow ι)).toReal := by
  set O := T.o.pow ι
  have hP : T.nat_poly_bound_growth_bound_predicates φ O ≤ O := T.infl_bound_via φ hφ _ pow_in_class
  have hc : S ⊓ O ⊓ (S ⊓ T.nat_poly_bound_growth_bound_predicates φ O) = S ⊓ O ⊓ T.nat_poly_bound_growth_bound_predicates φ O := by simp only [inf_assoc, inf_left_comm, inf_left_idem]
  have split : T.rel S (T.nat_poly_bound_growth_bound_predicates φ O) = T.rel S O + T.rel (O ⊓ S) (T.nat_poly_bound_growth_bound_predicates φ O) := by
    rw [← T.rel_inf_eq_rel S (T.nat_poly_bound_growth_bound_predicates φ O), T.rel_add (inf_le_inf_left S hP) inf_le_left, T.rel_inf_eq_rel,
      inf_comm O S, T.rel_meet_congr hc]
  rw [cross_rel, split, ENNReal.toReal_add (rel_ne_infinity_submodule_lattice_lift hS) (rel_finite_for_pow_element ((T.C ι).inf_mem pow_in_class hS) φ)]
  ring
end ring_like_structure_on_relation

end entropy_decomposition_determinant
