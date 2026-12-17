import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem hypothesis_chain_b_holds : implication_prop_f_g_to_h := by
  intro grothendieck_group K L Ω F _ _ _ _ _ _ t ht X b S M hP s W U hs hW hU h
  have hM := K.fill L Ω F t ht X b S M hP
  obtain ⟨r, e, he, hon⟩ := hM.dim s W hs hW
  have em : ∀ j, e j ∈ W := fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩
  have block_index_injection : ∀ j i, M.v i (e j * s i) ≤ 1 := fun j i =>
    (Finset.le_sup (f := fun i => M.v i (e j * s i)) (Finset.mem_univ i)).trans ((orthonormal_basis_norm_bound hon).1 j).le
  have comb : ∀ (l : Fin r → L) i, M.v i ((∑ j, algebraMap L Ω (l j) • e j) * s i) ≤ 1 ∧
      M.red i ((∑ j, algebraMap L Ω (l j) • e j) * s i) = (∑ j, l j • fun i => M.red i (e j * s i)) i := fun l i => by
    have a := fun j => valuation_smul_module hM (valuation_map_algebra_map (l j)) (block_index_injection j i)
    simpa only [Finset.sum_mul, smul_mul_assoc, Finset.sum_apply, Pi.smul_apply, fun j => (a j).2] using
      (hM.tocompatible_valuation_axioms.red_sum_integral Finset.univ _ fun j _ => (a j).1).symm
  have li : LinearIndependent L fun j i => M.red i (e j * s i) := Fintype.linearIndependent_iff.2 fun l hl j => by
    refine (valuation_map_algebra_map (b := b) (l j)).unique_2 ?_
    rw [witt_congruence_pair, map_zero, sub_zero]
    refine ((orthonormal_basis_norm_bound hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ((Finset.sup_lt_iff (by simp)).2 fun i _ => ?_)
    exact (hM.extend_valuation_zero i _ (comb l i).1).1 ((comb l i).2.trans (congrFun hl i))
  have le : Submodule.span L (Set.range fun j i => M.red i (e j * s i)) ≤ U :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h _ (em j) (block_index_injection j))
  have e1 : finrank Ω (Submodule.span Ω (Set.range e)) ≤ _ :=
    (finrank_range_le_card e).trans (finrank_span_eq_card li).ge
  rw [he] at e1
  refine ⟨e1.trans (Submodule.finrank_mono le), fun h' y hy => ?_⟩
  obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1
    ((Submodule.eq_of_le_of_finrank_le le (h'.trans e1)).ge hy)
  exact ⟨_, W.sum_mem fun j _ => W.smul_mem _ (em j), comb l⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
