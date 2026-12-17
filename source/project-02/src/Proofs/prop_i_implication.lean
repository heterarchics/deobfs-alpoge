import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2
import Proofs.good_set_properties

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

open all_theorem in
theorem prop_i_implication_main : prop_i_implication_chain_six_hypotheses := by
  intro grothendieck_group K nm cn wr property_N L Ω F _ _ _ _ _ _ t ht hg C n hn r e li he
  have m := grothendieck_group.combined_axioms.mean L Ω t ht
  have le : ∀ f : F, generic_valuation_property fun b : ring_hom_data L t => ∀ w, valuation_subring_condition_Frame b.1 w C.X.x → w f ≤ 1 := fun f =>
    (eq_or_ne f 0).elim (fun h => ⟨1, one_ne_zero, by simp [h]⟩) fun h =>
      mono (property_N L Ω F t ht hg C f h) fun b hb w hw => (hb w hw).le
  have inv := Matrix.nonsing_inv_mul _ (wr Ω F C.X r e li).isUnit
  generalize (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))⁻¹ = A at inv
  refine mono (m.both _ _ (nm L Ω F t ht hg C).2.2 (m.both _ _ (all m Finset.univ _ fun j _ => le (e j))
    (all m Finset.univ _ fun x : Fin r × Fin r => fun _ => le (A x.1 x.2)))) fun b ⟨⟨S, M, hM, hG⟩, h1, h2⟩ a => ?_
  have := S.pos
  rw [derivation_interpolation_data.ν, (cn L Ω F t ht C.X b S M hM.pre n hn _ (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (he j))).2, 
    ← Finset.sup_const (Finset.univ_nonempty (α := S.ι)) (Finset.univ.sup fun j => b.1 (a j))]
  refine Finset.sup_congr rfl fun i _ => ?_
  have injective_power_product_identity := (K.valuation_implication L Ω F t ht C.X b).1
  have d1 : ∀ f, M.v i (C.X.D f) ≤ M.v i f := by simpa [C.X.hD] using (injective_power_product_identity _ _ (hG i)).2
  obtain ⟨z0, d2⟩ := injective_power_product_identity _ _ (K.vertex L Ω F t ht C.X b S M hM.pre i).2.1
  have d3 : M.v i (C.X.D (M.z i)) = 1 := ((d1 _).trans (hM.frame i).1).antisymm (by
    simpa [C.X.hD, (hG i).unit_determinant, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero (M.v i)).2 z0))] using d2 C.X.x)
  rw [reduction_problem_data.minimal_bound_implies_main, map_div₀, map_zpow₀, d3, one_zpow, div_one]
  refine le_antisymm ((M.v i).map_sum_le fun j hj => ?_) (Finset.sup_le fun j _ => ?_)
  · rw [(hG i).val_smul_eq_b_mul]
    exact (mul_le_of_le_one_right' (h1 j hj _ (hG i))).trans (Finset.le_sup (f := fun j => b.1 (a j)) hj)
  · have two_le_W3_two_pow_2 : ∀ l : ℕ, M.v i (∑ j, C.X.D^[l] (e j) * algebraMap Ω F (a j)) ≤ M.v i (∑ j, a j • e j) := fun l => by
      induction l with
      | zero => simp [Algebra.smul_def, mul_comm]
      | succ l ih => simpa [Function.iterate_succ_apply', mul_comm, -Function.iterate_succ] using (d1 _).trans ih
    have e1 := congrFun (Matrix.mulVec_mulVec (fun j => algebraMap Ω F (a j)) A
      (Matrix.of fun i j : Fin r => C.X.D^[i] (e j))) j
    rw [inv, Matrix.one_mulVec] at e1
    rw [← hM.ext i, ← e1, Matrix.mulVec, dotProduct]
    refine (M.v i).map_sum_le fun l _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' (h2 (j, l) (Finset.mem_univ _) _ (hG i))).trans (two_le_W3_two_pow_2 l)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
