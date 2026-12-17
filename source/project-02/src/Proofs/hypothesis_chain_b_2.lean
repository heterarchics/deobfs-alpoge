import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem hypothesis_chain_b_theorem : prop_hypothesis_chain_four := by
  intro hC hP hI hG hA hO hK L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have conditional_select := hP L Ω b hb
  obtain ⟨i₀⟩ := S.pos
  have g : ∀ i, valuation_subring_condition_Frame b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => ((k.val_ev_dominated_by_const i f).1 (g i)).1
  obtain ⟨d, e, hs, on⟩ := hO L Ω F b hb f S.ι V.v i₀ (hC.derivation_negativity_degree Ω F f ((hI L Ω F b hb _ f).2 (g i₀)).2.2.1).1 hf
  have nm : ∀ p : Fin d → Polynomial Ω, sup_valuation_family V.v (∑ j, aeval f (p j) * e j) = Finset.univ.sup fun j => gauss_valuation_poly b (p j) :=
    fun p => by
      have := on fun j => aeval (AdjoinSimple.gen Ω f) (p j)
      simpa only [Algebra.smul_def, Valuation.comap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen,
        (gp i₀).1] using this
  have le : ∀ (p : Fin d → Polynomial Ω) j, gauss_valuation_poly b (p j) ≤ sup_valuation_family V.v (∑ j, aeval f (p j) * e j) := fun p j =>
    nm p ▸ Finset.le_sup (f := fun j => gauss_valuation_poly b (p j)) (Finset.mem_univ j)
  have e1 : ∀ i j, V.v i (e j) ≤ 1 := fun i j => by
    have := on (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    refine (valuation_le_max_valuation_valuation_residue_field_approximation _ _ i).trans (this.trans_le (Finset.sup_le fun l _ => ?_))
    split_ifs <;> simp
  have co : ∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), gauss_valuation_poly b q = 1 ∧
      ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, gauss_valuation_poly b (p k j) ≤ sup_valuation_family V.v (a k) := fun J _ a => by
    choose r hr using fun k => (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := a k)))
    obtain ⟨p, q, q_bracket_bound, h⟩ := (gp i₀).2.2 (J × Fin d) fun x => r x.1 x.2
    refine ⟨fun k j => p (k, j), q, q_bracket_bound, fun k => ⟨?_, fun j => ?_⟩⟩
    · rw [← hr k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← (h (k, j)).2, Algebra.smul_def, ← mul_assoc, mul_comm (aeval f q)]; rfl
    · rw [← hr k, on, ← (h (k, j)).1]
      exact Finset.le_sup (f := fun j => V.v i₀ (r k j)) (Finset.mem_univ j)
  have reindex_multiset_element : ∀ (p : Fin d → Polynomial Ω) (p' : Fin d → Polynomial L), (∀ j, reduction_data_structure_perturbed_var_map_bounds b (p j) (p' j)) → ∀ i,
      V.red i (∑ j, aeval f (p j) * e j) = ∑ j, aeval (V.red i f) (p' j) * V.red i (e j) ∧
        V.v i (∑ j, aeval f (p j) * e j) ≤ 1 := fun p p' h i => by
    have h1 : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => ((gp i).1 _).trans_le (conditional_select.size _ _ (h j)).1
    have := hV.red_sum_integral Finset.univ _ fun j _ => hV.val_mul_le_one (h1 j) (e1 i j)
    exact ⟨this.1.trans (Finset.sum_congr rfl fun j _ => by
      rw [hV.cast_zmod_mul _ _ _ (h1 j) (e1 i j), k.poly i f _ _ (f1 i) (h j)]), this.2⟩
  refine ⟨d, e, e1, fun p h => funext fun j => (conditional_select.zero _).1 ?_, co, fun p h => funext fun j => ?_, fun u => ?_⟩
  · exact nonpos_iff_eq_zero.1 ((le p j).trans (max_valuation_le_iff_all_le.2 fun i => by simp [h]))
  · have := reindex_multiset_element _ p fun j => conditional_select.lift (p j)
    exact (conditional_select.size _ _ (conditional_select.lift (p j))).2.2 ((le (fun j => (p j).map (algebraMap L Ω)) j).trans_lt
      ((max_valuation_lt_iff_all_lt zero_lt_one).2 fun i => (hV.extend_valuation_zero _ _ (this i).2).1 ((this i).1.trans (h i))))
  · choose c c1 c2 using fun i => hV.reduced_surjective i (u i)
    obtain ⟨a, ha⟩ := hA L Ω F b hb S.ι V.v hV.inj k.h_derivation_prop c 1 zero_lt_one
    have a1 : ∀ i, V.v i a ≤ 1 := fun i => by simpa using hV.v_add_le_one (ha i).le (c1 i)
    obtain ⟨p, q, q_bracket_bound, h⟩ := co Unit fun _ => a
    choose p' hp using fun j => conditional_select.red _ (((h ()).2 j).trans (max_valuation_le_iff_all_le.2 a1))
    obtain ⟨q', hq⟩ := conditional_select.red q q_bracket_bound.le
    refine ⟨p', q', fun h0 => ((conditional_select.size _ _ hq).2.1 h0).ne q_bracket_bound, fun i => ?_⟩
    rw [← (reindex_multiset_element _ p' hp i).1, ← (h ()).1, hV.cast_zmod_mul _ _ _ (((gp i).1 q).trans q_bracket_bound).le (a1 i), k.poly i f _ _ (f1 i) hq,
      (hV.cast_zmod_eq_iff_dvd (a1 i) (c1 i)).2 (ha i), c2]

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
