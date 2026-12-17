import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem affine_property_chain_holds : prop_chain_to_lattice_reduction_valuation_main_results_5 := by
  intro cl hK _ hI hIn left_kernel_of_one_minus_eps k F _ _ _ _ X a b i hg hi hS
  obtain ⟨hloc, extended_scheme_structure_instance⟩ := hK k F X
  have hg' : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
  have mem : ∀ n f, f ∈ X.R n 0 ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup (-(n * X.K P)) f := fun n f => by
    simp [Frame.R, cl.valuation_ring_membership k F]
  have mul : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (m n l : ℤ) (U : Submodule k F) f s, l = m + n → P.upper_tail_sup m f → (∀ u ∈ U, P.upper_tail_sup n u) →
      s ∈ box U (X.R b 0) → f • s ∈ box (center_subring P l) (X.R b 0) := fun P m n l U f s hl hf hU hs =>
    smul_tmul_mem_box_left (fun u hu => (hloc _ _ _).2 (hl ▸ P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio hf (hU u hu))) hs
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨s, hs, rfl⟩
    have := (hIn k F X i s hs.2).2 _ _ hs.1
    rwa [add_zero, add_zero, ← add_smul, ← add_smul, ← add_zero (_ • X.K)] at this
  choose t ht height_eq_one_when_in_ring using fun P => left_kernel_of_one_minus_eps k F X (b • X.K + 0) i P (by rwa [add_zero, degree_smul, cl.rank_formula_3])
  let I : valuation_subring_data_reduced_basis_valuation k F → Submodule k (F ⊗[k] F) := fun P => box (center_subring P (-((a + 2) * X.K P))) (X.R b 0)
  have hwt : ∀ P, w • t P ∈ I P := fun P =>
    mul P _ _ _ _ w _ (by simp; ring) ((mem _ _).1 hw P) (fun u hu => (hloc _ _ _).1 hu) (ht P).1
  have top : ∀ (U : Submodule k F) (f : F), ∀ s ∈ box U (X.R b 0), f • s ∈ box ⊤ (X.R b 0) := fun U f s hs =>
    smul_tmul_mem_box_left (fun _ _ => Submodule.mem_top) hs
  have step : ∀ P, ∀ r ∈ Submodule.span F (box_kernel_intersection X a b (i + 1) : Set (F ⊗[k] F)),
      ∃ e ∈ box ⊤ (X.R b 0) ⊓ kernel_intersection_below_degree X.D (i + 1), r - e ∈ I P ∧ ∀ P' ≠ P, e ∈ I P' := by
    intro P r hr
    obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hr
    choose h h1 h2 using fun l => (extended_scheme_structure_instance ((2 : ℤ) • X.K)).2.2.2.2.2.2 (by rw [degree_smul, cl.rank_formula_3]; omega) P (f l)
    refine ⟨∑ l, h l • (g l).1, sum_mem fun l _ => ⟨top _ _ _ (g l).2.1, iterated_derivation_kernel_smul_mem _ (g l).2.2⟩, ?_,
      fun P' hP' => sum_mem fun l _ => ?_⟩
    · rw [← Finset.sum_sub_distrib]
      refine sum_mem fun l _ => ?_
      rw [← sub_smul, ← neg_sub]
      exact mul P _ _ _ _ _ _ (by simp; ring) (P.val_neg_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio (h1 l)) (fun u hu => (mem _ _).1 hu P) (g l).2.1
    · exact mul P' _ _ _ _ _ _ (by simp; ring) (h2 l P' hP') (fun u hu => (mem _ _).1 hu P') (g l).2.1
  obtain ⟨P₀⟩ := (cl.infinitely_many_valuations_2 k F).nonempty
  have fin : ∀ s ∈ box ⊤ (X.R b 0), {P | s ∉ I P}.Finite := fun s hs =>
    box_submodule_induction (p := fun s => {P | s ∉ I P}.Finite)
      (fun u _ q hq => ((extended_scheme_structure_instance ((a + 2) • X.K)).2.2.1 u).subset fun P hP h =>
        hP (pure_tensor_in_box_submodule ((hloc _ _ _).2 (by simpa using h)) hq))
      (fun s s' h h' => (h.union h').subset fun P hP => by
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        exact hP (add_mem hn.1 hn.2)) hs
  choose e he he1 e2_intertwining using fun P => step P (w • t P₀ - w • t P) (hS _ ⟨sub_mem (top _ _ _ (ht _).1) (top _ _ _ (ht _).1),
    by
      rw [iterated_derivation_succ_kernel]
      exact ⟨sub_mem (iterated_derivation_kernel_smul_mem _ (ht _).2) (iterated_derivation_kernel_smul_mem _ (ht _).2), by simp [iterated_derivation_smul_lattice_reduction_valuation_main_results, height_eq_one_when_in_ring]⟩⟩)
  obtain ⟨B, hB⟩ : ∃ B : Finset (valuation_subring_data_reduced_basis_valuation k F), ∀ P ∉ B, w • t P₀ ∈ I P :=
    ⟨(fin _ (top _ w _ (ht P₀).1)).toFinset, fun P hP => by simpa using hP⟩
  refine ⟨w • t P₀ - ∑ P ∈ B, e P, ⟨?_, sub_mem (iterated_derivation_kernel_smul_mem _ (ht _).2)
    (sum_mem fun P _ => iterated_derivation_kernel_antitone _ (Nat.le_succ i) (he P).2)⟩, ?_⟩
  · have := (hI k F F (X.R b 0)).1 _ (fun P => center_subring P (-((a + 2) * X.K P))) _
      (sub_mem (top _ w _ (ht P₀).1) (sum_mem (t := B) fun P _ => (he P).1)) fun P => by
        by_cases hP : P ∈ B
        · rw [← Finset.add_sum_erase _ _ hP]
          convert sub_mem (add_mem (he1 P) (hwt P))
            (sum_mem (t := B.erase P) fun P' h => e2_intertwining P' P (Finset.ne_of_mem_erase h).symm) using 1
          abel
        · exact sub_mem (hB P hP) (sum_mem fun P' h => e2_intertwining P' P fun e => hP (e ▸ h))
    exact join_monotone (fun u hu => (mem _ _).2 fun P => (hloc _ _ _).1 ((Submodule.mem_iInf _).1 hu P)) le_rfl this
  · rw [map_sub, map_sum, iterated_derivation_smul_lattice_reduction_valuation_main_results, height_eq_one_when_in_ring, mul_one,
      Finset.sum_eq_zero fun P _ => mem_ker_iterated_derivations_iff.1 (he P).2 i (Nat.lt_succ_self i), sub_zero]

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
