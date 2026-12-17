import Proofs.pushforward_finsupp
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem hypothesis_chain_b_proposition_lattice_reduction_core : prop_hypothesis_chain_four := by
  intro convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 nat_literal_bound L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn r q hq hon
  have int_to_mv_polynomial_map : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have adjusted_quadratic_form : ∀ j i, M.minimal_bound_implies_main X n i (q j) ≤ 1 := fun j =>
    (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg (by omega) (int_to_mv_polynomial_map j) 1).1 ((orthonormal_basis_norm_bound hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, witt_congruence_pair b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    norm_finset_sum_le_one_and_val_sum hM (n := n) (i := i) Finset.univ fun j _ => norm_smul_le_one_and_val_eq hM (h j) (adjusted_quadratic_form j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (valuation_map_algebra_map (b := b) (l j)).unique_2 ?_
    rw [witt_congruence_pair, map_zero, sub_zero]
    refine ((orthonormal_basis_norm_bound hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (int_to_mv_polynomial_map l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => valuation_map_algebra_map _) i
    exact (hM.extend_valuation_zero i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [push_zero] using ((instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (int_to_mv_polynomial_map j) (adjusted_quadratic_form j)
  · obtain ⟨s, hs, h1, rfl⟩ := convolution_shift_identity_witt_vector_measure.surjective_cover L Ω F t ht hg X b S M hM hB n hn y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((nat_literal_bound L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_basis_norm_bound hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
