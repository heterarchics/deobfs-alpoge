import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem opaque_prop_chain_nine_result : prop_hypothesis_chain_nine := by
  intro cl instance_schmidt_bass_valuation_theory_3 co lo nat_literal_bound rc reindex_multiset_element scaled_reduction L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have shift_deriv := fun i => (reindex_multiset_element L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have adjusted_quadratic_form : ∀ j i, M.minimal_bound_implies_main X n i (q j) ≤ 1 := fun j => (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg hn (hq j) 1).1 ((orthonormal_basis_norm_bound hon).1 j).le
  have of_target : ∀ x ∈ D, ∀ h, (∀ i, M.minimal_bound_implies_main X n i h ≤ 1) → (∀ y ∉ D, y.upper_tail_sup (-(n * X.K y)) h) → ∀ j,
      witt_congruence_pair b.1 (dual_coefficient_map X n (reduced_coordinate M x) x j (twisted_derivation_apply_lattice_reduction_core X n a h))
        (lifted_polynomial_evaluation S n (reduction_map_lattice_reduction_core M) (M.sp x) j (indexed_twisted_derivation S n (lifted_derivation_action_lattice_reduction_core_3 M a) (M.scaled_reduction X n h))) := fun x hx h frame_derivative_formula hr j => by
    rw [← show M.scaled_reduction X n (twisted_derivation_apply_lattice_reduction_core X n a h) = _ from funext fun i => (shift_deriv i h (frame_derivative_formula i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (shift_deriv _ h (frame_derivative_formula _)).1 (fun y hy e => ?_) j
    have h_approx_growth : y ∉ D := fun h_approx_growth => hy (hI.marks.1 h_approx_growth hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.valuation_uniformizer_val cl.h_val_surjective)).2.1 (hI.norm_bound_term.2 y h_approx_growth) h).2 n (hr y h_approx_growth)
  have evaluation_norm_bound := fun x hx j => of_target x hx (q j) (adjusted_quadratic_form j) fun y _ => by simpa using (frame_R_characterization cl).1 (hq j) y
  have tail := fun j i => norm_finset_sum_le_one_and_val_sum hM (n := n) (i := i) D fun x hx => norm_finset_sum_le_one_and_val_sum hM (Finset.range N) fun l _ =>
    norm_smul_le_one_and_val_eq hM (evaluation_norm_bound x hx j (neg_index_shift l)) ((he x hx).2 l i)
  have sigma_fst_is_nat_fn : ∀ j j', ∃ l : L, witt_congruence_pair b.1 (m j j') l := fun j j' => by
    refine ((nat_literal_bound L Ω F t ht hg X b S M hM).1 _).1 (((orthonormal_basis_norm_bound hon).2 (m j) j').trans ?_)
    rw [frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (norm_sub_le_one_and_val_sub hM (shift_deriv i _ (adjusted_quadratic_form j i)).1 (tail j i).1).1
  choose m' hm' using sigma_fst_is_nat_fn
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (valuation_finset_sum_lattice_reduction_core _ fun j _ => hm' j j).add (valuation_finset_sum_lattice_reduction_core _ fun x hx => valuation_finset_sum_lattice_reduction_core _ fun j _ =>
      (of_target x hx _ ((he x hx).2 j) (fun y hy => ?_) _).sub_2
        (((scaled_reduction L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (valuation_map_integer _)))
    have kernel_nonzero : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne kernel_nonzero] using (frame_R_characterization cl).1 ((he x hx).1 j).1 y
  · have hd := norm_finset_sum_le_one_and_val_sum hM (n := n) (i := i) Finset.univ fun l _ => norm_smul_le_one_and_val_eq hM (hm' j l) (adjusted_quadratic_form l i)
    have := (norm_add_le_one_and_val_add hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (shift_deriv i _ (adjusted_quadratic_form j i)).2] at this
    simpa [Finset.sum_apply] using this

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
