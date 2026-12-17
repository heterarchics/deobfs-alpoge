import Proofs.valuation_subspace_map
import Proofs.pushforward_finsupp
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical NNReal

theorem implies_prop_chain : prop_hypothesis_chain_thirteen := by
  intro cl convolution_shift_identity_witt_vector_measure instance_schmidt_bass_valuation_theory_3 co lo prod_connection_maps kl nat_literal_bound rc reindex_multiset_element scaled_reduction interleave_sequences_arithmetical_definability L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a₀ hd ha₀
  obtain ⟨θ, hθ⟩ := kl Ω F X
  obtain ⟨-, -, -, -, -, -, par, -, -, mk⟩ := nat_literal_bound L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, -⟩ := mk ∅
  obtain ⟨a, N, hI⟩ := interleave_sequences_arithmetical_definability L Ω F t ht hg X b S M hM d D hd hD
  have le := fun i => hM.shift_deriv i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have of_target : ∀ q ∈ X.R 2 0, frame_sup_norm_reduced_basis_valuation X 2 b.1 q ≤ 1 → witt_congruence_pair b.1 (frame_deriv_sum X a₀ q) (∑ x ∈ D, (M.sp x).2.basis_enum
      (reduction_map_lattice_reduction_core M (M.sp x)) (-1) (M.scaled_reduction X 2 q _ / (S.X _).D (reduction_map_lattice_reduction_core M (M.sp x)) ^ (2 : ℤ) * M.red _ (a (reduced_coordinate M x)))) := by
    intro q hq h1
    rw [hθ d a₀ ha₀ ⟨q, hq⟩, ← hθ d a hI.lift, prod_connection_maps Ω F X d a D _ N hI.lift hI.norm_bound_term q hq]
    refine valuation_finset_sum_lattice_reduction_core _ fun x hx => ?_
    obtain ⟨-, c2, matrix_divisibility_implies_subspace_preservation, -, shifted_cl_index, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
    have frame_derivative_formula := (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg (by omega) hq 1).1 h1 (M.sp x).1
    have v1 := (par (M.sp x) 2 q).1.trans_le frame_derivative_formula
    rw [← (par _ 2 q).2 frame_derivative_formula, ← hM.cast_zmod_mul _ _ _ v1 ((le _ _).trans matrix_divisibility_implies_subspace_preservation.le), c2, ← zpow_ofNat]
    refine shifted_cl_index _ (hM.tocompatible_valuation_axioms.val_mul_le_one v1 ((le _ _).trans matrix_divisibility_implies_subspace_preservation.le)) (fun y hy e => ?_) _
    have r1 := ((co Ω F X y _ ((convolution_shift_identity_witt_vector_measure.coord L Ω F t ht X b S M hM.pre (M.sp x)).1 y (Or.inl e)).2).2.2.2.2.2.2.2.2.1
      2 0 q).1 (by simpa using (frame_R_characterization cl).1 hq y)
    have r2 := (((lo Ω F X d a hI.lift).2 y _ (y.valuation_uniformizer_val cl.h_val_surjective)).2.1
      (hI.norm_bound_term.2 y fun h => hy (hD.1 h hx e)) (reduced_coordinate M x)).1
      (y.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation ((hM.par _).1.1 y (Or.inl e)) (y.zero_algebraMap cl.trivial_on_base _))
    simpa using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio r1 r2
  intro q hq
  refine ⟨?_, fun hf hS h1 => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.minimal_bound_implies_main X 2 i q
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
    have e : frame_sup_norm_reduced_basis_valuation X 2 b.1 q = b.1 c := by rw [(instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.1 2 (by omega) q hq, hi, ← hc]; rfl
    by_cases c0 : c = 0
    · obtain rfl : q = 0 := by simpa [c0, (convolution_shift_identity_witt_vector_measure.vertex L Ω F t ht X b S M hM.pre i).2.2] using hc
      rw [show frame_deriv_sum X a₀ 0 = _ from hθ d a₀ ha₀ 0]
      simp
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := (of_target _ (Submodule.smul_mem _ c⁻¹ hq) ((frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg (by omega) (Submodule.smul_mem _ _ hq) 1).2
      fun i => by
        rw [norm_smul_eq_mul hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
        exact (frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg (by omega) hq _).1 e.le i)).le
    have e2 := hθ d a₀ ha₀ (c⁻¹ • ⟨q, hq⟩)
    rw [Submodule.coe_smul, map_smul, ← hθ d a₀ ha₀, smul_eq_mul] at e2
    rwa [e2, map_mul, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← e] at this
  · have sp := (scaled_reduction L Ω F t ht hg X b S M hM d a D N hI hf).1
    have sec := (((convolution_shift_identity_witt_vector_measure.skel L S).2.2.2.2.2.1 2 0 _ (by simp)).1 (push_zero M ▸
      ((instance_schmidt_bass_valuation_theory_3 L Ω F t ht hg X b S M hM).2.2.2.2 2 0 (by simp)).1 q hq ((frame_sup_bound hM instance_schmidt_bass_valuation_theory_3 ht hg (by omega) hq 1).1 h1))).1
    choose T T1 iterated_tower_bounds using fun i => cl.residue_sum_zero_2 L _ (S.X i) (M.scaled_reduction X 2 q i * lifted_derivation_action_lattice_reduction_core_3 M a i)
    have := of_target q hq h1
    rw [Finset.sum_congr rfl (g := fun x => (S.X _).residue_map_abbrev (M.sp x).2 (M.scaled_reduction X 2 q _ * lifted_derivation_action_lattice_reduction_core_3 M a _)),
      ← Finset.sum_image (f := fun β : S.dependent_pair_type => (S.X _).residue_map_abbrev β.2 (M.scaled_reduction X 2 q _ * lifted_derivation_action_lattice_reduction_core_3 M a _)) hD.1,
      Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.sigma T)),
      ← Finset.sum_subset Finset.subset_union_right, Finset.sum_sigma] at this
    · simpa [iterated_tower_bounds, witt_congruence_pair] using this
    · exact fun β _ h => T1 _ _ (by simpa using h)
    · intro β _ h
      have h2 := (sp β).2
      have h3 := (frame_R_characterization cl).1 (sec β.1) β.2
      rw [if_neg h, if_neg (by simp [hS]), ← valuation_shift_by_K co (sp β).1] at h2
      refine cl.frame_vanishing_2 L _ _ _ _ (β.2.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) (β.2.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h3 h2))
      simp [(convolution_shift_identity_witt_vector_measure.skel L S).2.1, hS]
      ring
    · intro x hx
      obtain ⟨-, -, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -⟩ := rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)
      have z0 := (S.X _).frame_derivative_nonzero_at_root_reduced_basis_valuation cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value _ (sp (M.sp x)).1
      rw [(reindex_multiset_element L Ω F t ht hg X b S M hM d a _ hd hf hI.lift (hI.size _)).1 _ matrix_divisibility_implies_subspace_preservation.le, four_element_fin_vector,
        (co L _ (S.X _) _ _ (sp (M.sp x)).1).2.2.2.2.2.2.2.2.2, zpow_ofNat]
      congr 1
      field_simp

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
