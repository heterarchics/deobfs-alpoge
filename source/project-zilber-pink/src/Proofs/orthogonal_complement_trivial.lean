import Proofs.transcendence_main_hypotheses
import Proofs.annihilator_pairing_span
import Proofs.congruence_subgroup_action
import Proofs.orthogonality_matrix_construction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.orthogonal_complement_stabilization
open Matrix almost_complex_lattice_automorphic.L

theorem rational_orthogonal_complement_trivial {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} (h : D.compatible_tau_lie U y) :
    ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) → w = 0 := fun _ a k => funext fun j => Rat.cast_eq_zero.1
  (congrFun (nondegenerate_on_span h _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k)) j)

theorem eval_shift_hom : main_hypothesis_transcendence_main_hypotheses := by
  intro _ matrix_conjugate mk_indexed_function S D σ y u U N v m a p
  obtain ⟨u', w, -⟩ := (transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class (S.C D)) σ y y u m).1
  have M := projection_satisfies_relation a.1.1
  have l : D.minimal_sub_object y ≤ U := sInf_le ⟨a.1.2.1, a.1.2.2⟩
  have e : U = D.minimal_sub_object y ⊔ U ⊓ D.exists_commute (D.minimal_sub_object y) := le_antisymm (fun z h => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := orthogonal_complement_projection _ (rational_orthogonal_complement_trivial (strong_implies_weak_condition M)) z
    have c := sub_mem h (l bound_iterated)
    exact Submodule.mem_sup.2 ⟨b, bound_iterated, z - b, ⟨c, mem_iff_ad_zero.2 fun x k => rational_orthogonal_complement_trivial (strong_implies_weak_condition M) _ (a.2 x (l k) _ c) fun t r => by
      rw [ad_skew_orthogonality, k_leq_R_bound _ (M.2.1 x k t r), neg_zero]⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  obtain ⟨v', p', r⟩ := ((transfer_structure_congruence.k D u u' w U U ((congrArg₂ (perm_agreeing_below u) e e).mpr ((transfer_structure_congruence.k D u u' w _ _
    (matrix_conjugate S D σ y y u m).2.1).2.1 (U ⊓ D.exists_commute (D.minimal_sub_object y)) (U ⊓ D.exists_commute (D.minimal_sub_object y)) fun N q a h => ⟨a, h, fun i => mk_indexed_function D _ σ y u m a
      (mem_span_iff_ad_zero.1 (coe_mem_real_span h.2) y M.2.2) N i q⟩).2)).2.2.2.2 le_rfl).2 N v N p ⟨p.1, fun a => ⟨_, p.2 a⟩⟩
  rwa [show v' = v from ext_iff_mulVec.2 fun z => transfer_structure_congruence.embedding_injective_transfer_structure_congruence (sub_eq_zero.1 (rational_orthogonal_complement_trivial (strong_implies_weak_condition a.1) _
    (sub_mem (p'.2 z).1 (p.2 z).1) fun x k => by
      rw [← sub_sub_sub_cancel_left _ _ ((N : ℚ) • cast_vec_int_to_rat z), sub_dotProduct, (p.2 z).2 x k, (p'.2 z).2 x k, sub_zero]))] at r

end almost_complex_lattice_automorphic.H.orthogonal_complement_stabilization
