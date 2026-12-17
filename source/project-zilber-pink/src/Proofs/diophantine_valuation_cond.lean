import Proofs.uniform_diophantine_adjoint
import Proofs.annihilator_pairing_span
import Proofs.congruence_subgroup_action
import Proofs.orthogonality_matrix_construction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.uniform_diophantine_structural_data
open Matrix almost_complex_lattice_automorphic.L

theorem valuation_comap_le (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (mk_indexed_function : ring_homomorphism_properties) (S : zeta_measure_structure) : valuation_subring_condition_uniform_diophantine_structural_data S := by
  intro D σ y u U m a
  obtain ⟨u', w, -⟩ := (transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class (S.C D)) σ y y u m).1
  have o := strong_implies_weak_condition a
  obtain ⟨V, l, t, e⟩ := (field_descent_valuation_3 D U y).1 o
  have q : real_span_lie V ⊓ D.pp y = real_span_lie U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (real_span_mono.2 l)) (by
    rw [finrank_meet_eq_double_dim o, finrank_meet_eq_double_dim t.1]; exact Nat.mul_le_mul_left 2 ((galois_gl_finite_fiber_3 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : nat_le_mul_class D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ int_to_rat_coe z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := orthogonal_complement_projection V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (nondegenerate_on_span t.1 _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k)) j)) z
    have c := sub_mem k (l bound_iterated)
    exact Submodule.mem_sup.2 ⟨b, bound_iterated, z - b, ⟨c, (h _).2 (nondegenerate_on_span t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [ad_skew_orthogonality, rational_orthogonality_lifts_to_real k_leq_R_bound _ (ad_real_span_closure t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (perm_agreeing_below u) s s).mpr ((transfer_structure_congruence.k D u u' w _ _ (unit_l_adic_element D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => mk_indexed_function D _ σ y u m a ((h _).1 k.2) N i p⟩).2

end almost_complex_lattice_automorphic.uniform_diophantine_structural_data
