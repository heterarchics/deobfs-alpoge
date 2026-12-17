import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y b : vec_2 D.n ℝ} {w : vec_2 D.n ℂ}

theorem lemma_n : N.sl2_decomposition_existence := fun D y h H m => by
  have p := X_mem_domain_of_L h
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie p) (((pp_membership_iff p).1 m).sym p)
  obtain ⟨t, t1, o, k⟩ := spec p ((pp_membership_iff p).1 m) c
  let σ : Fin t.card ≃ t := Fin.revPerm.trans (t.orderIsoOfFin rfl).toEquiv
  have o' : sl2_triple_structure_simultaneous_diagonalization_lie D.L y fun i => c.E (σ i) *ᵥ y := ⟨fun i j => ⟨(o.mapped_G_satisfies_condition _ _).1, fun d => (o.mapped_G_satisfies_condition _ _).2 (σ.injective.ne d)⟩, fun i => by
    rw [σ.sum_comp fun a => c.E a *ᵥ y + left_mult_conjugation D.L y *ᵥ c.E a *ᵥ y]; exact o.def_complement_element _, fun i => o.sl2 _⟩
  exact ⟨_, _, fun i => σ i, fun i j d => (t.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.2 d), fun i => t1 _ (σ i).2,
    ⟨o'.mapped_G_satisfies_condition, o'.def_complement_element, o'.sl2, o'.multiplicative_map_preserves_nilpotent p⟩, k.trans ((σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => by
      rw [construct_H_from_e, smul_smul, mul_comm]; rfl))⟩


end almost_complex_lattice_automorphic.L
