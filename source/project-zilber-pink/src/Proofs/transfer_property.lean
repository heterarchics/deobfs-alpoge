import Proofs.sc_lower_bound_ackermann
import Proofs.coefficient_transfer_property
import Proofs.symmetric_weight_orbit

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.J
open almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A
variable {F : Sc}
theorem x_is (g : fast_growing_structure F) (sl : basis_existence_decomposition.consequences F) (p_lifts_to_ring : basis_existence_decomposition.all_decomposable F) : X.transfer_property_coefficient_bounds (iterate_99 F) := fun D R s property_embedding_monotone_in_R ⟨_, _, _, _, _, _, _, _, dt⟩ => by
  obtain ⟨E, sd, -, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, -, sp⟩ := (sl D _ (iterate_preserves_domain g s 97) property_embedding_monotone_in_R).2.2.1
  obtain ⟨⟨y0_in_domain_X, s_iota_equals_s_e_iota⟩, f_preserves_bound, -⟩ := dt.cut.exists_decomposition
  have : Nonempty (Fin D.n) := not_isEmpty_iff.1 fun _ => y0_in_domain_X (Subsingleton.elim _ _)
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (s_iota_equals_s_e_iota _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := span_rational_characterization.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (ad_product_commutes_with_embedding y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [mem_iff_ad_zero.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (ad_antisymmetric_simultaneous_diagonalization_lie x y))).resolve_left u
  replace sp := sp j
  obtain ⟨triple_y_one_one_y_inv, witt_trunc_lift, r2, -⟩ := ty j
  dsimp only at sp
  generalize P j = P at sp triple_y_one_one_y_inv
  generalize U j = U at hU P sp triple_y_one_one_y_inv
  subst hU
  obtain ⟨y, t, m, ρ, ψ, a, z, e, d, -⟩ := p_lifts_to_ring D _ ⟨y0_in_domain_X, s_iota_equals_s_e_iota⟩ f_preserves_bound ⟨sd, _, mem_connectedComponentIn D.mem, E, _, _, P, cm, triple_y_one_one_y_inv, witt_trunc_lift, r2, sp⟩
  exact unfold_97 F R ▸ ⟨y, t, m, ρ, ψ, a, z, e, d⟩
end fast_growing_bounds_algebraic.J
