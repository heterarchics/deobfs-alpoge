import Proofs.weighted_approximation_bounds_3
import Proofs.transcendence_basis_fraction_ring
set_option autoImplicit false

open MvPolynomial

namespace ideal_saturation_main_theorems

theorem abc_conjecture_implies_coordinate_ratio_extension : full_assumptions_bundle_extended → coordinate_ratio_extension := by
  intro z N r E L _ _ _ _ x fg hx
  obtain ⟨M, w, kronecker_delta_index, wn, antisymmetric_commutator, h⟩ := fraction_ring_transcendence_basis.slice_by_index x fg hx
  obtain ⟨n, τ, tb⟩ := fraction_ring_transcendence_basis.integrality_gluing fg
  obtain ⟨Y, H⟩ := z.subalg_deriv_stability E L ⟨M, w, kronecker_delta_index, wn, antisymmetric_commutator⟩ n 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X w 0).trans_ne (wn 0)⟩
  refine ⟨Y.M, Y.x, fun b => ⟨Y.x_ne b, fraction_ring_transcendence_basis.fin2_decompose Y.adjoin_eq_top_2 Y.x_zero (Y.x_ne b), (H b).1, fun i => ?_⟩⟩
  obtain ⟨b₀, le, -⟩ := (H b).2
  obtain ⟨l, n, m⟩ := h b₀ i
  exact ⟨l, n, fun j => le (m j)⟩

end ideal_saturation_main_theorems
