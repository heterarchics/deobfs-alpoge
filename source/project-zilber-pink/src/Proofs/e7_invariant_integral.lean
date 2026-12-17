import Proofs.fixing_subgroup_galois
import Proofs.idempotent_filtration_decomposition

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.E7.Box_g6_eval
open almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.lie_adjugation_intertwining

theorem e7_base_result (lv : F.theta_abelian_variety_heights) (c2 : F.main_rank_bound) (m0 : galois_analytic_division_framework) (opaque_implication_3 : diophantine_approximation_and_covering) : invariant_element_integral_closure := by
  intro D C k y M h p
  obtain ⟨k₂, f, e⟩ := R.cocycle_ray_open lv c2 m0 opaque_implication_3 h (M := 3 * M) (by omega) ⟨M, rfl⟩
  haveI := h.2.1
  have a : k ≤ k ⊔ k₂ := le_sup_left
  have b : k₂ ≤ k ⊔ k₂ := le_sup_right
  refine ⟨k ⊔ k₂, a, ⟨h.1, inferInstance, a h.2.2.1, fun i j => a (h.2.2.2 i j)⟩, ?_⟩
  rintro u ⟨σ, s, m⟩
  exact relation_M_transitive ((C.wf _ _ _ _ m).2.2.2.1 M (3 * M) (by omega) ⟨3, mul_comm _ _⟩)
    (approx_cong_of_dvd ⟨3, mul_comm _ _⟩ (e σ (R.fixing_subgroup_membership.2 fun x hx => s x (b hx)) u m))

end almost_complex_lattice_automorphic.E7.Box_g6_eval
