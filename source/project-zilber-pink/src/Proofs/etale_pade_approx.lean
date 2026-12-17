import Proofs.pade_approx_presentation
import Proofs.etale_lift_kernel_control
import Proofs.hensel_ring_adic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main
open filtration_structure_module_map_teichmuller_2

instance : E.etale_lifting_class := ⟨etale_lift_kernel_control.etale_lift_with_kernel_control⟩
theorem submodule_of_sub : formal_etale_algebraic_uniqueness := fun _ _ _ _ _ _ _ _ _ c h _ a m => E.submodule_of_sub c h a m
theorem ex : etale_mod_p_lifting := fun _ _ _ _ _ => E.ex
theorem quarter_min : theta_functoriality := fun _ _ _ _ _ _ _ _ _ => E.quarter_min
theorem unit_sum_mod_p : etale_standard_property := fun _ _ _ _ => E.unit_sum_mod_p
def presentation_data_pade_approximation_main.matrix_compatibility_under_map {p m : ℕ} {W V : Type} [CommRing W] [CommRing V] (U : presentation_data_pade_approximation_main p W m) (π : U.S →+* V) (c : p_adic_complete_regular p V) (h : induces_etale_map_mod_p p π) : presentation_data_pade_approximation_main p W m where
  S := V
  j := π.comp U.j
  t i := π (U.t i)
  pad := c
  etale_and_subring := MvPolynomial.comp_eval₂Hom U.j U.t π ▸ E.frame_structure_pade_approximation_main.comp U.etale_and_subring h
theorem shifted_gaussian_approximation_result_pade_approximation_main : p_henselian_ring_conditions := fun _ _ _ _ U w => ⟨E.ring_S_is_noetherian w U.pad U.etale_and_subring, E.max_distance w U.etale_and_subring, fun _ => E.scaled_y0 w U.pad U.etale_and_subring,
  fun f d => E.bounded_of_succ w U.pad U.etale_and_subring f fun z a => d z a trivial,
  fun h => let ⟨_, _, π, a, b, c⟩ := E.unit_avoidance_subset U.pad.1 h; ⟨U.matrix_compatibility_under_map π a b, π, ⟨rfl, fun _ => rfl⟩, c⟩, E.exists_orthogonal_idempotents_prime_span w U.pad U.etale_and_subring⟩

end almost_complex_lattice_automorphic.pade_approximation_main
