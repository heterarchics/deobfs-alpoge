module
public import Proofs.galois_lattice_correspondence
public import Proofs.tensor_galois_repr_matrix

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

theorem Ext.grothendieck_group_surj_of (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : matroid_structure_entropy_decomposition_determinant_3) (deg : entropy_structure A)
    (f_prime_additive : deg.good_curve_structure 2000) (exact : sup_preservation_prop A) (frob : frobenius_compatible A) (input : galois_lattice_correspondence_property) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, proj_omega_action, hwe, hwx, hd, eval2_homogeneous_scaling_compatible_embedding_lifting, h_main_bound_2⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      f_prime_additive := f_prime_additive
      exact := exact
      frob := frob
      W := proj_omega_action.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := proj_omega_action.e
      e_inj := proj_omega_action.e_inj
      log_cubed_map := proj_omega_action.log_cubed_map
      e_map := proj_omega_action.e_map
      filter_extension := proj_omega_action.filter_extension
      filter_ext_surj := proj_omega_action.filter_ext_surj
      equiv_invariant_under_linear_map := proj_omega_action.equiv_invariant_under_linear_map
      ext := proj_omega_action.ext
      poly_eq_of_sum_type := proj_omega_action.poly_eq_of_sum_type
      step_agree := proj_omega_action.step_agree
      free_implies_ext_free := fun S hS => hwe S hS
      ext_free_implies_free := fun U hU => hwx U hU
      p_adic_main_theorem := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (proj_omega_action.exists_preimage_under_galois_map σ S).choose
      ext_automorphism_action := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (proj_omega_action.exists_preimage_under_galois_map σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact eval2_homogeneous_scaling_compatible_embedding_lifting ℓ S a ha
      commutes_with_action_lattice_configuration_box_element := by
        intro P hP ι g κ _ _ S
        exact (h_main_bound_2 P hP ι).1 g S
      dual_map_preserves_submodule_join := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (h_main_bound_2 P hP ι).2.1 S S'
      image_map_matrix_compatibility := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (h_main_bound_2 P hP ι).2.2.1 t S
      red_ext_eq := by
        intro P hP ι U
        exact (h_main_bound_2 P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end additive_combinatorics_sieve.Field
