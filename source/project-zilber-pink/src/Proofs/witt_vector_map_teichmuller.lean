import Proofs.filtration_null_space

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_map_teichmuller_frobenius

theorem witt_variable_maps_to_component (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (free_algebra_rename_map K n f).toRingHom (teichm_ller_lift p (fun _ : ι => n) K l) = teichm_ller_lift p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · simp only [free_algebra_rename_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem witt_vector_map_C_composition_witt_vector_map_teichmuller_frobenius (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (free_algebra_rename_map K n f).toRingHom (WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, free_algebra_rename_map]

end witt_vector_map_teichmuller_frobenius

theorem eval2_rename_witt_vector_compatibility_filtration_height_bounds_3 : eval2_rename_witt_vector_compatibility_filtration_height_bounds_2 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, witt_vector_map_teichmuller_frobenius.witt_vector_map_C_composition_witt_vector_map_teichmuller_frobenius]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, witt_vector_map_teichmuller_frobenius.witt_variable_maps_to_component]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
