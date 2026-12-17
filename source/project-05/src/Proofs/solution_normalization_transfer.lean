module
public import Proofs.transport_along_ring_hom
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace gluing_data_structure_derivation_height_main.solution_normalization

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem normalize_solution_by_nonzero (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.base_point_condition o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) :
    ω.base_point_condition b fun j => ξ j / ξ b := by
  obtain ⟨P, hP⟩ := pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hx : (fun j => ξ j / ξ b) = (ξ b)⁻¹ • ξ := funext fun j => by simp [div_eq_inv_mul]
  refine ⟨hb, div_self h0, fun i => ?_⟩
  rw [hx]
  exact pointed_stalk_hom.compatibility_condition_extension_data_boundedness.system_aeval_vanishing hρ (hP.smul (inv_ne_zero h0)) i

theorem derivation_invariance_under_normalization (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.base_point_condition o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) (a : Fin ω.g)
    (D : Derivation k L L) : ω.gen_element_of_index_schanuel_main_existence a b (fun j => ξ j / ξ b) D = ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
  rw [derivation_explicit_sum_formula hρ hξ h0 a D]
  simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, hb]

end gluing_data_structure_derivation_height_main.solution_normalization

open gluing_data_structure_derivation_height_main.solution_normalization in
theorem gluing_data_structure_derivation_height_main.solution_normalization (abs_fp_eq_fp : derivation_expansion_property_derivation_height_main) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : aeval_scaling_coefficients ρ) (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data)
    (homogeneous_submodule_as_span : ω.derivation_vanishing_property_good_points_derivations) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ω.ring_like_structure_on_relation) (K : Type) [Field K] [Algebra k K] (o₁ : Fin (r + 1))
    (ζ : Fin (r + 1) → K) (hgen : ω.good_point_condition_good_points_derivations o₁ ζ) (hΛ : ∀ b, ω.Λ b = ∅) {k' : Type} [Field k'] (f : k →+* k')
    {K' : Type} [Field K'] [Algebra k' K'] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K')
    (hξ : (ω.base_change_along_field_ext f).base_point_condition o ξ) : (ω.base_change_along_field_ext f).derivation_ratio_condition o ξ := by
  intro D hD b l
  by_cases h0 : ξ b = 0
  · simp [h0]
  have h_one_le_rho : aeval_scaling_coefficients fun i => map f (ρ i) := fun i => ⟨_, ((hρ i).choose_spec).map f⟩
  set x : Fin (r + 1) → K' := fun j => ξ j / ξ b
  have hx' : (ω.base_change_along_field_ext f).base_point_condition b x := normalize_solution_by_nonzero h_one_le_rho _ hξ (hΛ b) h0
  obtain ⟨d, hd⟩ := abs_fp_eq_fp k r ι ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat K o₁ ζ hgen b (hΛ b)
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k K' := ((algebraMap k' K').comp f).toAlgebra
  haveI : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ a, algebraMap k' K' (f a) = algebraMap k K' a := fun _ => rfl
  have hx : ω.base_point_condition b x := (gluing_data_structure_derivation_height_main.transported_nonvanishing_invariant f ω hf b x).1 hx'
  have h := hd K' x hx (D.restrictScalars k) l
  change D (ξ l / ξ b) = _ at h
  rw [h]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
  · have boolean_component_weight : ω.gen_element_of_index_schanuel_main_existence a b x (D.restrictScalars k) = (ω.base_change_along_field_ext f).gen_element_of_index_schanuel_main_existence a o ξ D := by
      rw [← derivation_invariance_under_normalization h_one_le_rho _ hξ (hΛ b) h0 a D, gluing_data_structure_derivation_height_main.transported_derivative_invariant f ω hf]
      rfl
    obtain ⟨c, hc⟩ := hD a
    rw [boolean_component_weight, ← hc]
    exact Subalgebra.algebraMap_mem _ c
  · rw [← aeval_map_ring_hom_eq f hf, ← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩

end valuation_height_bounds_4.derivation_height_main
