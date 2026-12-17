module
public import Proofs.graded_homogeneous_lift
public import Proofs.unit_localization_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace covering_data_structure_derivation_height_main
variable (F : covering_data_structure_derivation_height_main ρ)

theorem open_ideal_top_iff_nonempty_graded_lifts_homogeneous {T : functor_structure ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.tree_truncation_data R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.solution_point_data T P c z) ↔ ∃ x, T.solution_point_data P (F.local_deriv_bound c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : abelian_function_data ρ) (T : functor_structure ρ) (hT : ∀ j, T.good_parametrization_structure j) : functor_structure F.snoc_relation_lift where
  tree_truncation_data := T.tree_truncation_data
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  good_parametrization_structure _ := True
  solution_point_data P c z := F.solution_point_data T P c z
  valuation_condition_equiv_invariance h := ⟨h.1, F.aeval_vanishes_under_specialization hρ h⟩
  affine_open_contains_evaluation_range _ := trivial
  existence_of_specialization_graded_lifts_homogeneous _ hc hz := F.existence_of_specialization_graded_lifts_homogeneous hT hc hz
  ext := by
    rintro R _ _ P Q c z ⟨hc, x, u, hx, hz⟩ ⟨-, y, v, hy, hz'⟩
    rw [F.uniqueness_of_specialization_x hx hc hz] at hx
    rw [F.uniqueness_of_specialization_x hy hc hz'] at hy
    exact T.ext hx hy
  shift_le_eq_smul := by
    rintro R _ _ P i j z y ⟨-, x, u, hx, hz⟩ ⟨hyi, x', v, hx', hy⟩
    have hxx := T.shift_le_eq_smul hx hx'
    have frame_derivative_formula : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (F.phi_is_homogeneous_degree_D d),
      aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (F.phi_is_homogeneous_degree_D i)]
    linear_combination (-(u * x (F.local_deriv_bound i) ^ F.D * aeval x' (F.Φ d))) * frame_derivative_formula
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have h_phi_y : aeval x (F.Φ i) = x (F.local_deriv_bound i) * aeval x (F.product_except_index i) := by rw [F.eq_mul, map_mul, aeval_X]
    have frame_derivative_formula : (w * u * aeval x (F.product_except_index i)) * x (F.local_deriv_bound i) = 1 := by rw [← hw, hz i, h_phi_y]; ring
    have hP := T.smul (hT (F.local_deriv_bound i)) hx frame_derivative_formula
    have h1 : (x (F.local_deriv_bound i) * (w * u * aeval x (F.product_except_index i))) ^ F.D = 1 := by rw [mul_comm, frame_derivative_formula, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.local_deriv_bound i) ^ F.D, hP, fun d => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hz d, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (F.phi_is_homogeneous_degree_D d)]
    linear_combination (-(w * u * aeval x (F.Φ d))) * h1
  divisibility_condition_sigma_equiv := by
    rintro R S _ _ _ _ f P c z ⟨hc, x, u, hx, hz⟩
    refine ⟨by show f (z c) = 1; rw [hc, map_one], fun l => f (x l), f u, T.divisibility_condition_sigma_equiv f hx, fun d => ?_⟩
    show f (z d) = _
    rw [hz d, map_mul, ← AlgHom.comp_apply, comp_aeval]
  cover := by
    intro L _ _ P
    obtain ⟨j, x, hx⟩ := T.cover P
    obtain ⟨hxj, h_aeval_zero_26⟩ := T.valuation_condition_equiv_invariance hx
    obtain ⟨d, rfl, kernel_nonzero⟩ := F.cover L j x hxj h_aeval_zero_26
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ kernel_nonzero, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.unit_specialization_characterized_by_ideal P (F.local_deriv_bound c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.open_ideal_top_iff_nonempty_graded_lifts_homogeneous.trans (hI S f)⟩

end covering_data_structure_derivation_height_main
end valuation_height_bounds_3.derivation_height_main
