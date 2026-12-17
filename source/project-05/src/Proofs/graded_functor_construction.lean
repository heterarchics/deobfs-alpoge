module
public import Proofs.graded_homogeneous_lift
public import Proofs.unit_localization_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace covering_data_structure_derivation_height_main
variable (F : covering_data_structure_derivation_height_main ρ)

theorem open_ideal_top_iff_nonempty_graded_lifts_homogeneous {T : functor_structure ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.tree_truncation_data R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.extended_graph_type T P c z) ↔ ∃ x, T.extended_graph_type P (F.base_change_index c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : aeval_scaling_coefficients ρ) (T : functor_structure ρ) (hT : ∀ j, T.chart_covering_bijection j) : functor_structure F.enumerated_polynomials where
  tree_truncation_data := T.tree_truncation_data
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  chart_covering_bijection _ := True
  extended_graph_type P c z := F.extended_graph_type T P c z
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
    have boolean_component_weight : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (F.phi_is_homogeneous_degree_D d),
      aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (F.phi_is_homogeneous_degree_D i)]
    linear_combination (-(u * x (F.base_change_index i) ^ F.D * aeval x' (F.Φ d))) * boolean_component_weight
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have h_phi_y : aeval x (F.Φ i) = x (F.base_change_index i) * aeval x (F.quotient_by_class i) := by rw [F.eq_mul, map_mul, aeval_X]
    have boolean_component_weight : (w * u * aeval x (F.quotient_by_class i)) * x (F.base_change_index i) = 1 := by rw [← hw, hz i, h_phi_y]; ring
    have hP := T.smul (hT (F.base_change_index i)) hx boolean_component_weight
    have h1 : (x (F.base_change_index i) * (w * u * aeval x (F.quotient_by_class i))) ^ F.D = 1 := by rw [mul_comm, boolean_component_weight, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.base_change_index i) ^ F.D, hP, fun d => ?_⟩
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
    obtain ⟨hxj, h_aeval_zero_23⟩ := T.valuation_condition_equiv_invariance hx
    obtain ⟨d, rfl, kernel_nonzero⟩ := F.cover L j x hxj h_aeval_zero_23
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ kernel_nonzero, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.unit_specialization_characterized_by_ideal P (F.base_change_index c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.open_ideal_top_iff_nonempty_graded_lifts_homogeneous.trans (hI S f)⟩

end covering_data_structure_derivation_height_main
end valuation_height_bounds_4.derivation_height_main
