module
public import Proofs.rational_bound_measure
public import Proofs.affine_slope_growth_bound
public import Proofs.gate_measure_bound
public import Proofs.eigenvalue_diophantine_invariance

@[expose] public section

namespace bounded_height_framework.V

theorem matrix_word_data.mono {𝒟 h_base_changed_data : Set ℕ} (h : matrix_word_data 𝒟) (sub : h_base_changed_data ⊆ 𝒟) : matrix_word_data h_base_changed_data := fun X hs B _ ξ h₀ h₁ =>
  let ⟨S, G, hS, hG, hT, H⟩ := h X hs B ξ h₀ h₁
  ⟨S, G, hS, hG, hT, fun δ hδ C => let ⟨e, he⟩ := H δ hδ C; ⟨e, fun d hd => he d (sub hd)⟩⟩

namespace adelic_transcendence_setup

theorem singleton_gate_implies_measure_exceeds_eta (gate : matrix_word_data {1}) : measure_exceeds_eta_plus_epsilon :=
  modular_forms_eisenstein_galois.singleton_gate_implies_measure_exceeds_eta commuting_basis_and_diophantine_invariance.negative_eigenvalue_implies_validity_commuting_basis_and_diophantine_invariance
    (main_assembly_and_implication_chain.gate_implies_result modular_forms_eisenstein_galois.product_formula_axioms_instance_derivation_approximation_main.2.2 (finite_places_bijection.entropy_class_open_set_extension.2.2 derivation_logarithmic_matrix.dual_exists_theorem gate))

theorem singleton_gate_implies_adelic_transcendence_setup_3 (gate : matrix_word_data {1}) : diophantine_approximation_height_bounds.affine_slope_growth_bound_diophantine_approximation_height_bounds := weighted_family.affine_slope_growth_bound_ultrafilter_discriminant_implication_chain (singleton_gate_implies_measure_exceeds_eta gate)

end adelic_transcendence_setup
end bounded_height_framework.V
