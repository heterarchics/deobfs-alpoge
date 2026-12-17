import Proofs.subvariety_transcendence_framework
import Proofs.matrix_exp_rank_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)
open almost_complex_lattice_automorphic.LT.M (normal_basis_data)
def smooth_implies_smooth_alt : Prop := ∀ R (E : filtration_structure_filtration_weight_decomposition) (K : normal_basis_data E) (ι : Type) [Fintype ι] [DecidableEq ι], growth_param_conditions R → vector_weight_support R K.a → vector_weight_support R K.b →
  ∃ (β : Matrix ι (Fin (Fintype.card (ι × Fin K.d))) ℂ) (γ : _), LT.M.period_domain_seminorm_axiom_bundle β γ K ∧ theta_function_properties_trace_identities_and_valuation_bounds R β ∧ theta_function_properties_trace_identities_and_valuation_bounds R γ
def sc_property (F : Sc) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) R 𝔱 y (l : vec_2 D.n ℚ → ℂ) x (E : filtration_structure_filtration_weight_decomposition), bounded_by_s_class R D.L → D.good_sequence_properties 𝔱 y → D.exists_commute 𝔱 = 𝔱 → bounded_sum_inductive R 𝔱 → x ∉ cons_bit 𝔱 →
  (∀ a ∈ 𝔱, ad D.L ℂ (unit_conjugate (int_to_rat_coe a)) *ᵥ x = l a • x ∧ l a ∈ E) → (∀ a ∈ 𝔱, vector_weight_support R a → vanishing_ideal_cone_geometry (F R) (l a)) ∧
    ∃ s : ℂ, s ≠ 0 ∧ vector_weight_support (F R) (s • x) ∧ ∀ k, (s • x) k ∈ E
end fast_growing_bounds_algebraic.basis_existence_decomposition
