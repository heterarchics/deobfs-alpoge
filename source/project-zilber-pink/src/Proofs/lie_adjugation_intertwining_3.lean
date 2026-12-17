import Proofs.gl_modular_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
open Matrix
open frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero)
def algebraic_structure_data_centralizer_adjoin_approximation (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def bounded_integer_separation_property_lie_adjugation_intertwining_2 : Prop := ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ m ≤ n, ∀ (v : Fin m → Fin m → ℤ) (S : Set (Fin m)) i, (∀ j k, |v j k| ≤ n) →
  v i ∉ Submodule.span ℤ (v '' S) → ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ v i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ v j
def auxiliary_condition_c : Prop := ∀ n (L : structure_alt_jac n) T (R : weight_decomposition_proximity.weight_space_structure L T) (V : Submodule ℂ (vec_2 n ℂ)), (special_mu_set L).Nonempty → Lie.Sub L V →
  (∀ j, R.z j ∈ V → R.z (R.star_pair_index j) ∈ V) → ∀ i, (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V
def main_claim_40_from_2 : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y U (B : ℕ), D.good_sequence_properties U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → algebraic_structure_data_centralizer_adjoin_approximation D U →
  ∃ x 𝔱 δ, toroidal_decomposition_data D y U 0 ((B + 2) ^ c) x 𝔱 δ ∧ 𝔱 ≤ U
def prop_step_bound_9_to_20 : Prop := ∀ D, irreducibility_and_nonzero D → ∃ n c : ℕ, ∀ y U (B : ℕ), D.good_sequence_properties U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U B → algebraic_structure_data_centralizer_adjoin_approximation D U →
  ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (ι : compatible_embedding_structure D D₁) (X N s : ℕ) (τ : Fin s → sq_matrix D₁.n ℚ), irreducibility_and_nonzero D₁ ∧ D₁.n ≤ n ∧ theta_functoriality D D₁ ι X X ∧ X + N ≤ (B + 2) ^ c ∧ 0 < N ∧
    (∀ j, D₁.Hom D₁ (τ j) ∧ is_clearable_by_scaling N (τ j)) ∧ (∀ a, a ∈ U ↔ ∀ j, τ j *ᵥ ι *ᵥ a = ι *ᵥ a) ∧
    ∀ M, 0 < M → 3 ∣ M → ∀ γ ∈ D.tag_of M, ∃ β ∈ D₁.tag_of M, ι * map_int_to_rat γ.1 = map_int_to_rat β.1 * ι
def main_implication_chain_lie_adjugation_intertwining : Prop := bounded_integer_separation_property_lie_adjugation_intertwining_2 → auxiliary_condition_c → main_claim_40_from_2 → weight_decomposition_proximity.existence_of_reduction → weight_decomposition_proximity.subfield_integral_element → weight_decomposition_proximity.transfer_existence_weight_decomposition_proximity → weight_decomposition_proximity.algebra_extension_step → weight_decomposition_proximity.q_properties → prop_step_bound_9_to_20
def eigenvalue_transfer_property : Prop := ∀ D D₁ (ι : compatible_embedding_structure D D₁) N X, irreducibility_and_nonzero D → irreducibility_and_nonzero D₁ → theta_functoriality D D₁ ι N X → ∃ (e : ℕ) (j : vec_2 D.n ℝ → ℂ), 0 < e ∧ e ≤ D₁.n ∧
  (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ Γ ≤ D.tag_of 3, ∀ Γ₁ ≤ D₁.tag_of 3, (∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * map_int_to_rat γ.1 = map_int_to_rat β.1 * ι) → ∀ k, ∀ f ∈ F_S_inverse D₁ Γ₁ k,
    (fun y => j y ^ k * f (integrality_conditions_main ι y)) ∈ F_S_inverse D Γ (e * k)
def final_conclusion_lie_adjugation_intertwining (S : zeta_measure_structure) : Prop := matrix_determinant_diophantine_approximation.parametric_transfer_property S → prop_step_bound_9_to_20 → eigenvalue_transfer_property → base_case_zero_polys → prop_step_bound_10_to_30
end almost_complex_lattice_automorphic.lie_adjugation_intertwining
