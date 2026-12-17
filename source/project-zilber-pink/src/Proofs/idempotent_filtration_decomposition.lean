import Proofs.lie_adjugation_intertwining_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix Complex NumberField almost_complex_lattice_automorphic.lie_adjugation_intertwining
open frobenius_lift_framework (rule_entry map_int_to_rat)
open E (vector_field_and_frame_conditions submodule_extension_structure theta_linear_map)
open almost_complex_lattice_automorphic.Lie (is_good_transform commutator_x)

def commutativity_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (l M : ℕ), l.Prime → 3 ≤ M → M.Coprime l → ∀ α ∈ submodule_extension_structure D l M, ∀ ω ∈ W.commutant_of_lie_element D, α * ω = ω * α
def idempotent_integrality_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (ω : F →+* sq_matrix m ℚ) (l : ℕ) [Fact l.Prime] (ε : sq_matrix m ℚ_[l]),
  (∀ b : 𝓞 F, ∃ A, ω b = map_int_to_rat A) → ε ∈ Submodule.span ℚ_[l] (theta_linear_map '' Set.range ω) → ε * ε = ε → abs_val_le_pow 1 ε
def spectral_gap_inequality : Prop := ∀ n (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (h Z : vec_2 n ℚ_[l]) (𝔰 : is_symplectic_form n ℚ_[l]) (T lam : sq_matrix n ℚ_[l]) (e : ℕ), 0 < e →
  of_lb_and L h = ⊤ → (∀ i, ∀ v ∈ wt L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v) → is_good_transform L T → (∀ a ∈ insert h (𝔰 : Set _), T *ᵥ a = a) →
  Z ∈ 𝔰 → IsNilpotent (ad L ℚ_[l] Z) → ∃ C : ℝ, ∀ ϑ, unitary_condition L ϑ → (∀ g ∈ ({ϑ, ϑ⁻¹} : Set _), g ∈ Algebra.adjoin ℚ_[l]
    (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ top_divides_y0 L 𝔰 ⊔ ⨆ i > 0, wt L h i))) → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ l ^ B →
    let g := IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ
    abs_val_le_pow C (g * T * g⁻¹)
def filtration_decomposition_property_e7_padic_matrix_and_dense_action : Prop := T_valuation_property_template fun {n} L K _ I => ∃ h ∈ I, of_lb_and L h = ⊤ ∧ ∃ s : Finset (vec_2 n K), (∀ a ∈ s, a ∈ I ∧ of_lb_and L a = ⊤ ∧
  ∀ b, commutator_x L K h b = 0 → commutator_x L K a b = 0) ∧ ∀ b ∈ I, commutator_x L K h b = 0 → b ∈ Submodule.span K (s : Set _)
def separable_adjoin_finite_order : Prop := T_valuation_property_template fun {n} L K _ I => ∀ (A : sq_matrix n K), ∀ x ∈ I, (minpoly K A).Separable → ad L K x ∈ Algebra.adjoin K {A} →
  ¬ I ≤ of_lb_and L x → ∃ T ∈ Algebra.adjoin K {ad L K x}, is_good_transform L T ∧ IsOfFinOrder T ∧ (∀ v ∈ of_lb_and L x, T *ᵥ v = v) ∧
    ∀ 𝔫, Lie.Sub L 𝔫 → (∀ v, T *ᵥ v - v ∈ 𝔫) → I ≤ 𝔫
def transfer_bounded_covering : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Finset (def_null_condition l)), (∀ τ : def_null_condition l ≃+* ℂ, ∀ c ∈ s, star (τ c) = τ c) →
  ∃ (L : vector_field_and_frame_conditions) (_ : NumberField L) (_ : IsTotallyReal L) (_ : IsGalois ℚ L) (j : L →+* def_null_condition l), ↑s ⊆ Set.range j
def unitary_finite_order_is_real : Prop := ∀ n (L : structure_alt_jac n), ∀ x ∈ special_mu_set L, ∀ s : sq_matrix n ℂ, sᵀ * transpose_relation L ℂ * s = transpose_relation L ℂ → Commute s (ad L ℂ (unit_conjugate x)) →
  Commute s (s.map star) → IsOfFinOrder s → s.map star = s
def approximation_by_cyclotomic : Prop := ∀ (L : vector_field_and_frame_conditions) (σ : ℂ ≃+* ℂ) (r : ℕ), FiniteDimensional ℚ L → 0 < r →
  ∃ (p : ℕ) (v : rule_entry p), diophantine_valuation_approximation.has_relatively_compact_range v ∧ ¬ p ∣ r ∧ ∀ a ∈ L, v.σ a = σ a
def main_theorem_conditional_e7_padic_matrix_and_dense_action : Prop := E.arc_relation_property → diophantine_valuation_approximation.arith_frob_at_existence → approximation_by_cyclotomic
def invariant_element_integral_closure : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) k y (M : ℕ), C.monotone_predicate_le k y → 0 < M → ∃ k' : vector_field_and_frame_conditions, k ≤ k' ∧ C.monotone_predicate_le k' y ∧
  ∀ u, E.rep_pair_admissibility C k' y u → congruent_mod_n M (u M) 1
def refinement_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.compatible_tau_lie U y → E.transfer_relation_at_N D U → ∃ V x 𝔱, D.good_sequence_properties V y ∧ (∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U) ∧
  x ∈ D.shifted_set V y ∧ D.good_sequence_properties 𝔱 x ∧ D.exists_commute 𝔱 = 𝔱 ∧ 𝔱 ≤ V
end almost_complex_lattice_automorphic.E7
