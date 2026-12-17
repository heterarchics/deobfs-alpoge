import Proofs.valuation_power_prime
import Proofs.representation_base_change
import Proofs.symplectic_valuation_properties
import Proofs.padic_matrix_convergence_3
import Proofs.witt_vector_projection_2
import Proofs.tale_specialization_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix lie_adjoint_and_bilinear_forms
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
open E (vector_field_and_frame_conditions)

section
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} (y : vec_2 D.n ℝ) (U : nat_le_mul_class D.n) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ) (τ : triplet_structure g) (i : matrix_over g ℚ)
abbrev trivial_at_other_places : Subalgebra ℚ (matrix_over g ℚ) := Algebra.adjoin ℚ (insert i (ρ '' U))
abbrev matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : Subalgebra ℚ (matrix_over g ℚ) := Subalgebra.centralizer ℚ (insert i (ρ '' U))
abbrev ultrametric_bounded_ultrametric_germ_davenport (K : Type) [Field K] [CharZero K] : Submodule K (vec_2 D.n K) :=
  Submodule.span K ((fun (x : vec_2 D.n ℚ) j => (x j : K)) '' U)
def quadratic_form_bound_span (m l : ℕ) [Fact l.Prime] : Set (matrix_over g ℚ_[l]) := insert (semiconj_map _ i)
  ((fun x => (m : ℚ_[l]) • block_embed ρ _ x) '' {x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l] | ∀ j, x j ∈ PadicInt.subring l})
structure algebraic_conditions : Prop where
  dA : ∃ b b' : fin_g_coproduct g × fin_g_coproduct g → matrix_over g ℚ, dual_basis_pair_for_submodule (trivial_at_other_places U ρ i).toSubmodule b b'
  exponential_growth_bounds_4 : ∀ a ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, (∀ c ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, (a * c).trace = 0) → a = 0
  inverse_jacobian_column : ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, semiconj_map ℝ b * cast_to_complex τ = cast_to_complex τ * semiconj_map ℝ b ∧ digit_weighted_with_piecewise_gamma b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i
  log2_color_count : ∀ (m l : ℕ) [Fact l.Prime], 0 < m → Algebra.adjoin ℚ_[l] (quadratic_form_bound_span U ρ i m l) = A_j_is_valid_bound ℚ_[l] (trivial_at_other_places U ρ i)
structure hypothesis_structure_nonzero_weights (m M : ℕ) : Prop where
  un : submodule_extension_structure y U ρ τ i
  pos : 0 < m
  int : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ quadratic_form_bound_span U ρ i m l, x ∈ p_adic_integer_matrix_subring l
  option_condition : ∀ (l : ℕ) [Fact l.Prime], l ∣ M → ∀ ⦃x⦄, x ∈ positive_valuation_set (quadratic_form_bound_span U ρ i m l) → x ∈ p_adic_integer_matrix_subring l
structure compatible_data where
  τ : triplet_structure g
  ρ' : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ
  γ : (matrix_over g ℚ)ˣ
  V : ∀ (l : ℕ) [Fact l.Prime], (matrix_over g ℚ_[l])ˣ
  w : ∀ (l : ℕ) [Fact l.Prime], (sq_matrix D.n ℚ_[l])ˣ
  re : Real D U ρ' y τ
  en : ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, semiconj_map ℝ (γ.1 * b * γ⁻¹.1) * cast_to_complex τ = cast_to_complex τ * semiconj_map ℝ (γ.1 * b * γ⁻¹.1) ∧
    digit_weighted_with_piecewise_gamma (γ.1 * b * γ⁻¹.1) = γ.1 * digit_weighted_with_piecewise_gamma b * γ⁻¹.1
  int : ∀ (l : ℕ) [Fact l.Prime], ((V l).1 ∈ p_adic_integer_matrix_subring l ∧ (V l)⁻¹.1 ∈ p_adic_integer_matrix_subring l) ∧ (w l).1 ∈ p_adic_integer_matrix_subring l ∧ (w l)⁻¹.1 ∈ p_adic_integer_matrix_subring l
  vb : ∀ (l : ℕ) [Fact l.Prime], ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, (V l).1 * semiconj_map _ b = semiconj_map _ (γ.1 * b * γ⁻¹.1) * (V l).1
  commutation_with_action : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l], ((w l).1 *ᵥ x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l] ∧ (w l)⁻¹.1 *ᵥ x ∈ ultrametric_bounded_ultrametric_germ_davenport U ℚ_[l]) ∧
    (V l).1 * block_embed ρ _ x = block_embed ρ' _ ((w l).1 *ᵥ x) * (V l).1
def spectral_radius_bound_integer_matrix_properties (r : ℕ) : Prop := ∀ a ∈ is_idempotent_adjoint_compatible (trivial_at_other_places U ρ i), ∀ z ∈ spectrum ℂ (semiconj_map ℂ a), ramification_controlled_set r z
variable {y U ρ i} (c₁ c₂ : compatible_data y U ρ i)
def intertwiner_property {K : Type} [Field K] [CharZero K] (φ : matrix_over g K) : Prop := (∀ x ∈ U, φ * semiconj_map K (c₁.ρ' x) = semiconj_map K (c₂.ρ' x) * φ) ∧
  ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, φ * semiconj_map K (c₁.γ.1 * b * c₁.γ⁻¹.1) = semiconj_map K (c₂.γ.1 * b * c₂.γ⁻¹.1) * φ
def trace_equality_condition (T φ : matrix_over g ℚ) : Prop := intertwiner_property c₁ c₂ φ ∧ ∀ ψ, intertwiner_property c₂ c₁ ψ → (ψ * φ).trace = (ψ * T).trace
def integral_intertwiner_existence (l : ℕ) [Fact l.Prime] : Prop := ∃ χ : (matrix_over g ℚ_[l])ˣ, intertwiner_property c₁ c₂ χ.1 ∧ χ.1 ∈ p_adic_integer_matrix_subring l ∧ χ⁻¹.1 ∈ p_adic_integer_matrix_subring l
end
def forall_prime_instances (P : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ}, vec_2 D.n ℝ → nat_le_mul_class D.n → (vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ) → triplet_structure g → matrix_over g ℚ → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) g, ∃ c : ℕ, ∀ y U ρ τ i, @P D g y U ρ τ i c

def real_representation_relations : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) g U ρ y (τ : triplet_structure g), Real D U ρ y τ → ∀ x ∈ real_span_lie U,
  (block_embed ρ ℝ x)ᵀ * neg_j_times_tau τ = -(neg_j_times_tau τ * block_embed ρ ℝ (L.left_mult_conjugation D.L y *ᵥ x)) ∧
    cast_to_complex τ * block_embed ρ ℝ x - block_embed ρ ℝ x * cast_to_complex τ = (2 : ℝ) • block_embed ρ ℝ (ad D.L ℝ y *ᵥ x)
def uniform_algebraic_conditions : Prop := forall_prime_instances fun y U ρ τ i _ => submodule_extension_structure y U ρ τ i → algebraic_conditions U ρ τ i
def uniform_isomorphism_existence : Prop := forall_prime_instances fun {D g} y U ρ τ i _ => submodule_extension_structure y U ρ τ i → ∀ ρ' (τ' : triplet_structure g) i', Real D U ρ' y τ' → i' * i' = -1 →
  (∀ x ∈ U, i' * ρ' x = ρ' x * i') → ∃ α : matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ, α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
    ∀ a ∈ trivial_at_other_places U ρ i, ∀ b ∈ trivial_at_other_places U ρ i, α (a * b) = α a * α b
def def_radius_doubling : Prop := forall_prime_instances fun y U ρ τ i _ => submodule_extension_structure y U ρ τ i → ∀ r, bounded_spectrum_degree U ρ r → spectral_radius_bound_integer_matrix_properties U ρ i (2 * r)
def def_existence_of_refined_params : Prop := forall_prime_instances fun {_ g} y U ρ τ i m => submodule_extension_structure y U ρ τ i → ∀ M, 0 < M →
  ∃ ρ', ∃ τ' : triplet_structure (4 * Fintype.card (fin_g_coproduct g)), ∃ i', hypothesis_structure_nonzero_weights y U ρ' τ' i' m M ∧ ∀ r, bounded_spectrum_degree U ρ r → bounded_spectrum_degree U ρ' r
def isogeny_relation_ideal (S : zeta_measure_structure) : Prop := forall_prime_instances fun {D _} y U ρ τ i c => submodule_extension_structure y U ρ τ i → ∀ k, (S.C D).monotone_predicate_le k y → ∃ k₁ : vector_field_and_frame_conditions, k ≤ k₁ ∧
  FiniteDimensional ℚ k₁ ∧ Module.finrank ℚ k₁ ≤ c * Module.finrank ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₁, σ a = a) →
    ∃ (d : compatible_data y U ρ i) (v : _), matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ d.τ v
def gl_n_over_l : Prop := forall_prime_instances fun {D _} y U ρ τ i c => ∀ m M N, hypothesis_structure_nonzero_weights y U ρ τ i m M → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N → ∀ (c₁ c₂ : compatible_data y U ρ i) (l : ℕ)
  [Fact l.Prime], ¬l ∣ c.factorial * m * N → ∀ T, is_integer_matrix_integer_matrix_properties T → ∃ φ, trace_equality_condition c₁ c₂ T φ ∧ semiconj_map ℚ_[l] φ ∈ p_adic_integer_matrix_subring l
def def_conjecture_hypothesis_coercions_4 : Prop := forall_prime_instances fun {_ g} y U ρ τ i c => submodule_extension_structure y U ρ τ i → ∃ f : compatible_data y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ →
  (∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property c₁ c₂ φ.1) ∧ ∀ φ, intertwiner_property c₁ c₂ φ → semiconj_map ℝ φ * cast_to_complex c₁.τ = cast_to_complex c₂.τ * semiconj_map ℝ φ
def bounded_finite_fiber_structure : Prop := forall_prime_instances fun {_ g} y U ρ τ i c => ∀ m M, hypothesis_structure_nonzero_weights y U ρ τ i m M → ∀ (l : ℕ) [Fact l.Prime], l ∣ M →
  (∃ f : compatible_data y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ → (∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property c₁ c₂ φ.1) → integral_intertwiner_existence c₁ c₂ l) ∧
    ∀ r, spectral_radius_bound_integer_matrix_properties U ρ i r → ∀ (c₁ c₂ : compatible_data y U ρ i) T φ, integral_intertwiner_existence c₁ c₂ l → is_integer_matrix_integer_matrix_properties T → trace_equality_condition c₁ c₂ T φ →
      semiconj_map ℚ_[l] (((c.factorial * r : ℕ) : ℚ) • φ) ∈ p_adic_integer_matrix_subring l

end almost_complex_lattice_automorphic.integer_matrix_properties
