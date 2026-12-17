import Proofs.automorphic_forms_symplectic
import Proofs.lie_algebra_data

set_option autoImplicit false
noncomputable section
namespace automorphic_forms_lie_algebra
open Matrix Complex automorphic_forms automorphic_forms.sl2_triple_structure_analytic_structural_axioms
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie multiplicative_action_instance den is_eigenvalue_condition h_omega_set symm_implies cast_to_complex toR omega_is_good good_sequence_properties product_height)
open almost_complex_lattice_automorphic (structure_alt_jac ad transpose_relation special_mu_set affine_set good_dim period_domain_seminorm_axiom_bundle matrix_factorization_of_submodule preserves_structure galois_scheme_definitions)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def trace_norm_weight (τ : triplet_structure g) : ℝ := 1 + ((cast_to_complex τ)ᵀ * cast_to_complex τ).trace
def tempered_analytic_functions (𝔥 : Lie g) : Set (triplet_structure g → ℂ) := {f | smooth_decay_condition (h_omega_set 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ h_omega_set 𝔥, ‖f τ‖ ≤ C * trace_norm_weight τ ^ n}
def nonvanishing_on_set_homogeneous_polynomial_nonvanishing (𝔥 : Lie g) : Subgroup (multiplicative_submultiplicative g) := Subgroup.closure {δ | seminorm_structure 𝔥 (delta_to_real_matrix δ)}
section
variable (𝔥 : Lie g) {G : Type} [Group G] (a : G → triplet_structure g → triplet_structure g) (j : G → triplet_structure g → ℂ) (ν : triplet_structure g → ℝ)
def p_adic_field_data : Prop := ∃ G₀ : Subgroup G, G₀.FiniteIndex ∧ ∀ γ ∈ G₀, ∃ δ ∈ nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥, ∀ τ ∈ h_omega_set 𝔥, a γ τ = multiplicative_action_instance δ.1 τ
def is_clearable_by_scaling : Prop := ∃ Λ : Subgroup (nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥), Λ.FiniteIndex ∧ ∀ δ ∈ Λ, ∃ γ, ∀ τ ∈ h_omega_set 𝔥, a γ τ = multiplicative_action_instance δ.1.1 τ
def structure_admissible_data : Prop := ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ τ ∈ h_omega_set 𝔥, 0 < ν τ ∧ 1 ≤ C * ν τ * trace_norm_weight τ ^ n ∧ ν τ ^ n * trace_norm_weight τ ≤ C
structure quaternion_structure : Prop where
  sp : matrix_quadratic_form_bounds.anti_commuting_with_J 𝔥
  ne : (h_omega_set 𝔥).Nonempty
  mul : ∀ τ ∈ h_omega_set 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ h_omega_set 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  jet_implies : ∀ γ, smooth_decay_condition (h_omega_set 𝔥) (j γ) ∧ ∀ p q, smooth_decay_condition (h_omega_set 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ), (∀ A : 𝔥, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ τ ∈ h_omega_set 𝔥, cast_to_complex (a γ τ) = ψ (cast_to_complex τ)
  teichm_ller_lift : ∀ γ, ∀ τ ∈ h_omega_set 𝔥, ‖j γ τ‖ ^ 2 * ν (a γ τ) = ν τ
  nu : structure_admissible_data 𝔥 ν
  ker : {γ | ∀ τ ∈ h_omega_set 𝔥, a γ τ = τ}.Finite
  up : p_adic_field_data 𝔥 a
def automorphic_forms_with_growth (Γ : Subgroup G) : Set (triplet_structure g → ℂ) := {f | ∃ k : ℕ, smooth_decay_condition (h_omega_set 𝔥) f ∧
  (∀ γ ∈ Γ, ∀ τ ∈ h_omega_set 𝔥, f (a γ τ) = j γ τ ^ k * f τ) ∧ ∃ C : ℝ, ∀ τ ∈ h_omega_set 𝔥, ‖f τ‖ ^ 2 * ν τ ^ k ≤ C}
end

def differentiable_implies_analytic_good_uniformization_hypotheses : Prop := ∀ g (𝔥 : Lie g) τ₀, good_sequence_properties 𝔥 τ₀ → (∀ f, smooth_decay_condition (h_omega_set 𝔥) f →
    AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ h_omega_set 𝔥}) ∧
  ∀ (ι : Type) (f : ι → triplet_structure g → ℂ), (∀ i, smooth_decay_condition (h_omega_set 𝔥) (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ τ ∈ h_omega_set 𝔥, trace_norm_weight τ ≤ R → ‖f i τ‖ ≤ u i) →
      smooth_decay_condition (h_omega_set 𝔥) fun τ => ∑' i, f i τ
def automorphic_form_invariance_equiv : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j ν, quaternion_structure 𝔥 a j ν → ∀ Γ W,
  ring_like_structure_on_relation (h_omega_set 𝔥) (automorphic_forms_with_growth 𝔥 a j ν Γ) W ↔ ring_like_structure_on_relation (h_omega_set 𝔥) (tempered_analytic_functions 𝔥) W ∧ theta_image_set a Γ W = W
def separation_implies_main_condition : Prop := differentiable_implies_analytic_good_uniformization_hypotheses → automorphic_form_invariance_equiv
def determinant_action_invariance : Prop := ∀ g (𝔥 : Lie g) τ₀, good_sequence_properties 𝔥 τ₀ →
  theta_structure_torus_fourier_theta_series 𝔥 (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 ∧ ∀ Γ W,
    ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      ring_like_structure_on_relation (h_omega_set 𝔥) (tempered_analytic_functions 𝔥) W ∧ theta_image_set (fun δ : nonvanishing_on_set_homogeneous_polynomial_nonvanishing 𝔥 => multiplicative_action_instance δ.1.1) Γ W = W
def invariance_and_det_implies_det_invariance_automorphic_forms_lie_algebra : Prop := galois_height_theory → automorphic_form_invariance_equiv → determinant_action_invariance
def complex_factorization : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j w, theta_structure_torus_fourier_theta_series 𝔥 a j w →
  ∀ Λ : Subgroup G, Λ.FiniteIndex → matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) ∧ ∀ τ ∈ h_omega_set 𝔥,
    small_leading_coefficient (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) (schneider_transcendence_height 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (product_height 𝔥 τ)
def trivial_group_automorphic_bound_automorphic_forms_lie_algebra : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g) j ν, quaternion_structure 𝔥 a j ν → is_clearable_by_scaling 𝔥 a →
  ∀ τ ∈ h_omega_set 𝔥, small_leading_coefficient (h_omega_set 𝔥) (automorphic_forms_with_growth 𝔥 a j ν ⊤) (schneider_transcendence_height 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p) (product_height 𝔥 τ)
def iterated_bound_conclusion : Prop := automorphic_form_invariance_equiv → determinant_action_invariance → complex_factorization → trivial_group_automorphic_bound_automorphic_forms_lie_algebra

namespace group_action_separation_structure
variable {n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ} (c : group_action_separation_structure L J₀ g m)
def t_pow_r_eq (R : Type) [Field R] (x : Fin n → R) : matrix_over g R := ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R)
def matrix_update_algebra_hom (x : Fin n → ℝ) : matrix_over g ℝ := (2 : ℝ) • c.t_pow_r_eq ℝ x + ∑ k, c.t k • toR (c.z k)
def h_lift_zmod : Lie g := LieSubalgebra.lieSpan ℚ _ (Set.range c.ρ ∪ Set.range c.z)
def morphism_compatibility_structure (τ : triplet_structure g) (x : Fin n → ℝ) : Prop := τ ∈ h_omega_set c.h_lift_zmod ∧ matrix_quadratic_form_bounds.cast_to_complex τ = c.matrix_update_algebra_hom x
def group_action_on_matroid {Γ : Subgroup (GL (Fin n) ℤ)} (a : Γ → triplet_structure g → triplet_structure g) : Prop := ∀ γ τ x, c.morphism_compatibility_structure τ x → c.morphism_compatibility_structure (a γ τ) (almost_complex_lattice_automorphic.multiplicative_action_instance γ.1 x)
end group_action_separation_structure
def holds_free_lattice_evaluation (P : ∀ {g n m : ℕ} {L : structure_alt_jac n} {J₀ : Fin n → ℝ}, group_action_separation_structure L J₀ g m → Prop) : Prop :=
  ∀ g n m (L : structure_alt_jac n) J₀ (c : group_action_separation_structure L J₀ g m), J₀ ∈ special_mu_set L → P c

def frame_rank_factorization : Prop := holds_free_lattice_evaluation fun {_ n m L J₀} c => good_sequence_properties c.h_lift_zmod c.τ₀ ∧ c.morphism_compatibility_structure c.τ₀ J₀ ∧ good_dim L J₀ = product_height c.h_lift_zmod c.τ₀ ∧ (transpose_relation L ℚ).det ≠ 0 ∧
  (∀ A, A ∈ c.h_lift_zmod ↔ ∃ (x : Fin n → ℚ) (y : Fin m → ℚ), A = c.t_pow_r_eq ℚ x + ∑ k, y k • c.z k) ∧
  ∀ (R : Type) [Field R] [CharZero R], Function.Injective (c.t_pow_r_eq R) ∧ Function.Injective (ad L R) ∧ ∀ x y,
    c.t_pow_r_eq R (ad L R x *ᵥ y) = c.t_pow_r_eq R x * c.t_pow_r_eq R y - c.t_pow_r_eq R y * c.t_pow_r_eq R x ∧
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x ∧
    x ⬝ᵥ transpose_relation L R *ᵥ y = (ad L R x * ad L R y).trace ∧ (ad L R x)ᵀ * transpose_relation L R + transpose_relation L R * ad L R x = 0
def hodge_locus_property : Prop := holds_free_lattice_evaluation fun {_ _ _ L J₀} c => ∀ τ ∈ h_omega_set c.h_lift_zmod, ∃ x ∈ affine_set L J₀, c.morphism_compatibility_structure τ x
def local_trivialization_exists : Prop := holds_free_lattice_evaluation fun {_ _ _ L J₀} c => ∀ x ∈ affine_set L J₀, ∃ τ, c.morphism_compatibility_structure τ x
def analytic_torsor_property : Prop := holds_free_lattice_evaluation fun {g _ _ L J₀} c => ∃ (B : triplet_structure g → period_domain_seminorm_axiom_bundle L J₀) (T : period_domain_seminorm_axiom_bundle L J₀ → Fin g → Fin g → ℂ) (d : period_domain_seminorm_axiom_bundle L J₀ → ℂ),
  (∀ p q, smooth_decay_condition (h_omega_set c.h_lift_zmod) fun τ => B τ p q) ∧ AnalyticOn ℂ T {F | ∃ x, matrix_factorization_of_submodule L J₀ x F} ∧
  AnalyticOn ℂ d {F | ∃ x, matrix_factorization_of_submodule L J₀ x F} ∧ ∀ τ x, c.morphism_compatibility_structure τ x → matrix_factorization_of_submodule L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B c.τ₀) ∧
    ∀ F, matrix_factorization_of_submodule L J₀ x F → of (T F) = τ ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det
def frame_determinant_bounded : Prop := holds_free_lattice_evaluation fun {g _ _ L J₀} c => ∀ B : triplet_structure g → period_domain_seminorm_axiom_bundle L J₀, (∀ τ x, c.morphism_compatibility_structure τ x → matrix_factorization_of_submodule L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * transpose_relation L ℂ * of (B c.τ₀)) →
  structure_admissible_data c.h_lift_zmod fun τ => ‖((of (B τ))ᴴ * transpose_relation L ℂ * of (B τ)).det‖
def group_action_finiteness : Prop := holds_free_lattice_evaluation fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → triplet_structure g → triplet_structure g),
  (∀ γ ∈ Γ, preserves_structure L J₀ γ) → c.group_action_on_matroid a → p_adic_field_data c.h_lift_zmod a ∧ {γ | ∀ τ ∈ h_omega_set c.h_lift_zmod, a γ τ = τ}.Finite
def group_action_discreteness : Prop := holds_free_lattice_evaluation fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → triplet_structure g → triplet_structure g),
  galois_scheme_definitions L J₀ Γ → c.group_action_on_matroid a → is_clearable_by_scaling c.h_lift_zmod a
def lie_algebra_submodule_correspondence : Prop := holds_free_lattice_evaluation fun {g n _ L J₀} c => (∀ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) →
    ∃ 𝔨 ≤ c.h_lift_zmod, ∀ τ x, c.morphism_compatibility_structure τ x → (τ ∈ h_omega_set 𝔨 ↔ x ∈ almost_complex_lattice_automorphic.h_omega_set L J₀ U)) ∧
  (∀ 𝔨 ≤ c.h_lift_zmod, (h_omega_set 𝔨).Nonempty → ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    ∀ τ x, c.morphism_compatibility_structure τ x → (τ ∈ h_omega_set 𝔨 ↔ x ∈ almost_complex_lattice_automorphic.h_omega_set L J₀ U)) ∧
  ∀ γ, preserves_structure L J₀ γ → ∃ (φ : c.h_lift_zmod ≃ₗ⁅ℚ⁆ c.h_lift_zmod) (ψ : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ), (∀ A : c.h_lift_zmod, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ x, c.matrix_update_algebra_hom (almost_complex_lattice_automorphic.multiplicative_action_instance γ x) = ψ (c.matrix_update_algebra_hom x)
def main_theorem_implication_automorphic_forms_lie_algebra : Prop := differentiable_implies_analytic_good_uniformization_hypotheses → trivial_group_automorphic_bound_automorphic_forms_lie_algebra → frame_rank_factorization → hodge_locus_property → local_trivialization_exists → analytic_torsor_property → frame_determinant_bounded → group_action_finiteness → group_action_discreteness → lie_algebra_submodule_correspondence → main_subgroup_property

end automorphic_forms_lie_algebra
