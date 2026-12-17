module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

def geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.matrix_column_space {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K}
    (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.degree_submodule n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.derivation_map_descent_data_morphisms_pole_submodules (z j))).det = 0

def submatrix_det_zero_implies_det_zero_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def eval_well_defined_modulo_span_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K)
    (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.matrix_column_space r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.eval_variable_type y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z))) →
      μ.submatrix_deletion y β γ u = μ.submatrix_deletion y β γ u'

def submatrix_implies_well_defined : Prop := submatrix_det_zero_implies_det_zero_descent_data_frobenius_lifting_2 → eval_well_defined_modulo_span_descent_data_frobenius_lifting_2

def rank_bound_implies_det_vanishing : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L),
    Module.rank R (𝒟.degree_submodule n) ≤ r + 1 → μ.matrix_column_space r

def char_p_evaluation_identity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K)
    (h_base_changed_data : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B' S' R' K') (φ : 𝒟.morphism_of_descent_data h_base_changed_data) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L)
    (μ' : h_base_changed_data.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (u v : R') (f : σ → B) (W : B) (F : kaehler_derivation_splitting ℤ f W) (δ : B → R)
    (chosen_elem : Fin g → 𝒟.triple_from_pair) (ϖ : σ → Fin g → 𝒟.triple_from_pair) (δ' : B → R') (h_param_14 : Fin g → h_base_changed_data.triple_from_pair)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.matrix_column_space r →
    μ.scaling_condition_determinant_construction_bilinear_forms μ' φ u v → p_derivative_structure p 𝒟.base 1 δ → 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F δ chosen_elem ϖ →
    p_derivative_structure p (φ.map_coeff_addHom.comp 𝒟.base) 1 δ' → φ.frobenius_splitting_condition p 1 δ' h_param_14 →
      eval₂ φ.map_coeff_addHom (fun i => δ' (f i)) (μ.polynomial β γ chosen_elem ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.map_coeff_addHom (𝒟.base W) ^ (p * g) *
          μ'.submatrix_deletion (RingHom.id R') β γ fun a => μ'.eval_variable_type (RingHom.id R') (h_param_14 a)

def main_conjunction_implies_char_p_identity_descent_data_frobenius_lifting_2 : Prop := frobenius_splitting_identities → matrix_power_module_relation → determinant_scaling_identity_descent_data_frobenius_lifting → eval_well_defined_modulo_span_descent_data_frobenius_lifting_2 → char_p_evaluation_identity

def char_p_evaluation_invariance_descent_data_frobenius_lifting_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L)
    (f f' : σ → B) (W W' : B) (F : kaehler_derivation_splitting ℤ f W) (F' : kaehler_derivation_splitting ℤ f' W') (δ : B → R)
    (chosen_elem cone_vectors : Fin g → 𝒟.triple_from_pair) (ϖ h_param_14 : σ → Fin g → 𝒟.triple_from_pair) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.matrix_column_space r →
    p_derivative_structure p 𝒟.base 1 δ → 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F δ chosen_elem ϖ → 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F' δ cone_vectors h_param_14 →
    p_derivative_structure p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ chosen_elem ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ cone_vectors h_param_14)

def main_conjunction_implies_char_p_invariance_descent_data_frobenius_lifting_2 : Prop :=
  frobenius_splitting_identities → matrix_power_module_relation → determinant_scaling_identity_descent_data_frobenius_lifting → eval_well_defined_modulo_span_descent_data_frobenius_lifting_2 → char_p_evaluation_invariance_descent_data_frobenius_lifting_2

def mv_poly_eval_injective : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def aeval_translation_invariance_descent_data_frobenius_lifting : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def theta_product_level_operator : Prop := mv_poly_eval_injective → aeval_translation_invariance_descent_data_frobenius_lifting

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
