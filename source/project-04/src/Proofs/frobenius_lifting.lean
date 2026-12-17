module
public import Proofs.artin_schreier_lifting
public import Proofs.frobenius_descent_data

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

def base_lift_to_red_preserves_structure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (ε : R)
    (δ : B → R), p_derivative_structure p 𝒟.base ε δ → ∀ c, ∃ δ' : S → K, p_derivative_structure p 𝒟.red (algebraMap R K ε) δ' ∧
      (∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) ∧
      ∀ v ∈ 𝒟.jacobian_alg_hom c, δ' v ∈ 𝒟.invert_coordinate c

def red_lift_implication_descent_data_frobenius_lifting_3 : Prop := lifting_property_formally_smooth → base_lift_to_red_preserves_structure

def frobenius_expansion_with_coefficients : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] [CharP A p]
    (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (π : S →+* A) (h : S → A), p_derivative_structure p π 0 h →
    (∀ b, h (algebraMap B S b) = 0) → ∃ γ : Fin g → A,
      (∀ v, h v = ∑ a, π (𝒟.derivation_family a v) ^ p * γ a) ∧
      ∀ a (m : ℕ) (u v : Fin m → S),
        (∀ b, ∑ i, u i * 𝒟.derivation_family b (v i) = if a = b then 1 else 0) →
          γ a = ∑ i, π (u i) ^ p * h (v i)

def frobenius_expansion_implication : Prop := kaehler_derivation_extension_descent_data_frobenius_lifting_3 → frobenius_expansion_with_coefficients

def base_to_red_extension_exists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (ε : R)
    (δ : B → R), p_derivative_structure p 𝒟.base ε δ → ∃ δ' : S → K, 𝒟.kohnen_structure p ε δ δ'

def combined_lift_implication : Prop := base_lift_to_red_preserves_structure → frobenius_expansion_with_coefficients → base_to_red_extension_exists

def dual_basis_from_lift_exists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (ε : R)
    (δ : B → R) (δ' : S → K), 𝒟.kohnen_structure p ε δ δ' → ∃ ϖ : Fin g → 𝒟.triple_from_pair, 𝒟.frobenius_splitting_condition p ε δ ϖ

def dual_basis_implication : Prop := derivation_artin_schreier_rule → frobenius_expansion_with_coefficients → dual_basis_from_lift_exists

def matrix_power_module_relation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K B' S' R' K' I : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP K' p] [Fintype I]
    (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (h_base_changed_data : descent_data_descent_data_frobenius_lifting g n n' ι B' S' R' K') (φ : 𝒟.morphism_of_descent_data h_base_changed_data)
    (ε : I → R) (δ : I → B → R) (ϖ : I → Fin g → 𝒟.triple_from_pair) (ε' : R') (δ' : B → R')
    (h_param_15 : Fin g → h_base_changed_data.triple_from_pair) (t : I → R') (w : R'),
    (∀ i, 𝒟.frobenius_splitting_condition p (ε i) (δ i) (ϖ i)) → φ.frobenius_splitting_condition p ε' δ' h_param_15 →
    w * ε' = ∑ i, t i * φ.map_coeff_addHom (ε i) →
    (∀ b, w * δ' b = ∑ i, t i * φ.map_coeff_addHom (δ i b)) →
      ∀ a, ∃ z : h_base_changed_data.degree_submodule n, w • ∑ c, φ.matrix c a ^ p • h_param_15 c =
        ∑ i, t i • φ.push (ϖ i a) + h_base_changed_data.derivation_map_descent_data_morphisms_pole_submodules z

def module_relation_implication : Prop := frobenius_expansion_with_coefficients → matrix_power_module_relation

def derivation_stability_gives_coefficient_expansion_descent_data_frobenius_lifting_3 : Prop :=
  ∀ (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (E : Derivation R K K) (c : ι),
    (∀ z ∈ 𝒟.invert_coordinate c, E z ∈ 𝒟.invert_coordinate c) →
      ∃ l : Fin g → K, (∀ a, l a ∈ 𝒟.invert_coordinate c) ∧ ∀ z, E z = ∑ a, l a * 𝒟.field a z

def linear_dual_map_exists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K),
    ∃ Ψ : Fin g → 𝒟.triple_from_pair →ₗ[R] 𝒟.invert_coordinate 𝒟.origin, (∀ b z, Ψ b (𝒟.derivation_map_descent_data_morphisms_pole_submodules z) = 0) ∧
      ∀ ε δ ϖ, 𝒟.frobenius_splitting_condition p ε δ ϖ → ∀ a b,
        Ψ b (ϖ a) = algebraMap R _ (if a = b then ε else 0)

def derivation_pth_power_main_implication : Prop := derivation_pth_power_is_derivation → derivation_iterate_identity_descent_data_frobenius_lifting_3 → derivation_stability_gives_coefficient_expansion_descent_data_frobenius_lifting_3 → linear_dual_map_exists

def determinant_scaling_identity_descent_data_frobenius_lifting : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [CommRing K]
    [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L)
    (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L) (u : Fin g → L → A)
    (N : Matrix (Fin g) (Fin g) A),
    μ.determinant_construction_determinant_construction_bilinear_forms y β γ (fun a => ∑ c, N c a • u c) = N.det * μ.determinant_construction_determinant_construction_bilinear_forms y β γ u

def evaluation_independence_mod_span : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K)
    (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), Module.rank R (𝒟.degree_submodule n) ≤ r + 1 →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.weierstrass_triple y (𝒟.derivation_map_descent_data_morphisms_pole_submodules z))) →
      μ.determinant_construction_determinant_construction_bilinear_forms y β γ u = μ.determinant_construction_determinant_construction_bilinear_forms y β γ u'

def evaluation_independence_mod_span_implication : Prop := dependent_matrix_det_zero → evaluation_independence_mod_span

def nonvanishing_polynomial_existence_descent_data_frobenius_lifting_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] [Fintype L] [Fintype σ]
    [Field A] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (ε : R) (δ₀ : B → R)
    (δ : σ → B → R) (chosen_elem : Fin g → 𝒟.triple_from_pair) (ϖ : σ → Fin g → 𝒟.triple_from_pair) (y : R →+* A) (t : σ → A)
    (e : 𝒟.invert_coordinate 𝒟.origin →+* A) (β : Fin r → J), μ.matrix_split_data → 𝒟.frobenius_splitting_condition p ε δ₀ chosen_elem →
    (∀ s, 𝒟.frobenius_splitting_condition p 0 (δ s) (ϖ s)) → y ε ≠ 0 → (∀ a, e (algebraMap R _ a) = y a) →
    LinearIndependent A (fun b => μ.weierstrass_triple y (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β b)))) →
      ∃ γ, MvPolynomial.eval₂ y t (μ.polynomial β γ chosen_elem ϖ) ≠ 0

def nonvanishing_linear_dual_implication : Prop := linear_dual_map_exists → independent_vectors_nonsingular_selection → nonvanishing_polynomial_existence_descent_data_frobenius_lifting_3

def frobenius_splitting_identities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B R σ : Type) [CommRing B] [CommRing R] [CharP R p] [Fintype σ]
    [DecidableEq σ] (f : σ → B) (W : B) (F : kaehler_derivation_splitting ℤ f W) (π : B →+* R) (δ : B → R),
    p_derivative_structure p π 1 δ →
      p_derivative_structure p π (π W ^ p) (F.frobenius_defect p π δ) ∧ (∀ i, p_derivative_structure p π 0 (F.frobenius_part_power p π i)) ∧
      (∀ j, F.frobenius_defect p π δ (f j) = 0) ∧
      (∀ i j, F.frobenius_part_power p π i (f j) = if i = j then π W ^ p else 0) ∧
      ∀ (A : Type) [CommRing A] [CharP A p] (x : R →+* A) (ε : A) (δ' : B → A),
        p_derivative_structure p (x.comp π) ε δ' → ∀ b, x (π W) ^ p * δ' b =
          ε * x (F.frobenius_defect p π δ b) + ∑ i, δ' (f i) * x (F.frobenius_part_power p π i b)

def frobenius_splitting_kahler_implication : Prop := kaehler_derivation_extension_descent_data_frobenius_lifting_3 → frobenius_splitting_identities

def frobenius_lift_existence_descent_data_frobenius_lifting : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K)
    (Γ : 𝒟.graded_torsor_data) (φ : 𝒟.morphism_of_descent_data 𝒟) (t : Rˣ) (z : R) (δ : B → R) (ϖ : Fin g → 𝒟.triple_from_pair),
    (∀ d, ∀ v ∈ Γ.degree d, φ.onFun (𝒟.red v) = ((t ^ d : Rˣ) : R) • 𝒟.red v) →
    𝒟.frobenius_splitting_condition p 1 δ ϖ → ∃ δ' : B → R, p_derivative_structure p (φ.map_coeff_addHom.comp 𝒟.base) 1 δ' ∧
      (∀ b ∈ Γ.graded_torsor_sets 1, δ' b = (t : R) ^ p * δ b + z * 𝒟.base b ^ p) ∧ φ.frobenius_splitting_condition p 1 δ' ϖ

def frobenius_lift_artin_schreier_implication : Prop := artin_schreier_extension_existence → derivation_artin_schreier_rule → frobenius_lift_existence_descent_data_frobenius_lifting

def modular_correspondence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K)
    (h_base_changed_data : descent_data_descent_data_frobenius_lifting g n n' ι B' S' R' K') (φ : 𝒟.morphism_of_descent_data h_base_changed_data) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L)
    (μ' : h_base_changed_data.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L) (u v : R') (f : σ → B) (W : B) (F : kaehler_derivation_splitting ℤ f W) (δ : B → R)
    (chosen_elem : Fin g → 𝒟.triple_from_pair) (ϖ : σ → Fin g → 𝒟.triple_from_pair) (δ' : B → R') (h_param_15 : Fin g → h_base_changed_data.triple_from_pair)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (h_base_changed_data.degree_submodule n) ≤ r + 1 →
    μ.scaling_condition_determinant_construction_bilinear_forms μ' φ u v → p_derivative_structure p 𝒟.base 1 δ → 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F δ chosen_elem ϖ →
    p_derivative_structure p (φ.map_coeff_addHom.comp 𝒟.base) 1 δ' → φ.frobenius_splitting_condition p 1 δ' h_param_15 →
      MvPolynomial.eval₂ φ.map_coeff_addHom (fun i => δ' (f i)) (μ.polynomial β γ chosen_elem ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.map_coeff_addHom (𝒟.base W) ^ (p * g) *
          μ'.determinant_construction_determinant_construction_bilinear_forms (RingHom.id R') β γ fun a => μ'.weierstrass_triple (RingHom.id R') (h_param_15 a)

def hypotheses_for_transfer : Prop := frobenius_splitting_identities → matrix_power_module_relation → determinant_scaling_identity_descent_data_frobenius_lifting → evaluation_independence_mod_span → modular_correspondence

def polynomial_evaluation_invariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [IsDomain R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : descent_data_descent_data_frobenius_lifting g n n' ι B S R K) (μ : 𝒟.dual_basis_data_structure_descent_data_morphisms_pole_submodules J L)
    (f f' : σ → B) (W W' : B) (F : kaehler_derivation_splitting ℤ f W) (F' : kaehler_derivation_splitting ℤ f' W') (δ : B → R)
    (chosen_elem cone_vectors : Fin g → 𝒟.triple_from_pair) (ϖ h_param_15 : σ → Fin g → 𝒟.triple_from_pair) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R (𝒟.degree_submodule n) ≤ r + 1 →
    p_derivative_structure p 𝒟.base 1 δ → 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F δ chosen_elem ϖ → 𝒟.frobenius_congruence_condition_descent_data_frobenius_lifting p F' δ cone_vectors h_param_15 →
    p_derivative_structure p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * MvPolynomial.eval₂ y (fun i => η (f i)) (μ.polynomial β γ chosen_elem ϖ) =
        y (𝒟.base W) ^ (p * g) *
          MvPolynomial.eval₂ y (fun i => η (f' i)) (μ.polynomial β γ cone_vectors h_param_15)

def hypotheses_for_evaluation_invariance : Prop := frobenius_splitting_identities → matrix_power_module_relation → determinant_scaling_identity_descent_data_frobenius_lifting → evaluation_independence_mod_span → polynomial_evaluation_invariance

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
