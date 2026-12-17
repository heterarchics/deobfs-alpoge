import Proofs.integral_patching_fixed_points
import Proofs.height_growth_bounded

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W
open Matrix Complex Filter Topology
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up)
variable (D : data_bundle_almost_complex_lattice_automorphic)

def height_growth_structure : Set (sq_matrix D.n ℝ) := connectedComponentIn {g | uniformly_expressible_family D g} 1
def p_adic_norm_formula (k : ℕ) (f : vec_2 D.n ℝ → ℂ) (y : vec_2 D.n ℝ) : ℝ := ‖f y‖ * √(inner_product_of_Z_up D y ^ k)
def compatible_subring_structure (r : ℝ) (x y : vec_2 D.n ℝ) : Prop := x ∈ D.X ∧ (x - y) ⬝ᵥ D.real_quadratic_operator y *ᵥ (x - y) ≤ r ^ 2
def symplectic_structure (t : sq_matrix D.n ℝ) : Set (vec_2 D.n ℝ) := {y ∈ D.X | t *ᵥ y = y}
def approx_pair_polynomial_approximation_bounds_2 (r : ℝ) (h t t' : sq_matrix D.n ℝ) : Prop := ∃ u ∈ height_growth_structure D, (∀ i j, |(u - 1) i j| ≤ r) ∧ t' * (h * u) = h * u * t
structure covering_pair_data (t : Fin 2 → sq_matrix D.n ℝ) (Ω : Set (vec_2 D.n ℝ)) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (l : ι → sq_matrix D.n ℝ)
    (K : ι → ι → Set (vec_2 D.n ℝ)) : Prop where
  cls : ∀ a, ∀ y ∈ symplectic_structure D (l a), ∃ h ∈ height_growth_structure D, h *ᵥ D.y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ height_growth_structure D, h *ᵥ D.y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ approx_pair_polynomial_approximation_bounds_2 D r h (t i) (l a)
  fixed_point_approximation_with_spectral_bound : ∀ h ∈ height_growth_structure D, h *ᵥ D.y₀ ∈ Ω → ∀ a b, s a = 0 → s b = 1 → approx_pair_polynomial_approximation_bounds_2 D η h (t 0) (l a) → approx_pair_polynomial_approximation_bounds_2 D η h (t 1) (l b) →
    ∀ x ∈ symplectic_structure D (l a) ∩ symplectic_structure D (l b), compatible_subring_structure D η x (h *ᵥ D.y₀) → ∃ x' ∈ K a b, compatible_subring_structure D r x' x
  sub : ∀ a b, K a b ⊆ symplectic_structure D (l a) ∩ symplectic_structure D (l b)
def one_step_reduction : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (t : Fin 2 → sq_matrix D.n ℝ) (η : ℝ), (∀ i, uniformly_expressible_family D (t i) ∧ t i * t i = 1 ∧ t i *ᵥ D.y₀ = D.y₀) →
  (∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0) → 0 < η → ∃ c : ℕ, ∀ k, c ≤ k → ∀ (Γ : Subgroup (GL (Fin D.n) ℝ)) Ω
    (ι : Type) [MulAction Γ ι] s l K (f : ι → vec_2 D.n ℝ → ℂ), covering_pair_data D t Ω η (1 / k) s l K →
    (∀ γ ∈ Γ, γ.1 ∈ height_growth_structure D ∧ (∀ y ∈ Ω, γ.1 *ᵥ y ∈ Ω) ∧ ∀ y ∈ D.X, γ.1 *ᵥ y = y → γ = 1) →
    (∀ r, {γ ∈ Γ | compatible_subring_structure D r (γ.1 *ᵥ D.y₀) D.y₀}.Finite) →
    (∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * γ.1.1 = γ.1.1 * l a ∧
      ∀ y ∈ symplectic_structure D (l a), f (γ • a) (γ.1.1 *ᵥ y) = D.twisted_determinant (γ.1.1.map ofReal) y ^ k * f a y) →
    (∀ a, D.smooth_decay_condition (f a) ∧ ∀ y ∈ symplectic_structure D (l a), p_adic_norm_formula D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∃ u, D.smooth_decay_condition u ∧ (∀ y ∈ D.X, p_adic_norm_formula D k u y ≤ c ∧ ∀ γ ∈ Γ, u (γ.1 *ᵥ y) = D.twisted_determinant (γ.1.map ofReal) y ^ k * u y) ∧
      ∀ a, ∀ y ∈ symplectic_structure D (l a), (∀ x, compatible_subring_structure D 1 x y → x ∈ Ω) → p_adic_norm_formula D k (u - f a) y ≤ 1 / 2
def lipschitz_bound_statement : Prop := ∀ n, ∃ c : ℕ, ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → ∀ t k f (r : ℝ), uniformly_expressible_family D t → t * t = 1 → D.smooth_decay_condition f → 0 < k → 0 ≤ r →
  (∀ y ∈ symplectic_structure D t, p_adic_norm_formula D k f y ≤ 1) → ∀ x ∈ symplectic_structure D t, ∀ y ∈ symplectic_structure D t, compatible_subring_structure D r x y → |p_adic_norm_formula D k f x - p_adic_norm_formula D k f y| ≤ c * k * r
def isomorphism_intertwining (D' : data_bundle_almost_complex_lattice_automorphic) (g : Matrix (Fin D'.n) (Fin D.n) ℝ) : Prop := g.rank = D.n ∧ D.n = D'.n ∧
  (∀ x, g * ad D.L ℝ x = ad D'.L ℝ (g *ᵥ x) * g) ∧ g *ᵥ D.y₀ ∈ D'.X
def bounded_element_norm_inequality : Prop := ∀ D₀ m ρ ψ a z t₀ e, irreducibility_and_nonzero D₀ → Pair D₀ m ρ ψ a z t₀ e → bounded_element_approximation D₀ → ∀ n,
  ∃ 𝓜 : Finset (Σ D₁ : data_bundle_almost_complex_lattice_automorphic, Fin 2 → sq_matrix D₁.n ℝ), (∀ p ∈ 𝓜, (∀ i, uniformly_expressible_family p.1 (p.2 i) ∧ p.2 i * p.2 i = 1 ∧ p.2 i *ᵥ p.1.y₀ = p.1.y₀) ∧
    ∀ v ∈ p.1.pp p.1.y₀, (∀ i, p.2 i *ᵥ v = -v) → v = 0) ∧ ∃ c : ℕ, ∀ D ι X, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X →
    ∃ p ∈ 𝓜, ∃ (g : Matrix _ _ ℝ) (t : Fin 2 → sq_matrix D.n ℚ), isomorphism_intertwining p.1 D g ∧
      (∀ i, t i * ι = ι * t₀ i ∧ (∀ ω ∈ commutant_of_lie_element D, ω * t i = t i * ω) ∧ over_morphism_component_properties (t i) * g = g * p.2 i) ∧ ∀ Z : ℕ, 0 < Z →
      ∃ l : {q : Fin 2 × sq_matrix D.n ℚ // denominators_bounded_by ((X + Z + 2) ^ c) q.2 ∧ ∃ α, D.matroid_isomorphism D α ∧ over_morphism_component_properties α ∈ height_growth_structure D ∧ q.2 * α = α * t q.1} → _,
        (∀ q, over_morphism_component_properties q.1.2 * g = g * l q) ∧ covering_pair_data p.1 p.2 {y ∈ p.1.X | section_data D Z (g *ᵥ y)} 1 (1 / Z) (fun q => q.1.1) l
          fun q q' => {y ∈ symplectic_structure p.1 (l q) ∩ symplectic_structure p.1 (l q') | D.sd (g *ᵥ y) = 0 ∧ ∃ N ≤ (X + Z + 2) ^ c ^ 2, D.bound_predicate (g *ᵥ y) N}
def step_5_property : Prop := ∀ n, ∃ c : ℕ, ∀ D : data_bundle_almost_complex_lattice_automorphic, D.n ≤ n → irreducibility_and_nonzero D → ∀ (t : sq_matrix D.n ℚ) (B k κ : ℕ) f, D.matroid_isomorphism D t → t * t = 1 →
  denominators_bounded_by B t → |(transpose_relation D.L ℤ).det| ≤ B → 0 < k → D.smooth_decay_condition f → (∀ y ∈ symplectic_structure D (over_morphism_component_properties t), p_adic_norm_formula D k f y ≤ 1 ∧ ∀ γ ∈ D.tag_of B,
    γ.1.map Int.cast * t = t * γ.1.map Int.cast → f (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map Int.cast) y ^ k * f y) →
  ∀ y ∈ symplectic_structure D (over_morphism_component_properties t), ¬ section_data D ((B + k + κ + 2) ^ c) y → p_adic_norm_formula D k f y ≤ Real.exp (-κ)
def number_field_height_bounds_2 : Prop := ∀ (D₁ : data_bundle_almost_complex_lattice_automorphic) (t₁ : sq_matrix D₁.n ℝ) (P : sq_matrix D₁.n ℝ), uniformly_expressible_family D₁ t₁ → t₁ * t₁ = 1 → t₁ *ᵥ D₁.y₀ = D₁.y₀ →
  (∀ W : Submodule ℝ (vec_2 D₁.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D₁.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₁.pp D₁.y₀, t₁ *ᵥ v = v → ad D₁.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P ≠ 0 → P * P = P →
  (∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) → ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) g (X Z k : ℕ) f, irreducibility_and_nonzero D → isomorphism_intertwining D₁ D g →
    (∀ ω : sq_matrix D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D)) → |(transpose_relation D.L ℤ).det| ≤ X → 0 < k → D₁.smooth_decay_condition f →
    (∀ y ∈ symplectic_structure D₁ t₁, p_adic_norm_formula D₁ k f y ≤ 1) → ∀ x ∈ symplectic_structure D₁ t₁, section_data D Z (g *ᵥ x) →
      ∃ y ∈ symplectic_structure D₁ t₁, section_data D ((X + 2) ^ c) (g *ᵥ y) ∧ p_adic_norm_formula D₁ k f x ≤ (X + Z + 2) ^ (c * k) * p_adic_norm_formula D₁ k f y
def nonvanishing_up_to_scalar {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (s * x i)
def morphism_data_spectral_diophantine_framework (B : ℕ) (t l : sq_matrix D.n ℚ) : Prop := denominators_bounded_by B l ∧ ∃ α, D.matroid_isomorphism D α ∧ over_morphism_component_properties α ∈ height_growth_structure D ∧ l * α = α * t
def multiplicative_submultiplicative (B : ℕ) (y : vec_2 D.n ℝ) : Prop := section_data D B y ∧ D.sd y = 0 ∧ ∃ N ≤ B, D.bound_predicate y N
def root_system_parameters {D₀ : data_bundle_almost_complex_lattice_automorphic} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (t₀ : Fin 2 → sq_matrix D₀.n ℚ) (t : Fin 2 → sq_matrix D.n ℚ) : Prop :=
  ∀ i, t i * ι = ι * t₀ i ∧ ∀ ω ∈ commutant_of_lie_element D, ω * t i = t i * ω
def existence_of_galois_span_family : Prop := ∀ D₀ m ρ ψ a z t₀ e, irreducibility_and_nonzero D₀ → Pair D₀ m ρ ψ a z t₀ e → ∀ n, ∃ c w : ℕ, 0 < w ∧ ∀ D ι X t, irreducibility_and_nonzero D → D.n ≤ n →
  theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → ∃ fr : Fin 2 → sq_matrix D.n ℚ → vec_2 D.n ℝ → ℂ,
    (∀ (D₁ : data_bundle_almost_complex_lattice_automorphic) g (t₁ : Fin 2 → sq_matrix D₁.n ℝ), isomorphism_intertwining D₁ D g → (∀ i, over_morphism_component_properties (t i) * g = g * t₁ i) → g *ᵥ D₁.y₀ = integrality_conditions_main ι D₀.y₀ → ∃ η > 0,
      ∀ B h (l : Fin 2 → sq_matrix D.n ℚ) (l₁ : Fin 2 → sq_matrix D₁.n ℝ) y,
      h ∈ height_growth_structure D₁ → (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i) ∧ over_morphism_component_properties (l i) * g = g * l₁ i ∧ approx_pair_polynomial_approximation_bounds_2 D₁ η h (t₁ i) (l₁ i) ∧ integrality_conditions_main (l i) y = y) → multiplicative_submultiplicative D B y →
        nonvanishing_up_to_scalar ((X + B + 2) ^ c) fun i => fr i (l i) y) ∧
    ∀ i B l, morphism_data_spectral_diophantine_framework D B (t i) l → (∀ y, integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.tag_of 3, nonvanishing_up_to_scalar ((X + B + 2) ^ c)
        ![fr i (γ.1.map Int.cast * l * γ⁻¹.1.map Int.cast) (multiplicative_action_instance γ y), D.twisted_determinant (γ.1.map Int.cast) y ^ w * fr i l y]) ∧
      ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Fin r → vec_2 D.n ℝ → ℂ,
        (∀ f, (D.smooth_decay_condition f ∧ (∃ (C : ℝ) (j : ℕ), ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) ∧ ∀ γ ∈ D.tag_of M,
          γ.1.map Int.cast * l = l * γ.1.map Int.cast → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l),
            f (multiplicative_action_instance γ y) = D.twisted_determinant (γ.1.map Int.cast) y ^ (w * k) * f y) ↔
          D.smooth_decay_condition f ∧ ∃ f' ∈ Submodule.span ℂ (Set.range φ), Set.EqOn f f' (symplectic_structure D (over_morphism_component_properties l))) ∧
        ∀ B', B ≤ B' → ∀ y, integrality_conditions_main l y = y → multiplicative_submultiplicative D B' y →
          nonvanishing_up_to_scalar ((X + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ · y)
def dimension_bound_statement : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) (X M : ℕ), D.n ≤ n → irreducibility_and_nonzero D → |(transpose_relation D.L ℤ).det| ≤ X → 0 < M → 3 ∣ M →
  M ≤ X → ∃ w r, 0 < w ∧ w₀ ∣ w ∧ w + r ≤ (X + 2) ^ c ∧ ∃ z : vec_2 D.n ℝ → Fin r → ℂ,
    (∀ f, D.symplectic_change_of_basis M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
    (∀ y ∈ D.X, ∀ y' ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (z y) (z y') → ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y) ∧
    (∀ y, D.is_good_embedding_p_adic_galois_framework y → ∀ s : ℂ, (∀ i, deriv (fun t => z (y t) i) 0 = s * z (y 0) i) →
      ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0) ∧ ∀ k, (∀ f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) ∧
      ∀ (j : ℕ) (f : Fin j → vec_2 D.n ℝ → ℂ), (∀ i, D.symplectic_change_of_basis M (w * k) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
        j ≤ (X + 2) ^ c * (k + 1) ^ good_dim D.L D.y₀
def linear_independence_span_bound (S : zeta_measure_structure) : Prop := ∀ D₀ m ρ ψ a z t₀ e, irreducibility_and_nonzero D₀ → Pair D₀ m ρ ψ a z t₀ e → bounded_element_approximation D₀ → ∀ n, ∃ c w₀ : ℕ, 0 < w₀ ∧
  ∀ D ι X t M w, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → 0 < M → 3 ∣ M → 0 < w → w₀ ∣ w → (∃ f, D.symplectic_change_of_basis M w f ∧
    ∃ y ∈ D.X, f y ≠ 0) → ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) z ∧
      LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
      (∀ B l y, morphism_data_spectral_diophantine_framework D B (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → z y ≠ 0 → nonvanishing_up_to_scalar ((X + M + w + B + 2) ^ c) (z y)) ∧
      ∀ k f, D.symplectic_change_of_basis M k f → (∀ l y, morphism_data_spectral_diophantine_framework D ((X + M + k + 2) ^ c) (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D ((X + M + k + 2) ^ c) y → f y = 0) →
        ∀ y ∈ D.X, f y = 0

end almost_complex_lattice_automorphic.W
