import Proofs.integrality_nullspace_patching
import Proofs.graded_algebra_submonoids
import Proofs.frobenius_height_conjectures

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix Complex MvPolynomial
open W hiding exists_good_decomposition_basis_existence_decomposition all_decomposable bounded_element_approximation parametric_transfer_property bounded_element_norm_inequality step_5_property morphism_data_spectral_diophantine_framework existence_of_galois_span_family dimension_bound_statement linear_independence_span_bound transfer_property_matrix_determinant_diophantine_approximation extension_rank_statement main_hypothesis_bundle_patching_and_fixed_points algebraic_closure derivation_galois_valuation_integrality projections_sum_norm_bound norm_lower_bound_polynomial_coefficients jet_extension_local
open matrix_entrywise_analytic_complex_structure_analytic_matrices (shift_le_out integer_cast_bound_at_level)

def map_ofReal_formula {a b : Type} (A : Matrix a b ℚ) : Matrix a b ℂ := A.map (Rat.cast : ℚ → ℂ)
def map_int_to_rat {n : ℕ} (γ : gl_int n) : sq_matrix n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
section
variable (D : data_bundle_almost_complex_lattice_automorphic)
def evaluation_norm_bound (y v : vec_2 D.n ℝ) : ℝ := v ⬝ᵥ D.real_quadratic_operator y *ᵥ v
def growth_param_conditions : Prop := ∃ ω ∈ commutant_of_lie_element D, ∀ q : ℚ, ω ≠ q • 1
def exists_good_structure_data : Prop := ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.root_data_structure D.L J E A ⊤),
  Lie.matrix_entrywise_bounded_analytic E ∧ P.normalization_structure ∧ Aᵀ = A ∧ 2 ≤ r
structure involutive_structure (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) : Prop where
  exists_decomposition : irreducibility_and_nonzero D ∧ growth_param_conditions D ∧ exists_good_structure_data D ∧ y ∈ D.X
  inv : ∀ i, D.matroid_isomorphism D (t i) ∧ t i * t i = 1 ∧ (∀ ω ∈ commutant_of_lie_element D, ω * t i = t i * ω) ∧ integrality_conditions_main (t i) y = y
  tr : ∀ v ∈ D.pp y, (∀ i, integrality_conditions_main (t i) v = -v) → v = 0
  nd : ∀ i, ∃ P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), P ≠ 0 ∧ P * P = P ∧ ∀ W : Submodule ℝ (vec_2 D.n ℝ),
    (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, integrality_conditions_main (t i) v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥
structure algebra_homomorphism_data (t : sq_matrix D.n ℚ) (H : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : vec_2 D.n ℝ) : Prop where
  hom : irreducibility_and_nonzero H ∧ φ.rank = H.n ∧ ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ c *ᵥ int_to_rat_coe (φ *ᵥ x) = 0
  g_S_bound : (fun x => integrality_conditions_main φ x + c) '' H.X = symplectic_structure D (over_morphism_component_properties t)
  exists_commute : (∀ ω ∈ commutant_of_lie_element D, ∃ ω' ∈ commutant_of_lie_element H, ω * φ = φ * ω') ∧ ∀ ω' ∈ commutant_of_lie_element H, ∃ ω ∈ commutant_of_lie_element D, ω * φ = φ * ω'
  transpose_relation : ∃ q : ℚ, 0 < q ∧ φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ
variable {D} {m k : ℕ} (ρ : Fin D.n → sq_matrix m ℚ) (ψ a : sq_matrix m ℚ)
def complex_matrix_linear_combination (x : vec_2 D.n ℂ) : sq_matrix m ℂ := ∑ i, x i • map_ofReal_formula (ρ i)
def commutes_with_all_tovs (φ : Matrix (Fin D.n) (Fin k) ℚ) : Set (sq_matrix m ℂ) :=
  {c | c * map_ofReal_formula a = map_ofReal_formula a * c ∧ ∀ x, c * complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ x) = complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ x) * c}
structure good_action_structure (y : vec_2 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : sq_matrix m ℚ) : Prop where
  auxiliary_implication_spectral_bounds_and_nilpotency : e * e = e ∧ eᵀ * ψ = ψ * e ∧ map_ofReal_formula e ∈ commutes_with_all_tovs ρ a φ ∧ ∀ x, complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ x) * map_ofReal_formula e = 0 → x = 0
  iso : ∀ c ∈ commutes_with_all_tovs ρ a φ, map_ofReal_formula e * c * map_ofReal_formula e * complex_matrix_linear_combination ρ (unit_conjugate y) = complex_matrix_linear_combination ρ (unit_conjugate y) * (map_ofReal_formula e * c * map_ofReal_formula e)
  ext : ∃ Ψ : sq_matrix m (MvPolynomial (Fin m × Fin m) ℚ), ∀ g G : sq_matrix m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * map_ofReal_formula ψ * g = map_ofReal_formula ψ → g * (1 - map_ofReal_formula e) = 1 - map_ofReal_formula e → (∀ c ∈ commutes_with_all_tovs ρ a φ, map_ofReal_formula e * c * map_ofReal_formula e * g = g * (map_ofReal_formula e * c * map_ofReal_formula e)) →
    (∀ p ∈ Algebra.adjoin ℂ {map_ofReal_formula a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * map_ofReal_formula e = g * map_ofReal_formula e ∧
      Gᵀ * map_ofReal_formula ψ * G = map_ofReal_formula ψ ∧ (∀ c ∈ commutes_with_all_tovs ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * complex_matrix_linear_combination ρ x = complex_matrix_linear_combination ρ x' * G) ∧
      ∀ x, ∃ x', G * complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ x) = complex_matrix_linear_combination ρ (map_ofReal_formula φ *ᵥ x') * G
structure quaternion_structure (y : vec_2 D.n ℝ) (z : sq_matrix m ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (e : Fin 2 → sq_matrix m ℚ) : Prop where
  cut : involutive_structure D y t
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0
  eventually_bounded_equiv : ∀ c : sq_matrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  exists_commute : ∀ i (c : sq_matrix m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  gen : ∃ p ∈ Algebra.adjoin ℝ {over_morphism_component_properties a}, p ≠ 0 ∧ p * p = p ∧ ∀ (h : Fin 2 → sq_matrix D.n ℝ) (A : Fin 2 → sq_matrix m ℝ),
    (∀ i, h i ∈ height_growth_structure D ∧ h i * over_morphism_component_properties (t i) = over_morphism_component_properties (t i) * h i ∧ IsUnit (A i) ∧ A i * over_morphism_component_properties a = over_morphism_component_properties a * A i ∧
      ∀ j, A i * over_morphism_component_properties (ρ j) = (∑ l, h i l j • over_morphism_component_properties (ρ l)) * A i) →
    (over_morphism_component_properties (e 0) * p).rank ≤ (over_morphism_component_properties (e 1) * (A 1)⁻¹ * A 0 * over_morphism_component_properties (e 0) * p).rank + 2
  sub : ∀ i, ∃ H φ c y' t', algebra_homomorphism_data D (t i) H φ c ∧ involutive_structure H y' t' ∧ ∀ j, ∃ H' φ' c' e', algebra_homomorphism_data H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ commutes_with_all_tovs ρ a φ, b * map_ofReal_formula e' = map_ofReal_formula e' * b) ∧ good_action_structure ρ ψ a (integrality_conditions_main φ y' + c) (φ * φ') e'
end
def main_hypothesis_bundle_derivations_valuations_frobenius (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) : Prop := ∃ m ρ ψ a z e, quaternion_structure (m := m) ρ ψ a y z t e
def exists_good_decomposition_basis_existence_decomposition (D : data_bundle_almost_complex_lattice_automorphic) : Prop := ∃ y t, main_hypothesis_bundle_derivations_valuations_frobenius D y t
def all_decomposable : Prop := ∀ D, irreducibility_and_nonzero D → growth_param_conditions D → exists_good_structure_data D → exists_good_decomposition_basis_existence_decomposition D

section
variable (D : data_bundle_almost_complex_lattice_automorphic)
def filtration_pair (Γ : Subgroup (gl_int D.n)) (Y : ℕ) : Prop := Γ ≤ D.tag_of 3 ∧ 0 < Γ.relIndex (D.tag_of 3) ∧ Γ.relIndex (D.tag_of 3) ≤ Y
def cell_lifting_data (l : sq_matrix D.n ℚ) (f : vec_2 D.n ℝ → ℂ) : Prop := D.smooth_decay_condition f ∧ ∃ (C : ℝ) (j : ℕ), ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j
def poly_degree_bound_structure (Γ : Subgroup (gl_int D.n)) (l : sq_matrix D.n ℚ) (k : ℕ) (f : vec_2 D.n ℝ → ℂ) : Prop := cell_lifting_data D l f ∧
  ∀ γ ∈ Γ, map_int_to_rat γ * l = l * map_int_to_rat γ → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), f (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f y
def admissible_automorphism (B : ℕ) (α : sq_matrix D.n ℚ) : Prop := D.matroid_isomorphism D α ∧ over_morphism_component_properties α ∈ height_growth_structure D ∧ denominators_bounded_by B α
def morphism_data_spectral_diophantine_framework (B : ℕ) (t l : sq_matrix D.n ℚ) : Prop := ∃ α, admissible_automorphism D B α ∧ l * α = α * t
def contraction_condition_matrix_determinant_diophantine_approximation (y : vec_2 D.n ℝ) (t : Fin 2 → sq_matrix D.n ℚ) (η : ℝ) (B : ℕ) (l : Fin 2 → sq_matrix D.n ℚ) (x : vec_2 D.n ℝ) : Prop := multiplicative_submultiplicative D B x ∧
  (∀ i, integrality_conditions_main (l i) x = x) ∧ ∃ h ∈ height_growth_structure D, ∀ i v, evaluation_norm_bound D (h *ᵥ y) ((over_morphism_component_properties (l i) * h - h * over_morphism_component_properties (t i)) *ᵥ v) ≤ η * evaluation_norm_bound D y v
def Span {r : ℕ} (A : Set (vec_2 D.n ℝ)) (P : (vec_2 D.n ℝ → ℂ) → Prop) (z : vec_2 D.n ℝ → Fin r → ℂ) : Prop :=
  (∀ i, P (z · i)) ∧ ∀ f, P f → ∃ b, ∀ y ∈ A, f y = b ⬝ᵥ z y
end
def uniform_bound_with_transfer (R : ∀ D : data_bundle_almost_complex_lattice_automorphic, vec_2 D.n ℝ → (Fin 2 → sq_matrix D.n ℚ) → Prop) {T : Type} (Q : T → Prop)
    (P : ℕ → T → ∀ D : data_bundle_almost_complex_lattice_automorphic, ℕ → vec_2 D.n ℝ → (Fin 2 → sq_matrix D.n ℚ) → Prop) : Prop := ∀ D₀ y₀ t₀, R D₀ y₀ t₀ → ∀ n, ∃ c τ, Q τ ∧
  ∀ D ι X t, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → P c τ D X (integrality_conditions_main ι y₀) t
abbrev simplified_uniform_bound (P : ℕ → ∀ D : data_bundle_almost_complex_lattice_automorphic, ℕ → vec_2 D.n ℝ → (Fin 2 → sq_matrix D.n ℚ) → Prop) : Prop :=
  uniform_bound_with_transfer involutive_structure (fun _ : Unit => True) fun c _ => P c
def uniform_property_wrapper (P : ℕ → data_bundle_almost_complex_lattice_automorphic → ℕ → Prop) : Prop := ∀ n, ∃ c : ℕ, ∀ (D : data_bundle_almost_complex_lattice_automorphic) (X : ℕ), D.n ≤ n → irreducibility_and_nonzero D → |(transpose_relation D.L ℤ).det| ≤ X → P c D X

def joint_property_prop : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (α : sq_matrix D.n ℚ) (q : ℕ), irreducibility_and_nonzero D → exists_good_structure_data D ∨ (∃ D₀ ι X, irreducibility_and_nonzero D₀ ∧ exists_good_structure_data D₀ ∧ theta_functoriality D₀ D ι X X) →
  D.matroid_isomorphism D α → q.Coprime 3 → (∀ i j, ((α - 1) i j / 3).den ∣ q) → over_morphism_component_properties α ∈ height_growth_structure D
def bounded_element_approximation : Prop := simplified_uniform_bound fun c D X y₀ _ => ∀ Z y, section_data D Z y → ∃ α, admissible_automorphism D ((X + Z + 2) ^ c) α ∧ compatible_subring_structure D 1 (integrality_conditions_main α y₀) y
def bounded_element_norm_inequality : Prop := simplified_uniform_bound fun c D X y₀ _ => ∀ Z, ∀ h ∈ height_growth_structure D, section_data D Z (h *ᵥ y₀) → ∃ α, admissible_automorphism D ((X + Z + 2) ^ c) α ∧
  ∀ v, Z * evaluation_norm_bound D (h *ᵥ y₀) ((over_morphism_component_properties α - h) *ᵥ v) ≤ evaluation_norm_bound D y₀ v
def fixed_point_approximation_matrix_determinant_diophantine_approximation : Prop := uniform_property_wrapper fun c D X => ∀ (B : ℕ) (l : Fin 2 → sq_matrix D.n ℚ) x, 0 < B → (∀ i, D.matroid_isomorphism D (l i) ∧ denominators_bounded_by B (l i) ∧
  integrality_conditions_main (l i) x = x) → section_data D B x → ∃ x', multiplicative_submultiplicative D ((X + B + 2) ^ c) x' ∧ compatible_subring_structure D (1 / B) x' x ∧ ∀ i, integrality_conditions_main (l i) x' = x'
def property_with_bound : Prop := uniform_property_wrapper fun c D X => ∀ Γ Y B, filtration_pair D Γ Y → ∃ s : Finset (sq_matrix D.n ℚ × vec_2 D.n ℝ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ l x, D.matroid_isomorphism D l → denominators_bounded_by B l → integrality_conditions_main l x = x → section_data D B x → ∃ γ ∈ Γ, ∃ p ∈ s, p.1 * map_int_to_rat γ = map_int_to_rat γ * l ∧ integrality_conditions_main p.1 p.2 = p.2 ∧
    compatible_subring_structure D (1 / B) p.2 (multiplicative_action_instance γ x)
def weighted_l1_ball : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, uniform_property_wrapper fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯, X + 2 ≤ T ∧
  T ≤ (X + 2) ^ c ∧ ∃ y₁, section_data D T y₁ ∧ ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → vec_2 D.n ℝ) (h : vec_2 D.n ℝ),
    Lie.symplectic_change_of_basis D.L y₁ h τ κ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁ ∧ (∀ j, C * Real.log T ≤ τ j) ∧
    (∀ t, matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (over_morphism_component_properties t) → denominators_bounded_by T t → integrality_conditions_main t y = y → integrality_conditions_main t h = h) ∧ ∀ μ : ℝ, ∃ S : Set (vec_2 D.n ℤ),
      (∀ v ∈ S, evaluation_norm_bound D y₁ (int_to_rat_coe (cast_vec_int_to_rat v)) ≤ T) ∧ ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν =
        Submodule.span ℝ ((fun v => int_to_rat_coe (cast_vec_int_to_rat v)) '' S)
def step_5_property : Prop := uniform_property_wrapper fun c D X => ∀ Γ Y l (B k κ : ℕ) f, filtration_pair D Γ Y → D.matroid_isomorphism D l → l * l = 1 → denominators_bounded_by B l → 0 < k → poly_degree_bound_structure D Γ l k f →
  (∀ y ∈ symplectic_structure D (over_morphism_component_properties l), p_adic_norm_formula D k f y ≤ 1) → ∀ y ∈ symplectic_structure D (over_morphism_component_properties l), ¬ section_data D ((X + Y + B + k + κ + 2) ^ c) y → p_adic_norm_formula D k f y ≤ Real.exp (-κ)
def good_data : Prop := uniform_property_wrapper fun c D X => ∀ (Z k : ℕ) y (b : ℂ) (ℓ : vec_2 D.n ℂ →L[ℂ] ℂ), section_data D Z y → (X + Z + 2) ^ c ≤ k → ‖b‖ ≤ 1 →
  (∀ v, ‖ℓ v‖ ^ 2 ≤ ‖star v ⬝ᵥ (D.real_quadratic_operator y).map ofReal *ᵥ v‖) → ∃ f, D.symplectic_change_of_basis 3 k f ∧ (∀ x ∈ D.X, p_adic_norm_formula D k f x ≤ c) ∧
    ∀ x, compatible_subring_structure D (1 / k) x y → ‖f x * D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component D y) x ^ k / √(matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D y ^ k) - b - ℓ (D.co y x)‖ ≤ 1 / k ^ 3
def existence_of_spanning_family_with_growth_bound : Prop := uniform_property_wrapper fun c D X => ∀ M, 0 < M → 3 ∣ M → ∃ w r, 0 < w ∧ w ≤ (X + M + 2) ^ c ∧ ∃ z : vec_2 D.n ℝ → Fin r → ℂ,
  (∀ i, D.symplectic_change_of_basis M w (z · i)) ∧ ∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k
def frame_orthogonality_property : Prop := uniform_property_wrapper fun c D _ => ∀ M w (s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.symplectic_change_of_basis M w (s · i)) →
  (∀ k f, D.symplectic_change_of_basis M (w * k) f → Int D.X Set.univ k f s) → ∀ k, c * w ≤ k → ∀ y ∈ D.X, ∀ g, D.smooth_decay_condition g → ∃ f, D.symplectic_change_of_basis M k f ∧ shift_le_out D k f ∧
    f y = g y ∧ (∀ v, D.pm D.y₀ *ᵥ v = v → prime_span_is_prime D v f y = prime_span_is_prime D v g y) ∧
    ∀ x ∈ D.X, matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (s x) (s y) → f x = 0 ∨ ∃ γ ∈ D.tag_of M, x = multiplicative_action_instance γ y
def divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation : Prop := ∀ D Γ Y k k' f g φ, irreducibility_and_nonzero D → growth_param_conditions D → filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 (k + k') f → poly_degree_bound_structure D Γ 1 k' g → (∃ y ∈ D.X, g y ≠ 0) →
  D.smooth_decay_condition φ → (∀ y ∈ D.X, f y = φ y * g y) → poly_degree_bound_structure D Γ 1 k φ
def rank_transfer_property : Prop := ∀ D₀, irreducibility_and_nonzero D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X Γ Y k j (f : Fin j → vec_2 D.n ℝ → ℂ), irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X →
  filtration_pair D Γ Y → (∀ i, poly_degree_bound_structure D Γ 1 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ (X + 2) ^ c * Y * (k + 1) ^ derivation_as_end D
def extension_rank_statement : Prop := ∀ w₀, 0 < w₀ → simplified_uniform_bound fun c D X _ _ => ∀ M, 0 < M → 3 ∣ M → ∃ w, w₀ ∣ w ∧ ∀ r (z : vec_2 D.n ℝ → Fin r → ℂ),
  LinearIndependent ℂ (fun i (y : D.X) => z y i) → Span D D.X (D.symplectic_change_of_basis M w) z → embedding_data_automorphic_transfer_framework D M w z ((X + M + 2) ^ c)
def product_evaluation_bound_matrix_determinant_diophantine_approximation : Prop := ∀ e, ∃ c : ℕ, ∀ (f g : (Fin e → ℂ) → ℂ) (p q : Fin e → ℂ), DifferentiableOn ℂ f (Metric.ball 0 5) →
  DifferentiableOn ℂ g (Metric.ball 0 5) → (∀ x ∈ Metric.ball 0 5, ‖f x‖ ≤ 1 ∧ ‖g x‖ ≤ 1) → ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    ∃ x, ‖x‖ ≤ 1 ∧ ‖f p * g q‖ ^ c ≤ ‖f x * g x‖
def adjoin_power_membership : Prop := ∀ e > 0, ∃ c : ℕ, ∀ (L : Type) [Field L] (j : MvPolynomial (Fin (e + 1)) ℂ →+* L) (u ψ : L) (δ k₀ ρ m K : ℕ)
  (I : Submodule ℂ (MvPolynomial (Fin (e + 1)) ℂ)), Function.Injective j → u ≠ 0 → E.p_adic_condition j k₀ u → (∀ x : Fin (δ + 1) → L,
    ∃ b : Fin (δ + 1) → MvPolynomial (Fin (e + 1)) ℂ, b ≠ 0 ∧ ∑ i, j (b i) * x i = 0) → I ≤ homogeneousSubmodule _ ℂ K →
  (K + e).choose e * K ≤ Module.finrank ℂ I * K + ρ * K ^ e → (δ + k₀ + ρ + 2) ^ c ≤ m → m ≤ K →
  (∀ P ∈ I, j.IsIntegralElem (j P * u * ψ ^ m)) → j.IsIntegralElem ψ
def vanishing_on_orbit_implies_zero : Prop := simplified_uniform_bound fun c D X _ t => ∀ Γ Y k B f, filtration_pair D Γ Y → (X + Y + k + 2) ^ c ≤ B → poly_degree_bound_structure D Γ 1 k f →
  (∀ l y, morphism_data_spectral_diophantine_framework D B (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → f y = 0) → ∀ y ∈ D.X, f y = 0
def vanishing_on_threshold_implies_zero : Prop := uniform_property_wrapper fun c D X => ∀ Γ Y k f, filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 k f → (∀ y, multiplicative_submultiplicative D ((X + Y + k + 2) ^ c) y → f y = 0) →
  ∀ y ∈ D.X, f y = 0
def subring_sup_etale_patching : Prop := ∀ η > 0, simplified_uniform_bound fun c D X y₀ t => ∀ Γ Y k B (f : Fin 2 → sq_matrix D.n ℚ → vec_2 D.n ℝ → ℂ), filtration_pair D Γ Y →
  (X + Y + k + 2) ^ c ≤ B → (∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → cell_lifting_data D l (f i l) ∧ ∀ γ ∈ Γ, ∀ y ∈ symplectic_structure D (over_morphism_component_properties l),
    f i (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * f i l y) →
  (∀ l x, (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i)) → contraction_condition_matrix_determinant_diophantine_approximation D y₀ t η (B ^ c) l x → f 0 (l 0) x = f 1 (l 1) x) →
    ∃ u, poly_degree_bound_structure D Γ 1 k u ∧ ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → Set.EqOn u (f i l) (symplectic_structure D (over_morphism_component_properties l))
def quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∃ c : ℕ, ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, ∀ (B : ℝ) (N : ℕ), 0 ≤ B → 0 < N → nonvanishing_up_to_scalar B (matrix_quadratic_form_bounds.rational_theta_series M τ) →
  nonvanishing_up_to_scalar ((B + N + 2) ^ c) (matrix_quadratic_form_bounds.rational_theta_series (M * N) τ) ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ i j, (α i j).den ∣ N) →
    nonvanishing_up_to_scalar ((B + N + 2) ^ c) (Sum.elim (fun i => matrix_quadratic_form_bounds.rational_theta_series M (matrix_quadratic_form_bounds.mobius_transform_matrix_quadratic_form_bounds α τ) i ^ 2)
      fun i => ((map_ofReal_formula α).toBlocks₂₁ * τ + (map_ofReal_formula α).toBlocks₂₂).det * matrix_quadratic_form_bounds.rational_theta_series M τ i ^ 2)
def submodule_membership_bound_matrix_determinant_diophantine_approximation : Prop := ∀ g, matrix_quadratic_form_bounds.chain_threshold_structure fun M => ∃ c : ℕ, ∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, ∀ (N : ℕ) (U : Set (matrix_quadratic_form_bounds.matrix_over g ℤ)),
  (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧ matrix_quadratic_form_bounds.cast_to_complex τ * A.map Int.cast = A.map Int.cast * matrix_quadratic_form_bounds.cast_to_complex τ ∧
    -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ N) →
  matrix_quadratic_form_bounds.cast_to_complex τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U) → nonvanishing_up_to_scalar ((N + 2) ^ c) (matrix_quadratic_form_bounds.rational_theta_series M τ)
def diagonalization_of_integer_matrices : Prop := ∀ m, ∃ c r : ℕ, 0 < r ∧ ∀ (β : sq_matrix m ℤ) (N : ℕ), (∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x.im = 0 ∧
  0 < x.re ∧ x.re ≤ N) → ∃ (T : sq_matrix r (Polynomial ℤ)) (q : ℕ), 0 < q ∧ q ≤ (N + 2) ^ c ∧ Tᵀ = T ∧
    (∀ i j, (T i j).natDegree ≤ c ∧ ∀ s, |(T i j).coeff s| ≤ (N + 2) ^ c) ∧
    (T * T).map (Polynomial.aeval β) = diagonal fun _ => q ^ 2 • β
def transfer_of_structure_between_domains : Prop := ∀ D₀ t₀ H₀ φ₀ c₀, irreducibility_and_nonzero D₀ → exists_good_structure_data D₀ → D₀.matroid_isomorphism D₀ t₀ → t₀ * t₀ = 1 →
  algebra_homomorphism_data D₀ t₀ H₀ φ₀ c₀ → ∀ n, ∃ c p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ D ι X t Γ Y B α l, irreducibility_and_nonzero D →
  D.n ≤ n → theta_functoriality D₀ D ι X X → root_system_parameters D ι (fun _ => t₀) (fun _ => t) → filtration_pair D Γ Y → admissible_automorphism D B α → l * α = α * t → ∃ H φ ι' Γ', ∃ j : vec_2 H.n ℝ → ℂ,
    algebra_homomorphism_data D l H φ (integrality_conditions_main (α * ι) c₀) ∧ denominators_bounded_by 1 φ ∧ φ * ι' = α * ι * φ₀ ∧ theta_functoriality H₀ H ι' ((X + B + 2) ^ c) ((X + B + 2) ^ c) ∧
    filtration_pair H Γ' ((X + Y + B + 2) ^ c) ∧ (∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, map_int_to_rat γ * φ = φ * map_int_to_rat γ' ∧ map_int_to_rat γ * l = l * map_int_to_rat γ) ∧
    (∀ y ∈ H.X, j y ≠ 0 ∧ ∀ B', (multiplicative_submultiplicative H B' y → multiplicative_submultiplicative D ((X + B + B' + 2) ^ c) (integrality_conditions_main φ y + integrality_conditions_main (α * ι) c₀)) ∧
      (multiplicative_submultiplicative D B' (integrality_conditions_main φ y + integrality_conditions_main (α * ι) c₀) → multiplicative_submultiplicative H ((X + B + B' + 2) ^ c) y)) ∧ ∀ k f', poly_degree_bound_structure H Γ' 1 (q * k) f' ↔
        H.smooth_decay_condition f' ∧ ∃ f, poly_degree_bound_structure D Γ l (p * k) f ∧ ∀ y ∈ H.X, f' y = j y ^ k * f (integrality_conditions_main φ y + integrality_conditions_main (α * ι) c₀)
def existence_of_galois_span_family : Prop := uniform_bound_with_transfer main_hypothesis_bundle_derivations_valuations_frobenius (fun τ : ℕ × ℝ => 0 < τ.1 ∧ 0 < τ.2) fun c τ D X y₀ t => ∃ fr : Fin 2 → sq_matrix D.n ℚ → vec_2 D.n ℝ → ℂ,
  (∀ B l x, (∀ i, morphism_data_spectral_diophantine_framework D B (t i) (l i)) → contraction_condition_matrix_determinant_diophantine_approximation D y₀ t τ.2 B l x → nonvanishing_up_to_scalar ((X + B + 2) ^ c) fun i => fr i (l i) x) ∧
  ∀ i B l, morphism_data_spectral_diophantine_framework D B (t i) l → (∀ y, integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.tag_of 3, nonvanishing_up_to_scalar ((X + B + 2) ^ c)
      ![fr i (map_int_to_rat γ * l * map_int_to_rat γ⁻¹) (multiplicative_action_instance γ y), D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ τ.1 * fr i l y]) ∧
    ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : vec_2 D.n ℝ → Fin r → ℂ,
      Span D (symplectic_structure D (over_morphism_component_properties l)) (poly_degree_bound_structure D (D.tag_of M) l (τ.1 * k)) φ ∧ ∀ B', ∀ y, integrality_conditions_main l y = y → multiplicative_submultiplicative D B' y →
        nonvanishing_up_to_scalar ((X + B + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ y)
def linear_independence_span_bound : Prop := uniform_bound_with_transfer main_hypothesis_bundle_derivations_valuations_frobenius (fun w₀ : ℕ => 0 < w₀) fun c w₀ D X _ t => ∀ M w B, 0 < M → 3 ∣ M → w₀ ∣ w →
  ∃ (r : ℕ) (z : vec_2 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.symplectic_change_of_basis M w) z ∧
    ∀ l y, morphism_data_spectral_diophantine_framework D B (t 0) l → integrality_conditions_main l y = y → multiplicative_submultiplicative D B y → z y ≠ 0 → nonvanishing_up_to_scalar ((X + M + w + B + 2) ^ c) (z y)
def theta_condition (S : zeta_measure_structure) : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M w r (z : vec_2 D.n ℝ → Fin r → ℂ) Δ A B, growth_param_conditions D → embedding_data_automorphic_transfer_framework D M w z Δ →
  Span D D.X (D.symplectic_change_of_basis M w) z → is_zariski_dense_subset D M (2 * w) A → (∀ y ∈ A, D.sd y = 0 ∧ nonvanishing_up_to_scalar B (z y)) → definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) z
def algebraic_closure : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), 0 < k' → structure_ambient_group_axioms X B k a b → ((∀ i, structure_ambient_group_axioms X B' k' (b · i) c) → structure_ambient_group_axioms X (B + k * B') (k * k') a c) ∧
    structure_ambient_group_axioms X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ structure_ambient_group_axioms X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, bounded_integral_element_conjecture_hypothesis_coercions B' d → structure_ambient_group_axioms X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, structure_ambient_group_axioms X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def transcendence_flatness_framework : Prop := ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [CharZero K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]
  (π : A) (σ : Type) [DecidableEq σ] (m : ℕ) (T : (σ →₀ ℕ) → L →+ L), Irreducible π → T 0 = AddMonoidHom.id L →
  (∀ ν, ν.degree ≤ m → (∀ f g, T ν (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ν, T p.1 f * T p.2 g) ∧
    ∀ a, IsIntegral A (T ν (algebraMap A L a))) → ∀ f ν, ν.degree ≤ m → IsIntegral A f →
    IsIntegral A ((Module.finrank K L * algebraMap A L π) ^ (2 * ν.degree - 1) * T ν f)
def transfer_property_matrix_determinant_diophantine_approximation : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (X : ℕ), D.n ≤ n → irreducibility_and_nonzero D → irreducibility_and_nonzero D' → |(transpose_relation D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : data_bundle_almost_complex_lattice_automorphic, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, theta_functoriality D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.matroid_isomorphism D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, irreducibility_and_nonzero p.1 ∧ p.1.n = D.n ∧ theta_functoriality D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, root_system_parameters p.1 p.2 t' t → morphism_data_spectral_diophantine_framework D' B (t' 0) l' →
      integrality_conditions_main l' y = y → multiplicative_submultiplicative D' B y → ∃ l, morphism_data_spectral_diophantine_framework p.1 ((X + B + 2) ^ c) (t 0) l ∧ integrality_conditions_main l (integrality_conditions_main p.2 y) = integrality_conditions_main p.2 y ∧
        multiplicative_submultiplicative p.1 ((X + B + 2) ^ c) (integrality_conditions_main p.2 y)) ∧ ∃ j, D'.smooth_decay_condition j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, embedding_data_automorphic_transfer_framework p.1 M w z Δ →
        (∀ i, D'.symplectic_change_of_basis M (e * w) fun y => j y ^ w * z (integrality_conditions_main p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.symplectic_change_of_basis M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (integrality_conditions_main p.2 y)
def parametric_transfer_property (S : zeta_measure_structure) : Prop := ∀ D₀, exists_good_decomposition_basis_existence_decomposition D₀ → ∀ n, ∃ (c : ℕ) (r : data_bundle_almost_complex_lattice_automorphic → ℕ → ℕ)
  (z : ∀ D M, vec_2 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, irreducibility_and_nonzero D → D.n ≤ n → theta_functoriality D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, embedding_data_automorphic_transfer_framework D M w (z D M) ((X + 2) ^ c) ∧ definable_by_bounded_degree_polynomials D M w ((S.C D).θ M) (z D M)) ∧
  (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, refined_local_solution_data D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
  ∀ D' ι' M', irreducibility_and_nonzero D' → theta_functoriality D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions ((X + Real.log N + 2) ^ c) d ∧ ∀ α, theta_functoriality D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.smooth_decay_condition j ∧ paired_relation_structure D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (integrality_conditions_main α y)) (z D' M')
def decomposition_implies_main_goals : Prop := algebraic_group_decomposition.lie_algebra_standardizable → algebraic_group_decomposition.definable_lattice_transfer → algebraic_group_decomposition.prime_field_extension → algebraic_group_decomposition.structural_axioms → algebraic_group_decomposition.product_in_number_field → algebraic_group_decomposition.diagonalization_by_weight_action_algebraic_group_decomposition_3 → joint_property_prop
def corollary_one_implication : Prop := E.arc_relation_property → algebraic_group_decomposition.lie_algebra_standardizable → algebraic_group_decomposition.definable_lattice_transfer → algebraic_group_decomposition.linear_recurrence_and_polynomial_bounds → algebraic_group_decomposition.hat_predicate → algebraic_group_decomposition.approximation_by_submonoid_closure → joint_property_prop → property_with_bound → bounded_element_approximation
def corollary_two_implication : Prop := E.arc_relation_property → algebraic_group_decomposition.lie_algebra_standardizable → algebraic_group_decomposition.approximation_by_submonoid_closure → joint_property_prop → bounded_element_approximation → bounded_element_norm_inequality
def lie_decomposition_implies_decay_bound : Prop := weighted_l1_ball → step_5_property
def implication_to_matrix_determinant_diophantine_approximation : Prop := weighted_l1_ball → property_with_bound → existence_of_spanning_family_with_growth_bound
def jordan_decomposition_implies_divisibility : Prop := algebraic_group_decomposition.is_bounded_matrix → divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation
def implication_to_analytic_homogeneous_polynomial_framework : Prop := weighted_l1_ball → existence_of_spanning_family_with_growth_bound → frame_orthogonality_property → step_5_property → number_field_height_bounds_2 → good_data → property_with_bound → E.quotient_ker_one_minus_sigma_mod_range → rank_transfer_property
def long_implication_chain_two_matrix_determinant_diophantine_approximation : Prop := weighted_l1_ball → existence_of_spanning_family_with_growth_bound → frame_orthogonality_property → divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation → rank_transfer_property → extension_rank_statement
def conjunction_implication : Prop := weighted_l1_ball → fixed_point_approximation_matrix_determinant_diophantine_approximation → property_with_bound → step_5_property → lipschitz_bound_statement → good_data → vanishing_on_threshold_implies_zero ∧ (bounded_element_norm_inequality → vanishing_on_orbit_implies_zero)
def long_hypothesis_chain_1 : Prop := joint_property_prop → bounded_element_norm_inequality → fixed_point_approximation_matrix_determinant_diophantine_approximation → property_with_bound → one_step_reduction → lipschitz_bound_statement → weighted_l1_ball → step_5_property → number_field_height_bounds_2 → good_data → rank_transfer_property → extension_rank_statement → product_evaluation_bound_matrix_determinant_diophantine_approximation → adjoin_power_membership → subring_sup_etale_patching
def short_implication_chain_three_hypotheses : Prop := joint_property_prop → property_with_bound → weighted_l1_ball → transfer_of_structure_between_domains
def long_hypothesis_chain_2 : Prop := joint_property_prop → quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation → submodule_membership_bound_matrix_determinant_diophantine_approximation → diagonalization_of_integer_matrices → transfer_of_structure_between_domains → fixed_point_approximation_matrix_determinant_diophantine_approximation → property_with_bound → weighted_l1_ball → rank_transfer_property → divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation → vanishing_on_threshold_implies_zero → vanishing_on_orbit_implies_zero → subring_sup_etale_patching → null_space_span_bound_patching_and_fixed_points → definable_lattice_transfer → existence_of_galois_span_family
def medium_hypothesis_chain_1 : Prop := joint_property_prop → property_with_bound → weighted_l1_ball → vanishing_on_orbit_implies_zero → subring_sup_etale_patching → existence_of_galois_span_family → null_space_span_bound_patching_and_fixed_points → linear_independence_span_bound
def universal_conclusion_with_three_hypotheses : Prop := lie_lattice_transfer_property_matrix_quadratic_form_bounds → sl2_decomposition_existence → divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation → ∀ S, theta_condition S
def simple_two_prop_implication : Prop := transcendence_flatness_framework → dual_galois_extension_property
def goal_g : Prop := ∀ S, extension_rank_statement → vanishing_on_orbit_implies_zero → linear_independence_span_bound → theta_condition S → cross_domain_galois_bound S → algebraic_closure → lam_power_invariance_axioms → weight_distribution_existence → comparison_with_auxiliary_multiplier → lift_property_through_extension → transfer_property_matrix_determinant_diophantine_approximation → parametric_transfer_property S

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
