import Proofs.quadratic_form_bounds_7

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def differentiable_on_matrix_subset (u : triplet_structure g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ symm_implies g}
structure bounded_homogeneous_function_structure (M b : ℕ) (u : triplet_structure g → ℂ) : Prop where
  jet_implies : differentiable_on_matrix_subset u
  inv : ∀ τ ∈ symm_implies g, ∀ τ' ∈ symm_implies g, ∀ s : ℂ, rational_theta_series M τ' = s • rational_theta_series M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ symm_implies g, ‖u τ‖ ≤ C * ‖rational_theta_series M τ‖ ^ b
def Z_F_family (M : ℕ) (T : Finset (separating_model_data g M)) (τ : triplet_structure g) : ℂ := ∏ i ∈ T, rational_theta_series M τ i
def dense_subfield_structure_def (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (matrix_over g ℝ)) (J₀ : matrix_over g ℝ), ∃ R : ℝ,
  ∀ τ : triplet_structure g, hermite_reduction_conditions c τ → cast_to_complex τ - J₀ ∈ U → R ≤ sum_of_diagonal_imaginary_parts τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    multiplicative_map_preserves_nilpotent S ∈ U ∧ η * sum_of_diagonal_imaginary_parts τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ hermite_reduction_conditions c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def filtration_pair (g M : ℕ) (𝒯 : Finset (Finset (separating_model_data g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ symm_implies g, ∃ γ : multiplicative_submultiplicative g, hermite_reduction_conditions c (multiplicative_action_instance γ.1 τ)) ∧ dense_subfield_structure_def g c c' η ∧ Base g M c' 𝒯
def self_referential_minimal_divisor_alt : Prop := ∀ g, chain_threshold_structure fun M => ∃ 𝒯, filtration_pair g M 𝒯
structure refined_local_solution_data (X : Set (triplet_structure g)) (τ₀ : triplet_structure g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → triplet_structure g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  jet_implies : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  g_S_bound : Φ '' D = X
  inv : ∃ Ψ : triplet_structure g → Fin m → ℂ, ContinuousOn Ψ (symm_implies g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  derivative_injectivity : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def span_membership_set {κ : Type} (b : κ → ℕ) (u : κ → triplet_structure g → ℂ) (X : Set (triplet_structure g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def bilinear_form_vanishing : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def implication_prop_a_matrix_quadratic_form_bounds : Prop := bilinear_form_vanishing → analytic_zariski_dense_extension
def tree_edge : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ dense_subfield_structure_def g c c' η
def chained_implication_b : Prop := divisibility_base_property → self_referential_property → tree_edge → self_referential_minimal_divisor_alt
def differential_order : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 →
  (∀ γ : multiplicative_submultiplicative g, γ ∈ lift_matrix_invariance g M ↔ ∀ τ ∈ symm_implies g, valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (rational_theta_series M (multiplicative_action_instance γ.1 τ))) ∧
  (lift_matrix_invariance g M).Normal ∧ (lift_matrix_invariance g M).FiniteIndex ∧ (∀ τ ∈ symm_implies g, rational_theta_series M τ ≠ 0) ∧
  (∀ (γ : multiplicative_submultiplicative g) W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) (multiplicative_action_instance γ.1 '' W)) ∧
  (∀ W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → jet_universe_contains_special_set (lift_matrix_invariance g M) W = W) ∧
  (∀ (γ : multiplicative_submultiplicative g), ∀ τ ∈ symm_implies g, ‖rational_theta_series M (multiplicative_action_instance γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖rational_theta_series M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (separating_model_data g M) ℂ), P.IsHomogeneous k → bounded_homogeneous_function_structure M k fun τ => eval (rational_theta_series M τ) P
def coeff_map_ideal_image : Prop := ∀ g (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∃ D Φ, refined_local_solution_data (shifted_set 𝔩 τ₀) τ₀ (product_height 𝔩 τ₀) D Φ
def prime_coprime_property : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def etale_subring_valuation : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ shifted_set 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : triplet_structure g → ℂ) (s : ℝ), bounded_homogeneous_function_structure M k u → 0 ≤ s →
    (∀ τ ∈ shifted_set 𝔩 τ₀, ‖Z_F_family M T τ ^ (k + 1) * u τ‖ ≤ s * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ shifted_set 𝔩 τ₀, τ ∈ jet_universe_contains_special_set (lift_matrix_invariance g M) K ∨
      ‖Z_F_family M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖rational_theta_series M τ‖ ^ (4 ^ g * (k + 1) + k)
def small_ball_polynomial_bound : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def height_bound_thue_siegel : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def rank_transfer_property : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (triplet_structure g), ↑E ⊆ shifted_set 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ product_height 𝔩 τ₀ ∧
    ∀ u, bounded_homogeneous_function_structure M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ shifted_set 𝔩 τ₀, u τ = 0
def holomorphic_approximation : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → triplet_structure g → ℂ), (∀ i, bounded_homogeneous_function_structure M (b i) (u i)) → (vanishingIdeal ℂ (span_membership_set b u (shifted_set 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (product_height 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (product_height 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (span_membership_set b u (shifted_set 𝔩 τ₀))
def jet_extension_local : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ symm_implies g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ symm_implies g, ε * ‖rational_theta_series M τ‖ ^ 4 ^ g ≤ ‖Z_F_family M T τ‖ → τ ∈ jet_universe_contains_special_set (lift_matrix_invariance g M) K
def chart_smoothness_and_injectivity : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (X : Set (triplet_structure g)) τ₀ m D Φ, X ⊆ symm_implies g → refined_local_solution_data X τ₀ m D Φ →
  (∀ u, differentiable_on_matrix_subset u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • rational_theta_series M (Φ (Fin.tail w))) 0)
def image_density_property : Prop := ∀ g M 𝒯, filtration_pair g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, compatible_tau_lie 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → triplet_structure g → ℂ), (∀ i, bounded_homogeneous_function_structure M (b i) (u i)) →
  let A := span_membership_set (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => rational_theta_series M τ i) u) (shifted_set 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def formal_implicit_function : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end matrix_quadratic_form_bounds
