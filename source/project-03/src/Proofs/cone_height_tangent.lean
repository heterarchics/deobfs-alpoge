module
public import Proofs.cone_witt_existence
public import Proofs.artin_hasse_p_derivative
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype Matrix

structure cone_polynomial_data (𝒞 : Cone) (g : ℕ) where
  E : Type
  [fintype : Fintype E]
  [decEq : DecidableEq E]
  D : (Fin g → E) → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  R : 𝒞.θ → E → E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  U : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ

attribute [instance] cone_polynomial_data.fintype cone_polynomial_data.decEq

def log_height_of_polynomial {σ F : Type} [Field F] [NumberField F] (ψ : MvPolynomial σ F) : ℝ :=
  logHeight fun m : ψ.support => ψ.coeff m

def bracket_ratio_sum_representation {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} (H : E → Fin g → F) (D : ℕ) (A : ℝ) : Prop :=
  ∀ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 → Ψ.IsHomogeneous D → A ≤ log_height_of_polynomial
    (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ : MvPolynomial (Fin (4 * g ^ 4) × E) F)

def gauss_norm {θ τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] (y : θ → F) (v : τ → θ → F) (I : Option τ → θ) : F :=
  (Matrix.of fun s t : Option τ => s.elim y v (I t)).det

def submatrix_det {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) (row : Fin k → E) : F :=
  (Matrix.of fun i j => N (row i) (col j)).det

def is_good_delta (p : ℕ) {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S)
    (δ : MvPolynomial ι ℤ → S) : Prop :=
  descent_data_frobenius_lifting.p_derivative_structure p (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom 1 δ ∧ ∀ G ∈ I, δ G = 0

namespace cone_polynomial_data
variable {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {S : Type} [CommRing S]

def is_open_point (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop := (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit (aeval x (𝓗.U α))

variable (𝒞) in
def busemann_retraction_structure (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop := ∀ G ∈ 𝒞.I, ∑ l, v l * aeval x (pderiv l G) = 0

def swap_properties (x : 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ) (v : 𝒞.θ ⊕ 𝒞.η → S) (e e' : 𝓗.E) : S :=
  ∑ c, aeval x (𝓗.R a e e' c) * v (.inl c)

def embed_option_sigma (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ : Fin g → 𝓗.E) (e : 𝓗.E) (j : Fin g) : S :=
  aeval x (𝓗.D (Function.update E₀ j e))

structure conditions (s : ℕ) : Prop where
  lattice_bounds_conjunction : card (𝒞.θ ⊕ 𝒞.η) + card 𝒞.Φ + card 𝓗.E + g + 𝒞.k₁ ≤ s
  triple_from_pair : (∀ f, main_estimates_and_descent s (𝒞.W f)) ∧ (∀ E, main_estimates_and_descent s (𝓗.D E)) ∧ (∀ a e e' c, main_estimates_and_descent s (𝓗.R a e e' c)) ∧
    ∀ α, main_estimates_and_descent s (𝓗.U α)
  generated : bounded_integral_presentation.mv_poly_approximation_relation s 𝒞.I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ bounded_univariate_poly_of_mv s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I

def entropy_admissibility : Prop := ∀ (F : Type) [Field F] [CharZero F] (x : 𝒞.θ ⊕ 𝒞.η → F), 𝓗.is_open_point x →
  (∀ E₀ E, aeval x (𝓗.D E₀) ^ g * aeval x (𝓗.D E) =
    aeval x (𝓗.D E₀) * (Matrix.of fun i j => 𝓗.embed_option_sigma x E₀ (E i) j).det) ∧
  (∀ E₀ i j, i ≠ j → 𝓗.embed_option_sigma x E₀ (E₀ i) j = 0) ∧ (∀ a e e', 𝓗.swap_properties x a x e e' = 0) ∧
  ∀ v, busemann_retraction_structure 𝒞 x v → ∀ a e e', 𝓗.swap_properties x a v e e' = 𝓗.swap_properties x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.swap_properties x a v e e' = x (.inl a) ^ 2 * 𝓗.swap_properties x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.swap_properties x a v e e' = ∑ j, 𝓗.embed_option_sigma x E₀ e j * 𝓗.swap_properties x a v (E₀ j) e'

structure labeling_data (k : Type) [Field k] where
  Label : Type
  const : Label → 𝒞.Φ → 𝓗.E → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k
  lin : Label → 𝒞.Φ → 𝓗.E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k

variable {𝓗} {k : Type} [Field k] (P : 𝓗.labeling_data k) [Algebra k S]

def labeling_data.branch_scalar (x : 𝒞.θ ⊕ 𝒞.η → S) (ξ : 𝒞.θ → S) (l : P.Label) (f : 𝒞.Φ) (e : 𝓗.E) : S :=
  aeval x (P.const l f e) + ∑ c, aeval x (P.lin l f e c) * ξ c

structure labeling_data.labeling_properties (p : ℕ) (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop where
  euler : ∀ l f e, ∑ c, aeval x (P.lin l f e c) * x (.inl c) ^ p = 0
  cross : ∀ δ, is_good_delta p 𝒞.I x δ → ∀ l f f' e, aeval x (𝒞.W f') ^ p * P.branch_scalar x (fun c => δ (X (.inl c))) l f e =
    aeval x (𝒞.W f) ^ p * P.branch_scalar x (fun c => δ (X (.inl c))) l f' e
  cramer : ∀ ξ l f e E₀, aeval x (𝓗.D E₀) ^ p * P.branch_scalar x ξ l f e =
    ∑ j, 𝓗.embed_option_sigma x E₀ e j ^ p * P.branch_scalar x ξ l f (E₀ j)
  flat : ∀ v, busemann_retraction_structure 𝒞 x v → ∀ a f E₀, IsUnit (x (.inl a) * aeval x (𝒞.W f * 𝓗.D E₀)) → ∀ z : 𝓗.E → S,
    (∀ e', ∑ e, z e * 𝓗.swap_properties x a v e e' = 0) → ∀ l, ∑ e, ∑ c, z e ^ p * aeval x (P.lin l f e c) * v (.inl c) ^ p = 0

variable (𝓗)

def matrix_data_bundle (b p₀ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∃ P : 𝓗.labeling_data (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
  (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.action_2 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.action_2 (p * 𝒞.k₁ + b)) ∧
  (∀ (S : Type) [CommRing S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.is_open_point x → P.labeling_properties p x) ∧
  ∀ x : 𝒞.θ ⊕ 𝒞.η → entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, 𝓗.is_open_point x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
    LinearIndependent (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun j l => P.branch_scalar x ξ l f (E₀ j)

structure good_function_structure_probabilistic_independence_bounds (N s : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) : Prop where
  degree : finrank ℚ L' ≤ s
  base : ∀ a, x (.inl a) = algebraMap L L' (y a)
  one : y a₀ = 1
  isOpen : 𝓗.is_open_point x
  ne_zero : aeval x (𝓗.D E₀) ≠ 0 ∧ ∃ f, aeval x (𝒞.W f) ≠ 0
  injective : ∀ v, busemann_retraction_structure 𝒞 x v → v (.inl a₀) = 0 → (∀ e e', 𝓗.swap_properties x a₀ v e e' = 0) → ∀ c, v (.inl c) = 0
  frames : (𝒞.k₁ - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤ logHeight (fun f => aeval x (𝒞.W f)) + s * finrank ℚ L'
  vanishing_gradient_submodule : (g + 2 - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    logHeight (fun E => aeval x (𝓗.D E)) + s * finrank ℚ L'
  positive : ∀ D ≤ 2 * g ^ 3,
    bracket_ratio_sum_representation (𝓗.embed_option_sigma x E₀) D ((D - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) - s * finrank ℚ L')
  elliptic_curve_set : logHeight (fun q : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)) ≤
    3 * logHeight (x ∘ .inl) + s * finrank ℚ L'
  discriminant : Real.log |(discr L' : ℝ)| ≤ s * (Real.log |(discr L : ℝ)| + logHeight y + 1)

end cone_polynomial_data
end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
