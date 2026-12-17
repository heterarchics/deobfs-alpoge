module
public import Proofs.effective_nullstellensatz_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Polynomial

variable {R : Type*} [CommRing R]

def remainder_coeff_vector (c : R[X]) (d : ℕ) (h : R[X]) : Fin d → R := fun i => (h %ₘ c).coeff i

def multiplication_matrix (c : R[X]) (d : ℕ) (h : R[X]) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => remainder_coeff_vector c d (X ^ (j : ℕ) * h) i

def discriminant_of_polynomial (c : R[X]) (d : ℕ) (h : R[X]) : R := (multiplication_matrix c d h).det

variable (ι₀ : Type) (d : ℕ)

abbrev variable_index_type_gaussian_theta_transformations := Fin d ⊕ ι₀ × Fin d

def base_polynomial_gaussian_theta_transformations : (MvPolynomial (variable_index_type_gaussian_theta_transformations ι₀ d) ℤ)[X] :=
  X ^ d + ∑ k : Fin d, C (MvPolynomial.X (Sum.inl k)) * X ^ (k : ℕ)

def linear_polynomial_gaussian_theta_transformations (v : ι₀) : (MvPolynomial (variable_index_type_gaussian_theta_transformations ι₀ d) ℤ)[X] :=
  ∑ k : Fin d, C (MvPolynomial.X (Sum.inr (v, k))) * X ^ (k : ℕ)

variable {ι₀ d}

def evaluate_G_at_linear (G : MvPolynomial ι₀ ℤ) : (MvPolynomial (variable_index_type_gaussian_theta_transformations ι₀ d) ℤ)[X] :=
  MvPolynomial.aeval (linear_polynomial_gaussian_theta_transformations ι₀ d) G

def derivative_sequence_map (G : MvPolynomial ι₀ ℤ) : Fin d → MvPolynomial (variable_index_type_gaussian_theta_transformations ι₀ d) ℤ :=
  remainder_coeff_vector (base_polynomial_gaussian_theta_transformations ι₀ d) d (evaluate_G_at_linear G)


def implicit_function_data_gaussian_theta_transformations.triangular_system {ι : Type} [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) : Prop :=
  ∃ e : Fin V.dependent.card ≃ V.dependent, ∀ i : Fin V.dependent.card, ∀ v ∈ (V.eqn (e i)).vars,
    v ∉ V.dependent ∨ ∃ j : Fin V.dependent.card, j ≤ i ∧ v = (e j : ι)

def effective_nullstellensatz_gaussian_theta_transformations_3 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ),
    ∃ (m : ℕ) (V : Fin m → implicit_function_data_gaussian_theta_transformations ι), (∀ s, (V s).triangular_system) ∧
      (∀ s j, (V s).Δ * ρ j ∈ Ideal.span (Set.range (V s).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, MvPolynomial.aeval x (ρ j) = 0) →
        ∃ s, (∀ i, MvPolynomial.aeval x ((V s).eqn i) = 0) ∧ MvPolynomial.aeval x (V s).Δ ≠ 0

def witt_vector_root_factorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [CharP S p] [IsAlgClosed S] (d : ℕ)
    (c : (WittVector p S)[X]), c.Monic → c.natDegree = d →
    (c.map (WittVector.constantCoeff (p := p) (R := S))).Separable →
    ∃ ρ : Fin d → WittVector p S, (∀ σ, c.eval (ρ σ) = 0) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : (WittVector p S)[X], discriminant_of_polynomial c d h = ∏ σ, h.eval (ρ σ)

def witt_derivative_formula : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], ∃ F : MvPolynomial ((Fin d ⊕ Fin d) ⊕ Unit) ℤ,
    F.totalDegree ≤ p * (d + 2) ∧
    ∀ (S : Type) [CommRing S] [CharP S p] (c : (WittVector p S)[X])
      (θ : WittVector p S), c.Monic → c.natDegree = d → c.eval θ = 0 →
      ((derivative c).eval θ).coeff 0 ^ p * θ.coeff 1 =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin d => (c.coeff k).coeff 0)
          (fun k : Fin d => (c.coeff k).coeff 1)) fun _ => θ.coeff 0) F

def witt_coefficient_formula_gaussian_theta_transformations : Prop :=
  ∀ (d p : ℕ) [Fact p.Prime], ∃ F : MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ,
    F.IsWeightedHomogeneous
      (Sum.elim (Sum.elim (fun k : Fin (d + 1) => d - (k : ℕ)) (fun k : Fin (d + 1) => p * (d - (k : ℕ))))
        fun _ => 1) (p * d) ∧
    (∀ m ∈ F.support, ∑ k : Fin (d + 1), m (Sum.inl (Sum.inr k)) ≤ 1) ∧
    ∀ (S : Type) [CommRing S] [CharP S p] (h : (WittVector p S)[X]) (θ : WittVector p S),
      h.natDegree ≤ d →
      (h.eval θ).coeff 1 = ((derivative h).eval θ).coeff 0 ^ p * θ.coeff 1 +
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d + 1) => (h.coeff k).coeff 0)
          (fun k : Fin (d + 1) => (h.coeff k).coeff 1)) fun _ => θ.coeff 0) F

end bounded_height_framework_2.gaussian_theta_transformations
