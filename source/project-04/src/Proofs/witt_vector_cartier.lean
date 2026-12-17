module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.WittVector.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

section Field

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def separable_transcendence_basis {ι : Type} (x : ι → K) : Prop :=
  IsTranscendenceBasis k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K


def artin_schreier_map_gaussian_theta_transformations {R : Type} [CommRing R] (p : ℕ) {g : ℕ} (x : Fin g → R)
    (c : (Fin g → Fin p) → R) : R :=
  ∑ a, c a ^ p * ∏ j, x j ^ (a j : ℕ)

variable (p : ℕ) (K)

structure cartier_operator_structure (C : Ω[K⁄k] →+ Ω[K⁄k]) : Prop where
  kaehler_differential_scalar_mul : ∀ (f : K) (ω : Ω[K⁄k]), C (f ^ p • ω) = f • C ω
  map_exact : ∀ f : K, C (KaehlerDifferential.D k K f) = 0
  cartier_operator_prop : ∀ f : K,
    C (f ^ (p - 1) • KaehlerDifferential.D k K f) = KaehlerDifferential.D k K f

end Field

section combinatorial_structure_probabilistic_independence_bounds_2

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (σ : Type)

def witt_vector_telescope_variables (j : σ) : WittVector p (MvPolynomial (σ × Fin 2) k) :=
  WittVector.mk p fun n => if n = 0 then X (j, 0) else if n = 1 then X (j, 1) else 0

variable {σ}

def coeff_extract_witt_polynomial (F : MvPolynomial σ (WittVector p k)) (n : ℕ) : MvPolynomial (σ × Fin 2) k :=
  (eval₂ (WittVector.map (C : k →+* MvPolynomial (σ × Fin 2) k)) (witt_vector_telescope_variables p k σ) F).coeff n

def cartier_derivative_operator (j : σ) (P : MvPolynomial (σ × Fin 2) k) : MvPolynomial (σ × Fin 2) k :=
  pderiv (j, 0) P - X (j, 0) ^ (p - 1) * pderiv (j, 1) P

def rename_to_level_zero (P : MvPolynomial σ k) : MvPolynomial (σ × Fin 2) k :=
  rename (fun j => (j, (0 : Fin 2))) P

def constant_coefficient_map_polynomial (F : MvPolynomial σ (WittVector p k)) : MvPolynomial σ k :=
  map (WittVector.constantCoeff : WittVector p k →+* k) F

end combinatorial_structure_probabilistic_independence_bounds_2


section Module

variable (p : ℕ) [Fact p.Prime] (k : Type) {K σ κ : Type} [Field k] [Field K] [Algebra k K]

def extend_to_pair (ξ : σ → K) : σ × Fin 2 → K := fun v => if v.2 = 0 then ξ v.1 else 0

def eval_and_derivs (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K × (σ → K) :=
  (aeval (extend_to_pair ξ) (coeff_extract_witt_polynomial p k F 1),
    fun j => aeval (extend_to_pair ξ) (pderiv (j, 1) (coeff_extract_witt_polynomial p k F 1)))

def relation_span (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Submodule K (K × (σ → K)) :=
  Submodule.span K (Set.range fun i => eval_and_derivs p k ξ (G i))

abbrev relation_quotient (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (K × (σ → K)) ⧸ relation_span p k ξ G

def to_relation_quotient (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    K →ₗ[K] relation_quotient p k ξ G :=
  (relation_span p k ξ G).mkQ ∘ₗ LinearMap.inl K K (σ → K)

def poly_class_in_quotient (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k))
    (F : MvPolynomial σ (WittVector p k)) : relation_quotient p k ξ G :=
  Submodule.Quotient.mk (eval_and_derivs p k ξ F)

abbrev derivative_quotient_gaussian_theta_transformations (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) : Type :=
  (σ → K) ⧸ (relation_span p k ξ G).map (LinearMap.snd K K (σ → K))

def quotient_to_derivative_quotient (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    relation_quotient p k ξ G →ₗ[K] derivative_quotient_gaussian_theta_transformations p k ξ G :=
  Submodule.mapQ _ _ (LinearMap.snd K K (σ → K)) (Submodule.le_comap_map _ _)

def formal_derivs (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : σ → K :=
  fun j => aeval ξ (pderiv j (constant_coefficient_map_polynomial p k F))

def eval_poly_at_point_lift_preservation_main_theorems (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)) : K :=
  aeval ξ (constant_coefficient_map_polynomial p k F)

structure kaehler_independence_condition [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)) :
    Prop where
  unit_ratio_nonvanishing : IntermediateField.adjoin k (Set.range ξ) = ⊤
  cone_finite_set_vanishing : ∀ i, eval_poly_at_point_lift_preservation_main_theorems p k ξ (G i) = 0
  independent : LinearIndependent K fun i => formal_derivs p k ξ (G i)
  relations : ∀ b : σ → K, ∑ j, b j • KaehlerDifferential.D k K (ξ j) = 0 ↔
    b ∈ Submodule.span K (Set.range fun i => formal_derivs p k ξ (G i))

variable [Fintype σ]

def kaehler_lift (ξ : σ → K) (v : K × (σ → K)) : Ω[K⁄k] × (σ → Ω[K⁄k]) :=
  (KaehlerDifferential.D k K v.1 - ∑ j, (v.2 j * ξ j ^ (p - 1)) • KaehlerDifferential.D k K (ξ j),
    fun j => KaehlerDifferential.D k K (v.2 j))

end Module

end bounded_height_framework.gaussian_theta_transformations
