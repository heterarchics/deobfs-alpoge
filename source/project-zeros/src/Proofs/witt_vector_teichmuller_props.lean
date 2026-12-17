module

public import Proofs.witt_vector_frobenius
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.sum_map_equivariance
public import Proofs.place_type_minkowski
public import Proofs.independent_uniform_measure
public import Proofs.probabilistic_independence
public import Proofs.matroid_filtration_valuation

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive corner_distance_structure transported_element)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def additivity_property_witt_vector_teichmuller_main_properties (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a b,
    uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def scalar_mul_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
    (t : ℝ≥0) a, uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → ξ Z w (t • a) = t • ξ Z w a

def bilinear_form_property_witt_vector_teichmuller_main_properties (ξ : encoding_function_type W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a b, uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w →
    inner_product_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.cross_sum_p_adic σ n κ x y * b y

def submatrix_compatibility_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) (i : τ ↪ σ) a, uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def gaussian_integral_characterization (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a,
    uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → sub_equiv_mapped_inductive (ξ Z w a)

def unit_row_scaling_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a
    (u : σ → witt_vector_over_Zp p), uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def row_operation_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_over_Zp p), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w →
    (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_over_Zp p) ^ i * χ) • w γ)) a = ξ Z w a

def continuity_bound_property (ξ : encoding_function_type W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → product_finite_type → ZMod (p ^ n)) (v : Matrix Unit A (witt_vector_over_Zp p)) (j : Fin n),
    uniform_random_variable (fun ω α => Z α ω) → uniform_random_variable (fun ω α => Z' α ω) → matrix_linear_independent v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω)

def teichmuller_matrix {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    Matrix Unit (A ⊕ B) (witt_vector_over_Zp p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t else 0

def row_op_closed_property (ξ : encoding_function_type W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_over_Zp p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → product_finite_type → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (witt_vector_over_Zp p)) (a : ∀ i, τ i × Fin n → ℝ≥0), uniform_random_variable (fun ω α => Z α ω) → (∀ i, matrix_linear_independent (L i)) →
    ∃ E : B → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hΦ : finite_strict_complete_distance.preserves_length Φ) (hΨ : finite_strict_complete_distance.preserves_length Ψ),
        (∀ y, transported_element hΦ (transported_element hΨ y) = y) ∧ ∀ i, corner_distance_structure (transported_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
