import Proofs.witt_vector_frobenius_4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair transported_element)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def additivity_property_witt_vector_teichmuller_main_properties (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a b,
    proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def scalar_mul_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
    (t : ℝ≥0) a, proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w → ξ Z w (t • a) = t • ξ Z w a

def bilinear_form_property_witt_vector_teichmuller_main_properties (ξ : encoding_function_type W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → saturation_set → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a b, proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w →
    fin_sum_inclusion (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.inner_product_of_Z_up σ n κ x y * b y

def submatrix_compatibility_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → saturation_set → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) (i : τ ↪ σ) a, proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def gaussian_integral_characterization (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a,
    proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w → sub_equiv_mapped_inductive (ξ Z w a)

def unit_row_scaling_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a
    (u : σ → witt_vector_over_Zp p), proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def row_operation_property (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → saturation_set → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_over_Zp p), α ≠ γ → proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w →
    (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_over_Zp p) ^ i * χ) • w γ)) a = ξ Z w a

def continuity_bound_property (ξ : encoding_function_type W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → saturation_set → ZMod (p ^ n)) (v : Matrix Unit A (witt_vector_over_Zp p)) (j : Fin n),
    proper_analytic_action_data (fun ω α => Z α ω) → proper_analytic_action_data (fun ω α => Z' α ω) → matrix_factorization_of_submodule v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω)

def teichmuller_matrix {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : probabilistic_independence_bounds.positive_valuation_set p) :
    Matrix Unit (A ⊕ B) (witt_vector_over_Zp p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t else 0

def row_op_closed_property (ξ : encoding_function_type W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (witt_vector_over_Zp p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → saturation_set → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (witt_vector_over_Zp p)) (a : ∀ i, τ i × Fin n → ℝ≥0), proper_analytic_action_data (fun ω α => Z α ω) → (∀ i, matrix_factorization_of_submodule (L i)) →
    ∃ E : B → saturation_set → ZMod (p ^ n), proper_analytic_action_data (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hΦ : finite_strict_complete_distance.preserves_length Φ) (hΨ : finite_strict_complete_distance.preserves_length Ψ),
        (∀ y, transported_element hΦ (transported_element hΨ y) = y) ∧ ∀ i, witt_congruence_pair (transported_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
