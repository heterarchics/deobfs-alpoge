module

public import Proofs.nonempty_lift_local_data
public import Proofs.witt_unitary_construction
public import Proofs.energy_gap_concentration
public import Proofs.witt_vector_over_zp
public import Proofs.cotorsion_add_identities

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive multi_block_zeta_structure corner_distance_structure units_to_order_iso_sub)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def encoding_function_type (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → product_finite_type → ZMod (p ^ n)) → Matrix σ A (witt_vector_over_Zp p) → (σ × Fin n → ℝ≥0) → W.M.F

def matrix_linear_independent {A σ : Type} (w : Matrix σ A (witt_vector_over_Zp p)) : Prop :=
  LinearIndependent (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) fun α l => (w α l).coeff 0

def matrix_row_update_algebraic_number_theory_minkowski {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : witt_vector_over_Zp p) (w : Matrix σ A (witt_vector_over_Zp p)) :
    Matrix σ A (witt_vector_over_Zp p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def indicator_pair_function {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def constant_term_to_one_point (s : witt_vector_over_Zp p) : OnePoint (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := (s.coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

structure encoding_properties (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a, uniform_random_variable (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → product_finite_type → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_over_Zp p)) a, uniform_random_variable (fun ω α => Z α ω) →
    uniform_random_variable (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → matrix_linear_independent w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → witt_vector_over_Zp p)) a
  r_equivariance_under_sl2z : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a
    (g : exists_renaming_subgroup), uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → g • ξ Z w a = ξ (fun α => loc_action g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a b,
    uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
    (t : ℝ≥0) a, uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a b, uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w →
    inner_product_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.cross_sum_p_adic σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) (i : τ ↪ σ) a, uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a,
    uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → sub_equiv_mapped_inductive (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a
    (u : σ → witt_vector_over_Zp p), uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  rel_update : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_over_Zp p), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w →
    (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_over_Zp p) ^ i * χ) • w γ)) a = ξ Z w a

def transport_condition (ξ : encoding_function_type W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (L : ∀ i, Matrix (τ i) σ (witt_vector_over_Zp p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    uniform_random_variable (fun ω α => Z α ω) → matrix_linear_independent w → (∀ i, matrix_linear_independent (L i)) →
    ∃ E : σ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hΦ : finite_strict_complete_distance.preserves_length Φ) (hΨ : finite_strict_complete_distance.preserves_length Ψ),
        (∀ y, module_map_teichmuller.transported_element hΦ (module_map_teichmuller.transported_element hΨ y) = y) ∧
        ∀ i, corner_distance_structure (module_map_teichmuller.transported_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

end spectral_character_approximation.witt_vector_p_adic_framework
