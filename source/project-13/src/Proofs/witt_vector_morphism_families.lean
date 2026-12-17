import Proofs.bounded_lipschitz_lift
import Proofs.witt_vector_toral_units
import Proofs.shifted_submodule_measure
import Proofs.schmidt_cscheme_reduction

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive multi_block_zeta_structure witt_congruence_pair units_to_order_iso)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def morphism_family_type (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → product_finite_type → ZMod (p ^ n)) → Matrix σ A (witt_vector_over_Zp p) →
      (σ × Fin n → ℝ≥0) → W.M.F

def matrix_submodule_retraction {A σ : Type} (w : Matrix σ A (witt_vector_over_Zp p)) : Prop :=
  LinearIndependent (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun α l => (w α l).coeff 0

def matrix_row_update_add {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : witt_vector_over_Zp p)
    (w : Matrix σ A (witt_vector_over_Zp p)) :
    Matrix σ A (witt_vector_over_Zp p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def indicator_pair_function {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def constant_term_to_one_point (s : witt_vector_over_Zp p) : OnePoint (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := (s.coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

structure good_morphism_structure (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) a,
      uniform_random_variable (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → product_finite_type → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (witt_vector_over_Zp p)) a,
        uniform_random_variable (fun ω α => Z α ω) →
    uniform_random_variable (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → matrix_submodule_retraction w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a =
        ξ Z (w * L.map (Int.cast : ℤ → witt_vector_over_Zp p)) a
  r_equivariance_under_sl2z : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a
    (g : exists_renaming_subgroup), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → g • ξ Z w a = ξ (fun α => loc_rename g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a b,
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p))
    (t : ℝ≥0) a, uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a b, uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
    inner_product_form (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * measure_minkowski_constructions.inner_product_of_up_maps_formula σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ]
      (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) (i : τ ↪ σ) a, uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
        (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a,
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → sub_equiv_mapped_inductive (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a
    (u : σ → witt_vector_over_Zp p), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  shear_map : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      (Z : A → product_finite_type → ZMod (p ^ n))
    (w : Matrix σ A (witt_vector_over_Zp p)) a (α γ : σ) (i : ℕ) (χ : witt_vector_over_Zp p), α ≠ γ → uniform_random_variable (fun ω α => Z α ω) →
        matrix_submodule_retraction w →
    (∀ m, tag_of (fun j => a (α, j)) (m + i) ≤ tag_of (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : witt_vector_over_Zp p) ^ i * χ) • w γ)) a = ξ Z w a

def lipschitz_condition_algebraic_number_theory_minkowski (ξ : morphism_family_type W n) (l : ℝ≥0) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z Z' : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) a,
    uniform_random_variable (fun ω α => Z α ω) → uniform_random_variable (fun ω α => Z' α ω) → matrix_submodule_retraction w →
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω)

def pull_inequality_condition (ξ : morphism_family_type W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a (top bot : B → σ) (k : ℕ)
    (N : Fin k → ℤ)
    (u : Fin k → W.M.F) (s : witt_vector_over_Zp p), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w →
        Function.Injective (Sum.elim top bot) →
    (∀ β, interleave_condition (fun j => a (top β, j)) fun j => a (bot β, j)) →
        Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : witt_vector_over_Zp p))) →
    ∑ v, norm_from_origin (ξ Z w a) * (norm_from_origin (ξ Z w a) - dist (u v) (ξ Z (matrix_row_update_add top bot (N v : witt_vector_over_Zp p) w) a)) -
        ∑ β, (top_val n κ (fun j => a (top β, j)) - top_val n κ fun j => a (bot β, j)) ≤
      inner_product_form (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s)) (ξ Z (matrix_row_update_add top bot s w) a)

def convex_combination_bound_algebraic_number_theory_minkowski (ξ : morphism_family_type W n) (κ : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix Bool A (witt_vector_over_Zp p))
      (j : Fin n)
    (k : ℕ) (N : Fin (k + 2) → ℤ) (c : Fin (k + 2) → ℝ≥0) (s : witt_vector_over_Zp p), uniform_random_variable (fun ω α => Z α ω) →
        matrix_submodule_retraction w →
    Function.Injective (fun v => (N v : ZMod p)) → (∀ v, IsUnit (s - (N v : witt_vector_over_Zp p))) → c 0 = 1 →
        c 1 = 1 → (∀ v, c v ≤ 1) →
    dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
        (fun v => c v • ξ Z (matrix_row_update_add (fun _ : Unit => false) (fun _ => true) (N v : witt_vector_over_Zp p) w)
            (indicator_pair_function j))
        (constant_term_to_one_point s))
      ((∑ v, c v) • ξ Z (matrix_row_update_add (fun _ : Unit => false) (fun _ => true) s w) (indicator_pair_function j)) ≤
          √(2 * κ)

def approximation_existence_algebraic_number_theory_minkowski (ξ : morphism_family_type W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (L : ∀ i, Matrix (τ i) σ (witt_vector_over_Zp p))
    (a : ∀ i, τ i × Fin n → ℝ≥0),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → (∀ i, matrix_submodule_retraction (L i)) →
    ∃ E : σ → product_finite_type → ZMod (p ^ n), uniform_random_variable (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hΦ : finite_strict_complete_distance.preserves_length Φ) (hΨ : finite_strict_complete_distance.preserves_length Ψ),
        (∀ y, module_map_teichmuller.map_field_element hΦ (module_map_teichmuller.map_field_element hΨ y) = y) ∧
        ∀ i, witt_congruence_pair (module_map_teichmuller.map_field_element hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

def single_entry_matrix_algebraic_number_theory_minkowski {σ : Type} [DecidableEq σ] (β : σ) (z : witt_vector_over_Zp p) : Matrix Unit (σ × Bool) (witt_vector_over_Zp p) :=
  Matrix.of fun _ x => if x = (β, false) then 1 else if x = (β, true) then z else 0

def frobenius_convergence_condition (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n) (κ : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (hj : ∀ β, j β < n)
      (E : σ × Bool → product_finite_type → ZMod (p ^ n)),
    uniform_random_variable (fun ω α => E α ω) → ∃ b : multi_block_zeta_structure ζ κ j E, ∀ β (z : witt_vector_over_Zp p), ∃ c : ℝ, ∀ᶠ D in atTop,
        ∀ x : witt_vector_over_Zp p,
      (WittVector.frobenius)^[D + j β] x = z →
        witt_congruence_pair (units_to_order_iso (module_map_teichmuller.witt_vector_unit (n := j β + 1) (fun y => ((b.X β).half_module y).map (b.log_cubed_bound β)) D x) •
            (((b.X β).half_module 0).map (b.log_cubed_bound β)).up)
          (ξ E (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), ⟨j β, hj β⟩) 1)) (c / (p : ℝ) ^ D)

structure full_conditions_bundle (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n) (κ : ℝ) (l : ℝ≥0) : Prop where
  exact : module_map_teichmuller.global_zeta_properties ζ κ
  construct_jacket_instance : good_morphism_structure ζ ξ κ
  mod : lipschitz_condition_algebraic_number_theory_minkowski ξ l
  def_X : pull_inequality_condition ξ κ
  fibre : convex_combination_bound_algebraic_number_theory_minkowski ξ κ
  transport : approximation_existence_algebraic_number_theory_minkowski ξ
  action : frobenius_convergence_condition ζ ξ κ

def good_covering_condition_algebraic_number_theory_minkowski {η : ℝ} {Λ : Finset ℝ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, probabilistic_independence_bounds.shift_join η l ⊆ module_map_teichmuller.support_interval p) → ∀ lam : ℝ≥0,
      (∀ l ∈ Λ, probabilistic_independence_bounds.hi_embedding η l ≤ lam) →
    ∃ (ζ : greedy_basis_inductive W n) (ξ : morphism_family_type W n), minkowski_functional_axioms ζ (module_map_teichmuller.energy_sum η Λ) (module_map_teichmuller.gap_sum η Λ) lam ∧
      full_conditions_bundle ζ ξ (module_map_teichmuller.energy_sum η Λ) lam ∧
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
        uniform_random_variable (fun ω α => E α ω) →
        dist (ζ E a) (pairing_map 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 *
            ((η * lam) ^ 2 * (Λ.card * probabilistic_independence_bounds.eval_option_pl_u η))

end bounded_height_framework.algebraic_number_theory_minkowski
