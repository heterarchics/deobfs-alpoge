module
public import Proofs.height_lattice_reduction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def lift_vector {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)

def round_scaled_embeddings {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))

def siegel_lemma_statement_height_and_lattice_definitions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => lift_vector α (id i)) ∧ simplified_place_product_bound (lift_vector α) ≤ height_bound_alpha α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (lift_vector α (id i) j) *
          (round_scaled_embeddings σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, distance_to_round (q * σ (α i))

def norm_bound_exp : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    sup_norm_integer_vector (round_scaled_embeddings σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * height_with_unity_prepended α) * |(q : ℝ)|

def diophantine_approximation_bound_height_and_lattice_definitions : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (height_with_unity_prepended α + Real.log (2 * sup_norm_integer_vector (round_scaled_embeddings σ α q))))) ≤
        distance_to_round (q * σ (α i))

def orthogonality_log_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ round_scaled_embeddings σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (sup_norm_integer_vector y) +
        (Module.finrank ℚ F : ℝ) * (height_with_unity_prepended α + Real.log (((n : ℝ) + 1) * sup_norm_integer_vector y))

def complexity_bound_formula_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
