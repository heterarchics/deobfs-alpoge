import Proofs.poly_elim_height_bounds

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open NumberField Height MvPolynomial Module

section
variable {F : Type} [Field F]

open Classical in
def defect_sum_over_finite_places [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

def log_height_of_polynomial_family [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2

def busemann_retraction_structure {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F)
    (x y : τ → L) : Prop :=
  ∀ i, ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

open Classical in
structure auxiliary_polynomial_data_height_bound_growth_functions (F : Type) [Field F] {τ : Type} (Λ : Set τ) where
  m : ℕ
  W : ℕ
  k : ℕ
  N : ℕ
  σ : Fin N × τ → MvPolynomial (τ ⊕ τ) F
  pos : 0 < m
  homogeneous : ∀ p, (σ p).IsWeightedHomogeneous
    (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun l => (if l ∈ Λ then 0 else 1, 1)) (W, m)

open Classical in
def auxiliary_polynomial_data_height_bound_growth_functions.tensor_table_evaluate {τ L : Type} {Λ : Set τ} (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) [Field L] [Algebra F L]
    (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure auxiliary_polynomial_data_height_bound_growth_functions.jacobian_gluing_condition {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, busemann_retraction_structure ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.tensor_table_evaluate a b z y =
      z b ^ (s.W + s.k) * s.tensor_table_evaluate a c z y
  kind_one_indicator : ∀ y, busemann_retraction_structure ρ z y → ∀ a b (t : F), s.tensor_table_evaluate a b z (y + t • z) = s.tensor_table_evaluate a b z y
  free : ∀ y : τ → AlgebraicClosure F, busemann_retraction_structure ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.tensor_table_evaluate a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y =
        t • (algebraMap F _ ∘ z)

def nondegenerate_on_zero_set (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧
      (c ∈ Λ → P c ≠ 0)
end

def general_height_bound_statement (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
      (ρ : ι → MvPolynomial τ F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → zero_and_unit_vectors ∨ Λ = ∅ → Fintype.card ι ≤ n →
        Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.jacobian_gluing_condition ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ defect_sum_over_finite_places (fun _ => ()) Λ z +
        A n * (log_height_of_polynomial_family ρ + log_height_of_polynomial_family s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def specialized_height_bound_3var (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
      (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → zero_and_unit_vectors ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → nondegenerate_on_zero_set Λ G →
        (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤
          defect_sum_over_finite_places (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (log_height_of_polynomial_family (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

end bounded_height_framework.decomposition_data_divisor_weight_renamings

end

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

def grow_function (e : ℕ → ℕ) (n : ℕ) : ℕ := n + (e n + 1) ^ (e n + 1)
def iterate_grow (e : ℕ → ℕ) (n j : ℕ) : ℕ := (grow_function e)^[j] n
def sup_composite_bound (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun j => B (iterate_grow e n j) d
def tower_exp_bound_height_bound_growth_functions (n : ℕ) : ℕ := (n + 2) ^ (2 * (n + 2) ^ 2)
def shifted_poly_bound_height_bound_growth_functions (n : ℕ) : ℕ := (n + 3) * (n + 4) ^ (n + 3) + n + 4
def power_tower_base (q m : ℕ) : ℕ := q * m ^ 2 ^ q + 1
def power_tower_exp (q m : ℕ) : ℕ := (power_tower_base q m + 1) ^ (2 * q)
def ratio_mod_p (e : ℕ → ℕ) (n : ℕ) : ℕ :=
  (n + 1) * tower_exp_bound_height_bound_growth_functions (iterate_grow e (shifted_poly_bound_height_bound_growth_functions n) (shifted_poly_bound_height_bound_growth_functions n)) + shifted_poly_bound_height_bound_growth_functions n + 1 + 8 *
      (n + 1) ^ 3 +
    power_tower_exp 3 (n + 2) * (n + 1)
def lift (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d : ℕ) : ℕ := sup_composite_bound e B (shifted_poly_bound_height_bound_growth_functions n) d

end bounded_height_framework.decomposition_data_divisor_weight_renamings

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings
open NumberField Height MvPolynomial Module elimination_height_bounds

open Classical in
def weighted_jacobian_determinant {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (Λ : Set ι) (x : ι → F)
    (v : σ → ι → F)
    (I J : σ → ι) : F := (Matrix.of fun s t => v s (I t)).det * ∏ t,
        if I t ∈ Λ then x (J t) / x (I t) else 1

def elimination_height_bound_height_bound_growth_functions (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν L : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype L]
      [DecidableEq L]
    (β : σ ⊕ ν → L) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Λ : Set (σ ⊕ ν)), zero_and_unit_vectors ∨ Λ = ∅ →
        Fintype.card (σ ⊕ ν) ≤ n →
    (∀ i, choice_admissibility β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), finrank ℚ F ∈ 𝒟 →
      (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) →
          (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ choice_admissibility (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 =
            β ∘ .inl} =>
          weighted_jacobian_determinant Λ x v p.1.1 p.1.2) ≤
          ∑ s, log_height_of_fiber β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b,
              log_height_of_fiber β x b + defect_sum_over_finite_places β Λ x +
            B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

section State
variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

end State

end bounded_height_framework.decomposition_data_divisor_weight_renamings

end
