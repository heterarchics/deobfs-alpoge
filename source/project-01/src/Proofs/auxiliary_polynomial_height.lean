import Proofs.elimination_height_bounds_3

noncomputable section
namespace bounded_height_framework_2.decomposition_data_divisor_weight_renamings
open NumberField Height MvPolynomial Module

section
variable {F : Type} [Field F]

open Classical in
def defect_sum_over_finite_places [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) : ℝ :=
  ∑ᶠ w : FinitePlace F, if ∃ l ∈ Λ, ∃ l', β l' = β l ∧ w (x l) < w (x l') then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

def log_height_of_polynomial [NumberField F] {ι τ : Type} (f : ι → MvPolynomial τ F) : ℝ :=
  logHeight fun p : Σ i, (f i).support => (f p.1).coeff p.2

def busemann_retraction_structure {ι τ L : Type} [Fintype τ] [Field L] [Algebra F L] (ρ : ι → MvPolynomial τ F) (x y : τ → L) : Prop :=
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
def auxiliary_polynomial_data_height_bound_growth_functions.pullback_section_to_ring {τ L : Type} {Λ : Set τ} (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) [Field L] [Algebra F L] (a : Fin s.N) (b : τ)
    (x y : τ → L) : L := aeval (Sum.elim x fun l => if l ∈ Λ then y l / x l else y l) (s.σ (a, b))

structure auxiliary_polynomial_data_height_bound_growth_functions.auxiliary_polynomial_properties {ι τ : Type} [Fintype τ] {Λ : Set τ} (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ)
    (ρ : ι → MvPolynomial τ F) (z : τ → F) : Prop where
  glue : ∀ y, busemann_retraction_structure ρ z y → ∀ a b c, z c ^ (s.W + s.k) * s.pullback_section_to_ring a b z y = z b ^ (s.W + s.k) * s.pullback_section_to_ring a c z y
  kind_one_indicator : ∀ y, busemann_retraction_structure ρ z y → ∀ a b (t : F), s.pullback_section_to_ring a b z (y + t • z) = s.pullback_section_to_ring a b z y
  free : ∀ y : τ → AlgebraicClosure F, busemann_retraction_structure ρ (algebraMap F _ ∘ z) y →
    (∀ a b, s.pullback_section_to_ring a b (algebraMap F _ ∘ z) y = 0) → ∃ t : AlgebraicClosure F, y = t • (algebraMap F _ ∘ z)

def non_degeneracy_on_finset (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) : Prop :=
  ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 → aeval P G = 0 → ∃ c, aeval P (pderiv c G) ≠ 0 ∧ (c ∈ Λ → P c ≠ 0)
end

def main_height_inequality_hypothesis (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → zero_and_unit_vectors ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.auxiliary_polynomial_properties ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ defect_sum_over_finite_places (fun _ => ()) Λ z +
        A n * (log_height_of_polynomial ρ + log_height_of_polynomial s.σ + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def generalized_height_bound_height_bound_growth_functions (zero_and_unit_vectors : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F),
    finrank ℚ F ∈ 𝒟 → zero_and_unit_vectors ∨ Λ = ∅ → N ≤ n → G.IsHomogeneous N → non_degeneracy_on_finset Λ G → (∀ l ∈ Λ, z l ≠ 0) → eval z G = 0 →
      (N - 3 + Λ.card - 1 / (n + 1) : ℝ) * logHeight z ≤ defect_sum_over_finite_places (fun _ => ()) (Λ : Set (Fin 3)) z +
        A n * (log_height_of_polynomial (fun _ : Unit => G) + finrank ℚ F) +
        B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := ∃ A C, main_height_inequality_hypothesis True Set.univ A C C ∧ generalized_height_bound_height_bound_growth_functions True Set.univ A C C

def adelic_transcendence_setup : Prop := ∀ d, ∃ A C, main_height_inequality_hypothesis True {d} A (fun _ _ => 1) C ∧ generalized_height_bound_height_bound_growth_functions True {d} A (fun _ _ => 1) C

def reduction_axioms : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧
  main_height_inequality_hypothesis False Set.univ A C C ∧ generalized_height_bound_height_bound_growth_functions False Set.univ A C C

def algebraic_number_theory_minkowski : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ),
  main_height_inequality_hypothesis True Set.univ A (fun n _ => B n) C ∧ generalized_height_bound_height_bound_growth_functions True Set.univ A (fun n _ => B n) C

end bounded_height_framework_2.decomposition_data_divisor_weight_renamings
