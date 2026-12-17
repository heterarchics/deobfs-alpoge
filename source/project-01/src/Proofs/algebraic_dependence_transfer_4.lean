import Proofs.good_valuation_transfer

noncomputable section

open MvPolynomial NumberField Module derivation_frame_existence IntermediateField ideal_saturation_main_theorems.B

namespace ideal_saturation_main_theorems.D

section Defs
variable {E K ι μ : Type} [Field E] [CharZero E] [Field K] [CharZero K] {s p : ℕ}

def weight_data_structure_analytic_structural_axioms (x : ι → E) (y : ι → K) : Prop := ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0

def good_basis_data (ψ : Fin s → MvPolynomial ι ℚ) (O : ValuationSubring K) (y : ι → K) : Prop :=
  (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1

def is_ring_hom_extension (B : Subalgebra ℚ E) (ev : E → K) : Prop := ∃ φ : B →+* K, ∀ u : B, ev u = φ u

def galois_valuation_lifting (B : Subalgebra ℚ E) (ev : E → K) (T : Finset E) : Prop := ∀ g ∈ T, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0

def main_arithmetic_geometry_results (τ : Fin p → E) (z : E) : Prop := IsAlgebraic (adjoin ℚ (Set.range τ)) z

def height_bound_condition_main_implication_chain_4 (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ r : ℕ, ∃ (T₀ T₁ : Finset E) (c : ℝ),
  (∀ z ∈ T₀, main_arithmetic_geometry_results τ z) ∧ ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (B₀ : Subalgebra ℚ E) (ring_hom_2 : E → F),
    finrank ℚ F ≤ r → 0 < M → (T₀ : Set E) ⊆ B₀ → is_ring_hom_extension B₀ ring_hom_2 → (∀ w : FinitePlace F, w (M : F) = 1 →
      ∃ (B : Subalgebra ℚ E) (ev : E → F), is_ring_hom_extension B ev ∧ galois_valuation_lifting B ev T₁ ∧ (∀ z ∈ T₀, z ∈ B ∧ ev z = ring_hom_2 z) ∧
        (∀ i, x i ∈ B ∧ w (ev (x i)) ≤ 1) ∧ ∃ l, w (aeval (ev ∘ x) (ψ l)) = 1) →
    ∀ a, Height.logHeight₁ (ring_hom_2 (τ a)) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

def transcendence_finiteness_condition (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ (K : Type) [Field K] [CharZero K]
  (T : Finset K), (⊤ : IntermediateField ℚ K).FG → ∃ (q : ℕ) (u : MvPolynomial ι ℚ) (w : Fin p ⊕ Fin q → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ (∀ a, aeval x (w (.inl a)) = aeval x u * τ a) ∧ (∀ i, main_arithmetic_geometry_results τ (aeval x (w i) / aeval x u)) ∧
      {v : Fin p ⊕ Fin q → K | ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y, weight_data_structure_analytic_structural_axioms x y ∧ aeval y u ≠ 0 ∧ good_basis_data ψ O y ∧
        ∀ i, aeval y (w i) = aeval y u * v i}.Finite

def eval_sum_elim_poly (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (γ : μ → K) (y : ι → K) (i : ι) : K := aeval (Sum.elim γ y) (a i)

structure good_dense_structure (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) : Prop where
  one : ∃ e : μ → ℚ, ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), eval_sum_elim_poly a (Rat.cast ∘ e) y = y
  dense : ∀ P : MvPolynomial μ ℚ, (∀ γ ∈ Γ, eval γ P = 0) → P = 0
  good : ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (y : ι → K), (2 : K)⁻¹ ∈ O → good_basis_data ψ O y →
    ∀ γ ∈ Γ, good_basis_data ψ O (eval_sum_elim_poly a (Rat.cast ∘ γ) y)

def invariant_set_with_valuation_point (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) (T : Finset K)
    (S : Set (ι → K)) : Prop := (∀ y ∈ S, (∀ γ ∈ Γ, eval_sum_elim_poly a (Rat.cast ∘ γ) y ∈ S) ∧ ∀ y' ∈ S, ∃ γ, y' = eval_sum_elim_poly a γ y) ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y ∈ S, good_basis_data ψ O y

end Defs

def algebraic_independence_valuation_transfer_main_implication_chain_4 : Prop := ∀ (E E₀ : Type) [Field E] [CharZero E] [Field E₀] [CharZero E₀] (j : E₀ →+* E) (p m : ℕ)
  (τ : Fin p → E₀) (π : (Fin m → Fin p) → E₀), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring E, Over ℚ O → integral_condition_over_base ℚ O Set.univ (j ∘ τ) (j ∘ π)) →
    (∀ I, main_arithmetic_geometry_results τ (π I)) ∧ ∀ O : ValuationSubring E₀, Over ℚ O → integral_condition_over_base ℚ O Set.univ τ π

def derivation_height_bound_main_implication_chain_4 : Prop := valuation_transfer_scheme fun E _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → E) (T₀ T₁ : Finset E), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ) ∧ ∀ c, main_arithmetic_geometry_results τ (δ c (z l))) ∧ (∀ g ∈ T₀, main_arithmetic_geometry_results τ g) ∧ (∀ I, main_arithmetic_geometry_results τ (π I)) ∧
    ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F] (ev : E → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F)
      (a) (Λ : ℝ), (T₀ : Set E) ⊆ B → is_ring_hom_extension B ev → 1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (one_2 τ a) * rel_prod_x (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (one_2 τ a) * rel_prod_x (ev ∘ π) t)) ≤ Λ ^ m ∧ (galois_valuation_lifting B ev T₁ → v M₀ = 1 → (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (one_2 τ a) * rel_prod_x (ev ∘ π) t) ≤ 1))

def height_bound_via : Prop := valuation_transfer_scheme fun _ _ _ _ _ _ _ _ x ψ τ _ => height_bound_condition_main_implication_chain_4 x ψ τ

def frame_valuation_implication (Q : ∀ (E ι : Type) [Field E] [CharZero E] (s p _m : ℕ) (_ : ι → E) (_ : Fin s → MvPolynomial ι ℚ)
    (_ : Fin p → E) (_ : E), Prop) : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p m : ℕ) (x : ι → E)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) (f : E), adjoin ℚ (Set.range x) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring E, Over ℚ O → ∃ ρ, Frame ℚ O {z | good_basis_data ψ O x → O.valuation z = 1} τ ρ ∧
    ∀ i, f * one_2 τ i * ρ ^ m ∈ O) → Q E ι s p m x ψ τ f

def matrix_determinant_height_bound_main_implication_chain_4 : Prop := frame_valuation_implication fun E _ _ _ _ p m x ψ τ f => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (c M₀ : ℕ) (u : Fin c → Fin p → E) (J : Fin c → E) (T₀ T₁ : Finset E),
    0 < M₀ ∧ main_arithmetic_geometry_results τ f ∧ (∀ j, J j = (Matrix.of fun a i => δ a (u j i) / u j i).det ∧ J j ≠ 0 ∧
      ∀ i, u j i ∈ adjoin ℚ (Set.range τ)) ∧ (∀ g ∈ T₀, main_arithmetic_geometry_results τ g) ∧ ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F]
      (ev : E → F) (v : AbsoluteValue F ℝ), (T₀ : Set E) ⊆ B → is_ring_hom_extension B ev →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → ∃ j, ∀ a, v (ev f * ev (one_2 τ a)) ≤ M₀ * v (ev (J j)) ^ m) ∧ (IsNonarchimedean v →
        (∃ j, ∀ a, v (M₀ * (ev f * ev (one_2 τ a))) ≤ v (ev (J j)) ^ m) ∧ (galois_valuation_lifting B ev T₁ → v M₀ = 1 →
        (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) → (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → ∃ (j : _) (ξ : F),
          (v ξ < 1 ∨ ξ = 1 ∧ ∀ i, v (ev (u j i)) = 1) ∧ ∀ a, v (ev f * ev (one_2 τ a)) ≤ v (ev (J j) * ξ) ^ m))

def height_bound_via_frame : Prop := frame_valuation_implication fun _ _ _ _ _ _ _ x ψ τ _ => height_bound_condition_main_implication_chain_4 x ψ τ

def finite_set_height_bound_main_implication_chain_4 : Prop := ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (τ : Fin p → E) (T : Finset E), (∀ z ∈ T, main_arithmetic_geometry_results τ z) →
  ∃ (T' : Finset E) (c : ℝ), T ⊆ T' ∧ (∀ a, τ a ∈ T') ∧ (∀ z ∈ T', main_arithmetic_geometry_results τ z) ∧ 0 ≤ c ∧ ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ E) (ev : E → F), (T' : Set E) ⊆ B → is_ring_hom_extension B ev →
      ∀ z ∈ T', Height.logHeight₁ (ev z) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (ev (τ a)))

def transcendence_basis_height_finiteness : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ∃ (r q : ℕ) (t : Fin q → K),
  IsTranscendenceBasis ℚ t ∧ ∀ (κ : Type) [Finite κ] (C : ℝ), {σ : κ → K | ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ K) (ev : K → F), finrank ℚ F ≤ r → is_ring_hom_extension B ev → (∀ T, galois_valuation_lifting B ev T) → (∀ j, t j ∈ B) → (∀ i, σ i ∈ B) →
      ∀ i, Height.logHeight₁ (ev (σ i)) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ j, Height.logHeight₁ (ev (t j)))}.Finite

def transcendence_criterion_statement : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p : ℕ) (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → height_bound_condition_main_implication_chain_4 x ψ τ → transcendence_finiteness_condition x ψ τ

def half_integer_inverse_matrix {N : ℕ} (g : Matrix (Fin N) (Fin N) ℚ) : Prop := ∃ g', g * g' = 1 ∧
  ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}

def pair_of_dyadic_invertible_matrices (N q : ℕ) : Set (Fin N × Fin N ⊕ Fin q × Fin q → ℚ) :=
  {γ | half_integer_inverse_matrix (Matrix.of fun i j => γ (.inl (i, j))) ∧ half_integer_inverse_matrix (Matrix.of fun i j => γ (.inr (i, j)))}

def vanishing_on_dyadic_matrices_implies_zero : Prop := ∀ (N q : ℕ) (P : MvPolynomial (Fin N × Fin N ⊕ Fin q × Fin q) ℚ),
  (∀ γ ∈ pair_of_dyadic_invertible_matrices N q, eval γ P = 0) → P = 0

def uniform_property_over_fields (Q : ∀ (μ ι K : Type) [Field K] [CharZero K] (s : ℕ) (_ : ι → MvPolynomial (μ ⊕ ι) ℚ)
    (_ : Fin s → MvPolynomial ι ℚ) (_ : Set (μ → ℚ)) (_ : Finset K), Prop) : Prop := ∀ (μ ι K : Type) [Fintype ι] [Field K]
  [CharZero K] (s : ℕ) a ψ Γ T, good_dense_structure a ψ Γ → (⊤ : IntermediateField ℚ K).FG → Q μ ι K s a ψ Γ T

def approximation_with_finite_fiber : Prop := uniform_property_over_fields fun _ ι K _ _ _ a ψ Γ T => ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (x : ι → E)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → transcendence_finiteness_condition x ψ τ → ∃ (u₁ u : MvPolynomial ι ℚ)
    (w : Fin p → MvPolynomial ι ℚ), aeval x (u₁ * u) ≠ 0 ∧ (∀ i, aeval x (w i) = aeval x u * τ i) ∧
      {v : Fin p → K | ∃ S, invariant_set_with_valuation_point a ψ Γ T S ∧ (∀ y ∈ S, weight_data_structure_analytic_structural_axioms x y) ∧ ∃ y ∈ S, aeval y (u₁ * u) ≠ 0 ∧
        ∀ i, v i = aeval y (w i) / aeval y u}.Finite

def compactness_like_property_main_implication_chain_4 : Prop := uniform_property_over_fields fun _ ι K _ _ _ a ψ Γ T => ∀ (X : Type) (homogeneous_prime_annihilator : (ι → K) → Prop) (R : (ι → K) → X → Prop),
  (∀ (E : Type) [Field E] [CharZero E] (x : ι → E), adjoin ℚ (Set.range x) = ⊤ →
    (∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ y, weight_data_structure_analytic_structural_axioms x y → aeval y u ≠ 0 → ¬ homogeneous_prime_annihilator y) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      transcendence_finiteness_condition x ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval x (w i) = aeval x u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset X, ∀ y, weight_data_structure_analytic_structural_axioms x y → aeval y (u * u₀) ≠ 0 →
          homogeneous_prime_annihilator y → (∀ i, v i = aeval y (w i) / aeval y u₀) → ∃ z ∈ c, R y z) →
  ∃ c : Finset X, ∀ S, invariant_set_with_valuation_point a ψ Γ T S → (∀ y ∈ S, homogeneous_prime_annihilator y) → ∃ y ∈ S, ∃ z ∈ c, R y z

end ideal_saturation_main_theorems.D
