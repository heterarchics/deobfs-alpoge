import Proofs.modified_derivative_jacobian
import Proofs.derivation_extension_schinzel
import Proofs.germ_derivations_valuation
import Proofs.ultrafilter_discriminant_bounds

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Matrix bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.number_field_data
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

section
variable {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ}

def hermite_reduction_conditions {ι : Type} {r : ℕ} (x : ι → F) (A : Matrix (Fin s) ι F) (ν : Matrix (Fin r) ι F) (q : F → Prop) : Prop :=
  ∃ B : Fin s → ι, (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
    ∀ l, q ((ν b + Matrix.vecMul y A) l / x l)

def bounded_height_matrix_factorization (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (Λ : ℝ) : Prop :=
  ∃ (r : ℕ) (Γ : Matrix (Fin r) σ F) (m : 𝓞 F), (∀ z : σ → F, ∃ y y', z = y ᵥ* A.submatrix id .inl + y' ᵥ* Γ) ∧ m ≠ 0 ∧
    log_house m ≤ Λ ∧ (∀ w : FinitePlace F, hermite_reduction_conditions x A (Γ * V) fun t => w (m * t) ≤ 1) ∧
      ∀ w : InfinitePlace F, hermite_reduction_conditions x A (Γ * V) fun t => w t ≤ Real.exp Λ

def reduced_matrix_place_bounds {ι : Type} (N : ℕ) (Λ : ℝ) (x : ι → F) (Z : Matrix (Fin s) ι F) : Prop :=
  (∀ (w : InfinitePlace F) a l, w (Z a l / x l) ≤ Real.exp Λ) ∧ ∀ w : FinitePlace F,
    (w N ≠ 1 → ∀ a l, w (N * (Z a l / x l)) ≤ 1) ∧ (w N = 1 → ∀ q : ℕ, q.Prime → w q < 1 →
      ∃ (U : Matrix (Fin s) (Fin s) F) (a₀ : Option (Fin s)), w U.det = 1 ∧ ∀ a l,
        (some a ≠ a₀ → w ((U * Z) a l / x l) ≤ 1) ∧ w (q * ((U * Z) a l / x l)) ≤ 1 ∧
          (w (x l) = 1 → w (q * ((U * Z) a l / x l)) < 1))
end

def splitting_with_power_property : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ)
  (e : Fin s ↪ σ) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r + finrank ℚ F ≤ a → a ≤ L → 2 ≤ X →
  (∀ l, x l ≠ 0) → (∀ i, bounded_height_number_field_conditions (size L) (ρ i)) → trivial_square_zero_spec ρ x V → A = A.submatrix id .inl * V →
  A.submatrix id (.inl ∘ e) = 1 → (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    choice_admissibility X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
  let S := size (L + threshold_power a 4)
  has_small_degree_annihilator (2 ^ S) (x ∘ .inl) ∨ (∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ choice_admissibility (X ^ 2 ^ S) S H ∧
    aeval (x ∘ .inl ∘ e) H = 0) ∨ bounded_height_matrix_factorization x V A (2 ^ S * Real.log X)

def counting_bound_with_factorization : Prop := ∀ (F σ ι : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ι] (s N : ℕ)
  (Λ Λ' : ℝ) (x : σ ⊕ ι → F) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s) (σ ⊕ ι) F) (C : Matrix (Fin s) (Fin s) F),
  0 < N → 0 ≤ Λ → 0 ≤ Λ' → A = A.submatrix id .inl * V → C.det ≠ 0 → bounded_height_matrix_factorization x V A Λ → reduced_matrix_place_bounds N Λ' x (C * A) →
  ∀ (a : InfinitePlace F → σ → σ ⊕ ι) (b : FinitePlace F → σ → σ ⊕ ι), (∀ w, cauchy_determinant x V (a w) ≠ 0) →
    (∀ w, cauchy_determinant x V (b w) ≠ 0) → height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x V) (fun I s => x (I s)) a b ≤
      Real.log |(discr F : ℝ)| + finrank ℚ F * card σ * (Real.log N + Λ' + 2 * Λ + card σ)

section
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))

def algebraic_independent_specialization_height_bound_roth_theorem {K : Type} [Field K] [CharZero K] (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ c) t ϑ 𝒮.W ∧ 𝒮.analytic_extension_into_cone (algebraMap ℚ K ∘ c) t ϑ ∧
    𝒮.coeff_in_W_of_sum_mem (algebraMap ℚ K ∘ c) t ϑ = ξ

def minimal_denominator_place_bound {F : Type} [Field F] [NumberField F] (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F) (t : Fin s → F)
    (ϑ : F) (z : γ → F) (Λ : ℝ) : Prop := 𝒮.pderivative_vanishing_condition ρ c t ϑ z ∧ ∀ I v, 𝒮.det_update_col_def c t ϑ I ≠ 0 →
  (∀ j, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z v) (I j) = 0) → ∀ l,
    (∀ w : FinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) → w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z v) l) ≤ 1) ∧
    ∀ w : InfinitePlace F, (∀ I', w (𝒮.det_update_col_def c t ϑ I') ≤ w (𝒮.det_update_col_def c t ϑ I)) →
      w (𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z v) l) ≤ Real.exp Λ

def bounded_number_field_extension_existence (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (N : ℕ) (h : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (n : ℕ) (y : Finset E) (z : Fin (card σ) → γ → E), ∃ q t₀ h_total_degree_bound_6,
    𝒮.integral_dependence_condition ρ (algebraMap ℚ E ∘ c) n z q t₀ h_total_degree_bound_6 ∧ finrank ℚ E ≤ N ∧ y.card ≤ N ∧ (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N ∧
      (∀ x ∈ y, ht x ≤ h) ∧ (∀ b k, z b k ∈ y) ∧ ∀ b I l k α, (q b I l k).coeff α ∈ insert 0 (y : Set E)

def integer_specialization_lift (c : γ → ℚ) (z : Fin (card σ) → γ → ℤ) : Prop := ∃ (E : Type) (_ : Field E) (_ : CharZero E)
  (t₀ : Fin s → E) (h_total_degree_bound_6 : E), 𝒮.analytic_extension_into_cone (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_6 ∧
    𝒮.bounded_basis_structure (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_6 fun b k => (z b k : E)
end

def integral_bounded_conjugate {E : Type} [Field E] (b : ℝ) (x : E) : Prop := IsIntegral ℤ x ∧ ∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b

def germ_polynomial_height_transfer_height_bound_roth_theorem_2 : Prop := ∀ (F γ ι : Type) [Field F] [CharZero F] [Fintype γ] [Fintype ι] (𝒢 : Germ F) (a X L : ℕ)
  (c : γ → ℚ) (y : ι → 𝒢.K) (P : MvPolynomial (γ ⊕ ι) ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ a + 1 → card γ ≤ size L →
  (∀ k, ht (c k) ≤ size L * Real.log X) → (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y l)) → bounded_height_number_field_conditions (size L) P →
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (ring_hom_from_pq (algebraMap ℚ 𝒢.K ∘ c) y P)

def germ_structure_construction : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ)
  (e : Fin s ↪ σ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 2 → 𝒢.lifting_hypotheses a X L ξ →
  ξ ∘ .inl ∘ e = 𝒢.T ∘ j → ∃ (γ : Type) (_ : Fintype γ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
    𝒮.size_bound_class 0 (size (L + 2 * threshold_power a 2)) ∧ (∀ k, ht (c k) ≤ size (L + 2 * threshold_power a 2) * Real.log X) ∧
      𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 3 * threshold_power a 2) ϑ ∧ algebraic_independent_specialization_height_bound_roth_theorem 𝒮 c (𝒢.T ∘ j) ϑ ξ ∧ ∀ ρ, (∀ i, aeval ξ (ρ i) = 0) → 𝒮.good_hypotheses ρ c e

def germ_to_field_specialization_transfer : Prop := ∀ (F γ σ : Type) [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F)
  (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K),
  𝒢.valuation_compatibility_state_machine_expansion a X L 3 → 𝒢.lifting_hypotheses a X L ξ → 𝒮.size_bound_class 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L ϑ →
  algebraic_independent_specialization_height_bound_roth_theorem 𝒮 c (𝒢.T ∘ j) ϑ ξ → let c' := algebraMap ℚ F ∘ c; let t := 𝒢.z.val ∘ 𝒢.T ∘ j
    𝒮.analytic_extension_into_cone c' t (𝒢.z.val ϑ) ∧ 𝒮.coeff_in_W_of_sum_mem c' t (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ ∧
    (∀ i l, 𝒮.partial_derivative_log_ratio c' t (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l = 𝒢.row_at_label 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l)) ∧
    ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
      (𝒮.bounded_basis_structure (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
        𝒮.bounded_basis_structure c' t (𝒢.z.val ϑ) fun b k => (z b k : F)

def integer_data_specialization_preservation : Prop := ∀ (K γ σ : Type) [Field K] [CharZero K] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → K) (ϑ : K) (ξ : σ ⊕ Fin r → K) (z : Fin (card σ) → γ → ℤ),
  algebraic_independent_specialization_height_bound_roth_theorem 𝒮 c t ϑ ξ → integer_specialization_lift 𝒮 c z → 𝒮.bounded_basis_structure (algebraMap ℚ K ∘ c) t ϑ fun b k => (z b k : K)

def main_dichotomy_with_growth_bound (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ]
  [DecidableEq σ] (s r g : ℕ) (e : Fin s ↪ σ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (x : σ → F) (ϑ : F),
  finrank ℚ F ≤ g → (card σ + r + 1) ^ (card σ + 1) ≤ a → 𝒮.size_bound_class ρ g → 𝒮.good_hypotheses ρ c e →
  𝒮.analytic_extension_into_cone (algebraMap ℚ F ∘ c) (x ∘ e) ϑ → 𝒮.coeff_in_W_of_sum_mem (algebraMap ℚ F ∘ c) (x ∘ e) ϑ ∘ .inl = x →
    has_small_degree_annihilator (2 ^ G g) x ∨ bounded_number_field_extension_existence 𝒮 ρ c (2 ^ G g) (2 ^ G g * (1 + ∑ k, ht (c k)))

def height_exponential_bounds : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (h : ℝ) (y : Finset E),
  finrank ℚ E ≤ N → y.card ≤ N → 1 ≤ h → (∀ x ∈ y, ht x ≤ h) →
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ (N + 2) ^ 4 * h ∧ ∀ x ∈ y, integral_bounded_conjugate ((N + 2) ^ 4 * h) (D * x)

def linear_evaluation_bounds : Prop := ∀ (γ σ E : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E] [NumberField E] (s r N : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → E) (z : Fin (card σ) → γ → E) (t₀ : Fin s → E) (h_total_degree_bound_6 : E) (b : ℝ), 1 ≤ b →
  finrank ℚ E ≤ N → (∀ i k, integral_bounded_conjugate b (z i k)) → 𝒮.bounded_basis_structure c t₀ h_total_degree_bound_6 z →
    ∃ (ω : Fin (card σ) → E) (i : Fin (card σ) → Fin (card σ)) (z' : Fin (card σ) → γ → ℤ),
      (∀ p, integral_bounded_conjugate (N * b) (ω p) ∧ ∀ k, (z' p k : ℚ) = Algebra.trace ℚ E (ω p * z (i p) k) ∧
        ht (z' p k : ℚ) ≤ (2 * N + 1) * b) ∧ 𝒮.bounded_basis_structure c t₀ h_total_degree_bound_6 fun p k => (z' p k : E)

def subspace_height_transfer : Prop := ∀ (F γ σ E : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ] [Field E]
  [NumberField E] (s r n N D : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (z : Fin (card σ) → γ → E) q t₀ h_total_degree_bound_6 (b : ℝ)
  (ω : E) (i : Fin (card σ)) (z' : γ → ℤ) (t : Fin s → F) (ϑ : F), 𝒮.integral_dependence_condition ρ (algebraMap ℚ E ∘ c) n z q t₀ h_total_degree_bound_6 →
  finrank ℚ E ≤ N → (n + 1) ^ ((card σ + r) ^ s + 1) ≤ N → 1 ≤ b → 0 < D → Real.log D ≤ b →
  (∀ I l k α, integral_bounded_conjugate b (D * (q i I l k).coeff α)) → integral_bounded_conjugate (N * b) ω →
  (∀ k, (z' k : ℚ) = Algebra.trace ℚ E (ω * (D * z i k))) → 𝒮.analytic_extension_into_cone (algebraMap ℚ F ∘ c) t ϑ →
    minimal_denominator_place_bound 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z' k) ((3 * N + 3) * b)

def integer_solution_height_bound : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r N : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → ℚ) (h : ℝ), 1 ≤ h → bounded_number_field_extension_existence 𝒮 ρ c N h → ∃ z : Fin (card σ) → γ → ℤ,
    (∀ b k, ht (z b k : ℚ) ≤ 3 * (N + 2) ^ 5 * h) ∧ integer_specialization_lift 𝒮 c z ∧ ∀ (F : Type) [Field F] [NumberField F]
      (t : Fin s → F) (ϑ : F), 𝒮.analytic_extension_into_cone (algebraMap ℚ F ∘ c) t ϑ →
        ∀ b, minimal_denominator_place_bound 𝒮 ρ (algebraMap ℚ F ∘ c) t ϑ (fun k => z b k) (3 * (N + 2) ^ 5 * h)

def matrix_height_bound_criterion : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ] [Fintype σ] [DecidableEq σ]
  (s r : ℕ) (e : Fin s ↪ σ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) ρ (c : γ → F) (t : Fin s → F) (ϑ : F) (z : Fin (card σ) → γ → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F) (Λ : ℝ), let x := 𝒮.coeff_in_W_of_sum_mem c t ϑ
  0 ≤ Λ → (∀ l, x l ≠ 0) → trivial_square_zero_spec ρ x V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i l, 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l) → 𝒮.bounded_basis_structure c t ϑ z →
  (∀ b, minimal_denominator_place_bound 𝒮 ρ c t ϑ (z b) Λ) → bounded_height_matrix_factorization x V A Λ

def germ_existence_from_polynomial_system : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] (a X L r s : ℕ) (e : Fin s ↪ σ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (x : σ ⊕ Fin r → F)
  (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin s) (σ ⊕ Fin r) F), card σ + r ≤ a → a ≤ L → 2 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i, choice_admissibility X (size L) (ρ i)) → trivial_square_zero_spec ρ x V → A = A.submatrix id .inl * V → A.submatrix id (.inl ∘ e) = 1 →
  (∀ i ∉ Set.range e, let c : Option (Fin s) → σ ⊕ Fin r := fun o => .inl (o.elim i e)
    choice_admissibility X (size L) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0) →
    ∃ (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K), 𝒢.lifting_hypotheses a X (L + threshold_power a 1) ξ ∧ 𝒢.z.val ∘ ξ = x ∧
      ξ ∘ .inl ∘ e = 𝒢.T ∘ j ∧ (∀ i, aeval ξ (ρ i) = 0) ∧ (𝒢.valuation_compatibility_state_machine_expansion a X L 3 → ∀ i, 𝒢.row_at_label 𝒢.D ξ (j i) = A i)

def height_bounds_and_denominator_clearing : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_polynomial_height_transfer_height_bound_roth_theorem_2
def iterated_map_implication : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → (∀ a, growth_function_lower_bounds a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[729]) → germ_closure_properties_height_bound_roth_theorem_2 → coordinate_dependence → germ_polynomial_height_transfer_height_bound_roth_theorem_2 → germ_structure_construction
def valuation_ring_evaluation_and_derivations : Prop := diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.derivation_evaluation_formulas → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_polynomial_height_transfer_height_bound_roth_theorem_2 → germ_to_field_specialization_transfer
def height_specialization_bounds : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → option_elimination_reduction.transcendence_height_bounds → option_elimination_reduction.diophantine_vanishing → ∀ a G G', matrix_reduction_relation a G G' →
  existence_of_integral_dependence_data a G → parameterization_transfer a G → definability_of_solution_set a G → main_dichotomy_with_growth_bound a G'
def diophantine_approximation_chain : Prop := height_exponential_bounds → linear_evaluation_bounds → subspace_height_transfer → integer_solution_height_bound
def polynomial_rename_combined_map : Prop := germ_closure_properties_height_bound_roth_theorem_2 → germ_base_case_and_morphism_compatibility → germ_specialization_extension → germ_existence_from_polynomial_system
def mv_poly_degree_monotonicity : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → germ_closure_properties_height_bound_roth_theorem_2 → germ_existence_from_polynomial_system → germ_structure_construction → germ_to_field_specialization_transfer → integer_data_specialization_preservation →
  (∀ a, main_dichotomy_with_growth_bound a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ 5]) → integer_solution_height_bound → matrix_height_bound_criterion → splitting_with_power_property
def place_determinant_log_bounds : Prop := adelic_transcendence_setup.weighted_family.finite_place_evaluation → counting_bound_with_factorization

end bounded_height_framework_2.V.height_bound_roth_theorem
