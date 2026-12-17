import Proofs.witt_poly_transfer

open scoped BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def conditional_option_eval {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1

def nullstellensatz_membership_prop : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ)
    (r : witt_vector_family p κ (witt_polynomial_ring K n ι)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (v a g h t w ℓ : witt_polynomial_ring K n ι) (u : φ → witt_polynomial_ring K n ι)
    (𝒳 : Submodule K (witt_polynomial_ring K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
    v - (1 + a * g) ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 →
    g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → t ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 → w ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 → h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
    ℓ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 → ℓ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 2) → 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → 𝒳 ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 1) →
    (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k, X - u f * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
      X - u f * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 0) ∧
      g * (X - u f * B) ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) →
    g * h ∈ (𝒳 ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → ℓ - (t * h + v * w) ∈
        bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r →
    ℓ ∈ bounded_height_framework.null p K n k' r τ γ (conditional_option_eval v u) 3

def frobenius_and_eval_properties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ),
    0 < n →
    (∀ F : MvPolynomial ι ℤ, map_stab p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
      (aeval (teichm_ller_lift p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
    (∀ (κ : Type) (r : witt_vector_family p κ (witt_polynomial_ring K n ι)) (k : ℕ) (i : κ), 1 ≤ k →
      (r i).coeff 0 ^ p ^ (n - 1) ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r) ∧
    (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
      map_stab p (fun _ : ι => n) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree)) ∧
    ∀ (F : MvPolynomial ι K) (z : ι → ℤ),
      ev K _ (int_to_witt_vector p K z) (map_stab p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F

def log_approximation_existence_number_field_height_closure : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ bounded_height_framework.negation_vector (1 + a * d ^ E) ∧
    bounded_height_framework.negation_vector (1 + a * d ^ E) ≤ X + E * bounded_height_framework.negation_vector d + 2 ∧ bounded_height_framework.negation_vector a ≤ X + 1

def eval_log_height_bound : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ),
    F.totalDegree ≤ k → 0 ≤ A → 0 ≤ B → (∀ a, bounded_height_framework.negation_vector (F.coeff a) ≤ A) → (∀ l, bounded_height_framework.negation_vector (z l) ≤ B) →
      bounded_height_framework.negation_vector (eval z F) ≤ A + k * B + k * Fintype.card ι

abbrev bounded_degree_finsupp (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}

abbrev tagged_sum_type (α β σ : Type) (κ : ℕ) : Type :=
  (α ⊕ β) ⊕ (Fin 3 ⊕ bounded_degree_finsupp σ κ ⊕ bounded_degree_finsupp σ κ × bounded_degree_finsupp σ κ ⊕
    bounded_degree_finsupp σ κ × bounded_degree_finsupp σ κ)

abbrev simple_tagged_sum_type (β σ : Type) (κ : ℕ) : Type :=
  β ⊕ (Fin 2 ⊕ bounded_degree_finsupp σ κ × bounded_degree_finsupp σ κ)

def auxiliary_bound_expression_number_field_height_closure (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m +
    2 * (k' + E + κ + 1) + a + 2

def homogenize_from_univariate {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)

def rational_clearing_denominators : Prop :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
    ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ bounded_height_framework.negation_vector N ≤ Fintype.card ι * B ∧
      (∀ l, bounded_height_framework.negation_vector (x l) ≤ Fintype.card ι * B) ∧
      ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N

def coprime_decomposition_bound_number_field_height_closure : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 →
    (∀ f, a f ≠ 0 ∧ d f ≠ 0) → (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
    ∃ u A B lam mu : φ → ℤ,
      (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
        bounded_height_framework.negation_vector (u f) ≤ bounded_height_framework.negation_vector (a f) ∧ bounded_height_framework.negation_vector (A f) ≤ bounded_height_framework.negation_vector (a f) ∧ bounded_height_framework.negation_vector (B f) ≤ bounded_height_framework.negation_vector b ∧
            bounded_height_framework.negation_vector (lam f) ≤ bounded_height_framework.negation_vector (a f) ∧
        bounded_height_framework.negation_vector (mu f) ≤ bounded_height_framework.negation_vector b + bounded_height_framework.negation_vector (d f) + 1) ∧
      Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
      ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤
        ∑ f, bounded_height_framework.negation_vector (u f)

def log_product_split : Prop :=
  ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
    ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) +
        Real.log |(y : ℝ)|

abbrev composite_tag_type (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3

abbrev variable_index_type_number_field_height_closure (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2

section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)

def base_polynomial_number_field_height_closure (σ ν : Type) (T : Finset φ) : MvPolynomial (composite_tag_type σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))

def shifted_variable_number_field_height_closure (σ : Type) (f : Option φ) : MvPolynomial (composite_tag_type σ ν φ) ℤ :=
  X (.inl (some (.inr (bi f))))

def base_term_number_field_height_closure : MvPolynomial (composite_tag_type σ ν φ) ℤ :=
  rename .inl (homogenize_from_univariate k D) * (shifted_variable_number_field_height_closure bi σ none * base_polynomial_number_field_height_closure σ ν Finset.univ)

def case_polynomial : variable_index_type_number_field_height_closure ζ φ → MvPolynomial (composite_tag_type σ ν φ) ℤ
  | .inl (f, w) => rename .inl (homogenize_from_univariate k (b f w)) * (X (.inr (.inl f)) *
      shifted_variable_number_field_height_closure bi σ none * base_polynomial_number_field_height_closure σ ν Finset.univ)
  | .inr (f, i) => rename .inl (homogenize_from_univariate k D) * (base_polynomial_number_field_height_closure σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * shifted_variable_number_field_height_closure bi σ (some f) * X (.inr (.inl none)) ^ a
      else shifted_variable_number_field_height_closure bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) *
          X (.inr (.inl (some f))) ^ a))

end

def degree_bound_formula_number_field_height_closure (n k k' degree_param h_card_bound_6 n_param homogeneous_dynamical_system : ℕ) : ℕ :=
  8 * (n * k + 2) * (n_param + 1) * (degree_param + h_card_bound_6 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * homogeneous_dynamical_system + n * k + 3

end multivariate_polynomial_homogeneous.number_field_height_closure
