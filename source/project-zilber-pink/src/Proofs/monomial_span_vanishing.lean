import Mathlib
import Proofs.j_invariant_hecke_relation
import Proofs.analytic_foundation_beta

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H

open Metric Finset

noncomputable section

def monomial_product_monomial_span_quadratic_relation (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def approximable_by_witness (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def supported_antidiagonal_tuple (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def galois_descent_data_galois_descent_heights (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  monomial_product_monomial_span_quadratic_relation (x u) β * ∏ k, τ u k ^ a k

def span_of_monomials {n : ℕ} (τ : ℂ → Fin n → ℂ) (pure_shimura_bounds_composite_structure : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (pure_shimura_bounds_composite_structure → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : pure_shimura_bounds_composite_structure => mono τ x β a (u : ℂ)}

def extract_2x2_block (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def is_nonscalar_matrix (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def quadratic_relation_exists {n : ℕ} (τ : ℂ → Fin n → ℂ) (pure_shimura_bounds_composite_structure : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : pure_shimura_bounds_composite_structure → ℂ, p ∈ span_of_monomials τ pure_shimura_bounds_composite_structure x 1 1 S' ∧ p' ∈ span_of_monomials τ pure_shimura_bounds_composite_structure x 1 1 S' ∧
    p'' ∈ span_of_monomials τ pure_shimura_bounds_composite_structure x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : pure_shimura_bounds_composite_structure, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def root_set_union {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev size_m_subsets (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev supported_antidiagonal_subtype (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(supported_antidiagonal_tuple J d)

def vanishing_sum_condition (z δ' : ℕ) (c : (J' : size_m_subsets (z - 1)) → ℂ → supported_antidiagonal_subtype J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : size_m_subsets (z - 1), ∀ u ∈ U, ∑ α : supported_antidiagonal_subtype J'.1 δ', c J' u α * monomial_product_monomial_span_quadratic_relation (x u) α.1 = 0

def approximation_property_monomial_span_quadratic_relation {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def normalized_product_monomial_span_quadratic_relation (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def threshold_n_monomial_span_quadratic_relation (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def degree_bound_monomial_span_quadratic_relation (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * threshold_n_monomial_span_quadratic_relation ε - 1
def scaled_degree_bound_monomial_span_quadratic_relation (δ' : ℕ) (ε : ℝ) : ℕ := 8 * degree_bound_monomial_span_quadratic_relation δ' ε

def restricted_determinant_set {n : ℕ} (P : analytic_data_structure n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    mobius_fixed_point g (P.β u i) (P.β u k) ∧ mobius_fixed_point g' (P.β u i') (P.β u k') ∧
      (i = k → is_nonscalar_matrix g) ∧ (i' = k' → is_nonscalar_matrix g')}

def omega_injectivity : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def cardinality_bound_monomial_span_quadratic_relation_3 : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (approximable_by_witness y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def cardinality_lower_bound_monomial_span_quadratic_relation : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (supported_antidiagonal_tuple J (8 * E)).card

def ad_intertwining_condition : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (pure_shimura_bounds_composite_structure : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    galois_descent_data_galois_descent_heights z δ (pure_shimura_bounds_composite_structure : Set ℂ) x → Module.finrank ℂ (span_of_monomials τ pure_shimura_bounds_composite_structure x D 0 ∅) ≤ (approximable_by_witness z δ D).card

def finrank_insert_bound : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (pure_shimura_bounds_composite_structure : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), quadratic_relation_exists τ pure_shimura_bounds_composite_structure x S' v →
      Module.finrank ℂ (span_of_monomials τ pure_shimura_bounds_composite_structure x D E (insert v S')) ≤
        2 * Module.finrank ℂ (span_of_monomials τ pure_shimura_bounds_composite_structure x (D + E) (2 * E) S')

def sufficient_condition_monomial_span_quadratic_relation : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (pure_shimura_bounds_composite_structure : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ pure_shimura_bounds_composite_structure, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ pure_shimura_bounds_composite_structure, mobius_fixed_point (extract_2x2_block s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ pure_shimura_bounds_composite_structure, is_nonscalar_matrix (extract_2x2_block s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ pure_shimura_bounds_composite_structure, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ pure_shimura_bounds_composite_structure, τ u k = w) →
      quadratic_relation_exists τ pure_shimura_bounds_composite_structure x S' v

def bounded_degree_and_evaluation_matrix : Prop :=
  ∀ (n : ℕ) (P : analytic_data_structure n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (pure_shimura_bounds_composite_structure : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (pure_shimura_bounds_composite_structure : Set ℂ) ⊆ bounded_coefficient_condition_bounded_growth_radical →
    (∀ u ∈ pure_shimura_bounds_composite_structure, mobius_fixed_point (extract_2x2_block 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ pure_shimura_bounds_composite_structure, mobius_fixed_point (extract_2x2_block 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ pure_shimura_bounds_composite_structure, is_nonscalar_matrix (extract_2x2_block 0 (x u))) →
    (i' = k' → ∀ u ∈ pure_shimura_bounds_composite_structure, is_nonscalar_matrix (extract_2x2_block 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → galois_descent_data_galois_descent_heights z δ (pure_shimura_bounds_composite_structure : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (root_set_union S i k i' k') ℂ,
        (∃ α ∈ supported_antidiagonal_tuple J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ pure_shimura_bounds_composite_structure, ∑ α ∈ supported_antidiagonal_tuple J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : root_set_union S i k i' k' => P.β u s) (Q α) * monomial_product_monomial_span_quadratic_relation (x u) α = 0

def minimal_prime_bounds : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ product_triple_le : ℝ, 1 ≤ Λ ∧ 0 < product_triple_le ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : size_m_subsets (z - 1)) → ℂ → supported_antidiagonal_subtype J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : size_m_subsets (z - 1)) → ℂ → supported_antidiagonal_subtype J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : size_m_subsets (z - 1), Fintype.card (supported_antidiagonal_subtype J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → vanishing_sum_condition z δ' c x U → approximation_property_monomial_span_quadratic_relation c r η U t ch →
      r ≤ product_triple_le / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 product_triple_le)) ∧
              (∀ w ∈ ball (0 : ℂ) product_triple_le, ∑ γ ∈ approximable_by_witness (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖normalized_product_monomial_span_quadratic_relation x lam u β - ∑ γ ∈ approximable_by_witness (z - 2) δ' D, φ γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def height_bounds_and_monotonicity : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ product_triple_le : ℝ, 0 < product_triple_le ∧ ∃ spec_condition_a : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : size_m_subsets (z - 1)) → ℂ → supported_antidiagonal_subtype J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : size_m_subsets (z - 1)) → ℂ → supported_antidiagonal_subtype J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : size_m_subsets (z - 1), Fintype.card (supported_antidiagonal_subtype J'.1 δ') ≤ m) → spec_condition_a ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → vanishing_sum_condition z δ' c x U →
      approximation_property_monomial_span_quadratic_relation c (product_triple_le * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (scaled_degree_bound_monomial_span_quadratic_relation δ' ε : ℝ) + 2))) U t ch →
        galois_descent_data_galois_descent_heights (z - 1) (scaled_degree_bound_monomial_span_quadratic_relation δ' ε) U x

def matrix_entry_bound_monomial_span_quadratic_relation : Prop :=
  ∀ (n : ℕ) (P : analytic_data_structure n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → mobius_fixed_point g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def finite_counting_with_im_bound_monomial_span_quadratic_relation_3 : Prop :=
  ∀ (n : ℕ) (P : analytic_data_structure n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            mobius_fixed_point g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_nonscalar_matrix g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            mobius_fixed_point g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → is_nonscalar_matrix g)}.ncard : ℝ) ≤ C

def galois_module_rank_bound : Prop :=
  ∀ (n : ℕ) (P : analytic_data_structure n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, P.β u k₀ = w) → Indep P (root_set_union S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (restricted_determinant_set P i k i' k' X).Finite ∧ ((restricted_determinant_set P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem iff_monomial_span_quadratic_relation {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    combinatorial_data_structure c r η U ↔ ∃ t ch, approximation_property_monomial_span_quadratic_relation c r η U t ch := Iff.rfl

theorem empty_base_monomial_span_quadratic_relation (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : galois_descent_data_galois_descent_heights z δ ∅ x := by
  intro J left_kernel_of_one_minus_eps
  have kernel_nonzero : J.Nonempty := by
    rw [← Finset.card_pos, left_kernel_of_one_minus_eps]; omega
  obtain ⟨j, hj⟩ := kernel_nonzero
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem large_z (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : galois_descent_data_galois_descent_heights z δ U x := by
  intro J left_kernel_of_one_minus_eps
  have := J.card_le_univ
  simp at this
  omega

theorem nonempty_monomial_span_quadratic_relation (J : Finset (Fin 8)) (left_kernel_of_one_minus_eps : J.Nonempty) (E : ℕ) :
    (supported_antidiagonal_tuple J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := left_kernel_of_one_minus_eps
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [supported_antidiagonal_tuple, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : extract_2x2_block 1 x 1 0 = x 6 := rfl

end

end abc_analytic_foundation.H
