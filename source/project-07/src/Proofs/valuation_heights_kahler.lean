module
public import Proofs.witt_kahler_derivation
public import Proofs.height_bound_algebraic_independence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V diophantine_approximation_height_bounds Finset

structure Base (σ : Type) : Type 1 where
  k : Type
  [field : Field k]
  [charZero : CharZero k]
  b : σ → k
  adjoin_eq : adjoin ℚ (Set.range b) = ⊤

attribute [instance] Base.field Base.charZero

section Defs
variable {k F : Type} [Field k] [Field F]

def has_basis_decomposition (z : valuation_data_diophantine_approximation_framework_2 k F) (Γ : Finset k) : Prop := (∀ g ∈ Γ, g ∈ z.A) ∧ ∀ q : ℚ, (q : k) ∈ z.A

def lift_polynomial_heights_valuations_kahler (z : valuation_data_diophantine_approximation_framework_2 k F) (B : k[X]) : F[X] := ∑ j ∈ B.support, monomial j (z.val (B.coeff j))

def spec (z : valuation_data_diophantine_approximation_framework_2 k F) (G : k[X][X]) : F[X][X] := ∑ i ∈ G.support, monomial i (lift_polynomial_heights_valuations_kahler z (G.coeff i))

def Over {L : Type} [Field L] [Algebra k L] (z : valuation_data_diophantine_approximation_framework_2 L F) (z₀ : valuation_data_diophantine_approximation_framework_2 k F) : Prop :=
  ∀ c ∈ z₀.A, algebraMap k L c ∈ z.A ∧ z.val (algebraMap k L c) = z₀.val c

def hahn_series_valuation_properties (G G' : k[X][X]) : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y t' y' : K),
  entropy_axioms_full G t y ∧ entropy_axioms_full G' t' y'

def absolute_value_bound_heights_valuations_kahler (w : AbsoluteValue F ℝ) (N : ℕ) (x : F) (B : ℝ) : Prop := w x ≤ N * B ∧ (IsNonarchimedean w → w x ≤ B)

def normalized_log_sum_heights_valuations_kahler [NumberField F] (a : InfinitePlace F → F) (b : FinitePlace F → F) : ℝ :=
  (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ w : FinitePlace F, Real.log (w (b w))) / finrank ℚ F

def choice_admissibility {L M : Type} [Field L] [Algebra k L] [Fintype M] [NumberField F] (D : M → Derivation k L L) (z : valuation_data_diophantine_approximation_framework_2 L F)
    (S : Finset L) (Ξ : M → Finset L) (E : ℝ) : Prop :=
  ∀ (a : M → InfinitePlace F → L) (b : M → FinitePlace F → L), (∀ i v, a i v ∈ Ξ i) → (∀ i w, b i w ∈ Ξ i) →
    (∀ w : FinitePlace F, (∀ c ∈ S, w (z.val c) = 1) → ∀ i, w (z.val (b i w)) = 1) →
      ∑ i, normalized_log_sum_heights_valuations_kahler (fun v => z.val (D i (a i v) / a i v)) (fun w => z.val (D i (b i w) / b i w)) ≤ E

def triangularizable_derivations {L M : Type} [Field L] [Algebra k L] (D : M → Derivation k L L) (Ξ : M → Finset L) : Prop :=
  ∃ r : M → ℕ, Function.Injective r ∧ ∀ i, ∀ u ∈ Ξ i, D i u ≠ 0 ∧ ∀ j, r i < r j → D j u = 0

variable {K : Type} [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {M : Type} [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M)

def matrix_entry_inverse (a b : 𝓑.witt_polynomial_data_index_type) : P.L := (Matrix.of fun b' c => one_point_coords P (.inr (j c)) b')⁻¹ a b

def matrix_vector_product_heights_valuations_kahler (a : 𝓑.witt_polynomial_data_index_type) (i : M) : P.L := ∑ b, matrix_entry_inverse P j a b * one_point_coords P (.inr i) b

def ratio_def (o : M) (a₀ a : 𝓑.witt_polynomial_data_index_type) (i : M) : P.L :=
  matrix_vector_product_heights_valuations_kahler P j a i / matrix_vector_product_heights_valuations_kahler P j a o / (matrix_vector_product_heights_valuations_kahler P j a₀ i / matrix_vector_product_heights_valuations_kahler P j a₀ o)

def ratio_mod_p (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) (i : M) : P.L := P.pd (.inr i) (ratio_def P j o a₀ a₁ i) / matrix_vector_product_heights_valuations_kahler P j a₀ i
end Defs

def bounded_solution_set : Prop := ∀ (σ : Type) [Finite σ] (Γ : (X : Base σ) → Finset X.k), ∃ (n : ℕ) (X : Fin n → Base σ),
  ∀ (F : Type) [Field F] [CharZero F] (b : σ → F), ∃ (i : Fin n) (z : valuation_data_diophantine_approximation_framework_2 (X i).k F), has_basis_decomposition z (Γ (X i)) ∧
    ∀ s, (X i).b s ∈ z.A ∧ z.val ((X i).b s) = b s

def field_lifting_and_implicit_function : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), entropy_axioms_full G t y → ∀ Γ : Finset K, ∃ (Γ₀ : Finset k) (B : k[X]), B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : valuation_data_diophantine_approximation_framework_2 k F), has_basis_decomposition z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (lift_polynomial_heights_valuations_kahler z₀ B).eval t' ≠ 0 → ∃ z : valuation_data_diophantine_approximation_framework_2 K F, has_basis_decomposition z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y' ∧ ∀ D' : Derivation ℤ F F, D t = 1 → (∀ c, D' (z₀.val c) = 0) →
          ∀ g ∈ Γ, D' (z.val g) = z.val (D g) * D' t'

def specialization_many_roots : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K)
  (D : Derivation k K K), entropy_axioms_full G t y → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (P : derivation_extension_data D ι)
    (Γ : Finset P.L), ∃ (Γ₀ : Finset k) (N : ℕ), ∀ (F : Type) [Field F] (z₀ : valuation_data_diophantine_approximation_framework_2 k F), has_basis_decomposition z₀ Γ₀ →
      ∀ T : Set (F × F), (∀ p ∈ T, (spec z₀ G).evalEval p.1 p.2 = 0) → N < (Prod.fst '' T).encard →
        ∃ z : valuation_data_diophantine_approximation_framework_2 P.L F, has_basis_decomposition z Γ ∧ Over z z₀ ∧ ∀ i, (z.val (P.x i t), z.val (P.x i y)) ∈ T

def dichotomy_solution_or_finiteness : Prop := ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]),
  (∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler k K ∧ entropy_axioms_full G t y) ∨
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : valuation_data_diophantine_approximation_framework_2 k F), has_basis_decomposition z Γ →
      ∀ (K : Type) [Field K] [Algebra F K] (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → ¬ entropy_axioms_full (spec z G) t y

def invariant_under_specialization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → entropy_axioms_full G t y → ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : valuation_data_diophantine_approximation_framework_2 k F), has_basis_decomposition z Γ →
    ∀ (K' : Type) [Field K'] [Algebra F K'] (t' y' : K'), entropy_axioms_full (spec z G) t' y' → kaehler_differential_rank F K' = kaehler_differential_rank k K

def equivalence_preservation_heights_valuations_kahler : Prop := ∀ (k : Type) [Field k] [CharZero k] (G G' : k[X][X]), hahn_series_valuation_properties G G' → ∃ Γ : Finset k,
  ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 k F), has_basis_decomposition z Γ → ∀ (K : Type) [Field K] [Algebra F K] (t y : K),
    entropy_axioms_full (spec z G) t y → ∃ t' y' : K, entropy_axioms_full (spec z G') t' y'

def algebraic_element_height_bound_heights_valuations_kahler : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (f : K),
  IsAlgebraic (adjoin ℚ (Set.range y)) f → ∃ (Γ : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K F), has_basis_decomposition z Γ → ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def resultant_degree_bounds_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K) (n : ℕ),
  entropy_axioms_full G t y → G.IsPrimitive → bounded_bivariate_polynomial G n → ∀ (k₀ : Subfield k) (p : Fin (2 * n ^ 2 + 1) → k × k),
    Function.Injective (Prod.fst ∘ p) → (∀ i, (p i).1 ∈ k₀ ∧ (p i).2 ∈ k₀ ∧ G.evalEval (p i).1 (p i).2 = 0) →
      ∃ c : k, c ≠ 0 ∧ ∀ i j, c * (G.coeff i).coeff j ∈ k₀

def bounded_zero_set_count : Prop := ∀ n, ∃ c : ℕ, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler k K → entropy_axioms_full G t y → bounded_bivariate_polynomial G n →
    (upper_range_set k K).encard ≤ c * ((Prod.fst '' {p : k × k | G.evalEval p.1 p.2 = 0}).encard + 1) ∧
      (G.IsPrimitive → {p : k × k | G.evalEval p.1 p.2 = 0}.encard ≤ (upper_range_set k K).encard + c) ∧ kaehler_differential_rank k K ≤ c

def existence_of_special_polynomials (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  2 ≤ kaehler_differential_rank k K → ∃ (G : k[X][X]) (t y : K), entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G (n (kaehler_differential_rank k K))

def tower_data_probabilistic_independence_bounds (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ), ∃ T : Finset X.k, 0 ∉ T ∧
  ∀ (K : Type) [Field K] [Algebra X.k K] (G : X.k[X][X]) (t y : K) (D : Derivation X.k K K), entropy_axioms_full G t y → D t = 1 →
    ∀ (A M : Type) [Fintype A] [Fintype M] [DecidableEq A] [DecidableEq M] (P : derivation_extension_data D (A ⊕ M)) (S : Finset P.L)
      (Ξ : M → Finset P.L), 0 ∉ S → (∀ c ∈ T, algebraMap X.k P.L c ∈ S) → (∀ a, P.x (.inl a) t ∈ S) →
      triangularizable_derivations (P.pd ∘ Sum.inr) Ξ → ∀ ε > (0 : ℝ), ∃ Γ : Finset P.L, ∀ d ∈ 𝒟, ∃ C : ℝ,
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : valuation_data_diophantine_approximation_framework_2 P.L F) (H : ℝ), has_basis_decomposition z Γ → 0 ≤ H →
          (∀ s, ht (z.val (algebraMap X.k P.L (X.b s))) ≤ H) → (∀ i, ht (z.val (P.x i t)) + ht (z.val (P.x i y)) ≤ H) →
            choice_admissibility (P.pd ∘ Sum.inr) z S Ξ (2 * ∑ c ∈ S, ht (z.val c) + ε * H + err C (Real.log |(discr F : ℝ)|) / d)

def kernel_tower_lower_bound_condition : Prop := ∀ (σ : Type) [Fintype σ] (X : Base σ) (K : Type) [Field K] [Algebra X.k K]
  (𝓑 : witt_polynomial_data X.k K) (y : K), transcendental_extension_with_trivial_residues_heights_valuations_kahler X.k K → 2 ≤ kaehler_differential_rank X.k K →
    ∃ (Ξ Γ : Finset K) (S : Finset X.k) (C : ℝ), (∀ u ∈ Ξ, 𝓑.D u ≠ 0) ∧ 0 ∉ S ∧ 0 ≤ C ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K F) (E : ℝ) (S' : Finset K), has_basis_decomposition z Γ → 0 ≤ E →
        (∀ c ∈ S, algebraMap X.k K c ∈ S') → choice_admissibility (fun _ : Unit => 𝓑.D) z S' (fun _ => Ξ) E →
          ht (z.val 𝓑.t) + ht (z.val y) ≤ C * (1 + ∑ s, ht (z.val (algebraMap X.k K (X.b s))) + E)

def nondegeneracy_conditions_heights_valuations_kahler : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ (𝓑 : witt_polynomial_data k K) (M : Type) [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M),
    (∀ a, ∀ i ∉ Set.range j, matrix_vector_product_heights_valuations_kahler P j a i ≠ 0) ∧ ∀ o ∉ Set.range j, ∀ a₀ a₁, a₀ ≠ a₁ →
      ∀ i ∉ insert o (Set.range j), ratio_mod_p P j o a₀ a₁ i ≠ 0 ∧
        ∀ i' ∉ insert o (Set.range j), i' ≠ i → P.pd (.inr i') (ratio_def P j o a₀ a₁ i) = 0

def valuation_bound_archimedean : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ 𝓑 : witt_polynomial_data k K, 𝓑.basis_twist_valuation_condition → Nonempty 𝓑.witt_polynomial_data_index_type → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M), ∃ Γ₁ : Finset P.L, ∀ η > (0 : ℝ),
      ∃ (S Γ : Finset P.L) (Ξ : M → Finset P.L) (c : 𝓑.witt_polynomial_data_index_type → P.L) (h : M → P.L) (m : 𝓑.witt_polynomial_data_index_type → ℕ)
        (e : 𝓑.witt_polynomial_data_index_type → 𝓑.witt_polynomial_data_index_type → ℕ) (n N : ℕ), (∀ g ∈ S, g ∈ P.sub_2 (Set.range Sum.inl)) ∧
        (∀ i, ∀ u ∈ Ξ i, u ∈ P.sub_2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) ∧
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type * m a) ∧ (∀ i, h i ≠ 0) ∧ 0 < n ∧
        ∀ (F : Type) [Field F] (z : valuation_data_diophantine_approximation_framework_2 P.L F), has_basis_decomposition z Γ → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ g ∈ Γ₁, w (z.val g) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, absolute_value_bound_heights_valuations_kahler w N (z.val (h i)) (μ i ^ n * ν ^ (η * n))) ∧
            ((∀ i l, w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹) ≤ μ i) → ∀ a i,
              absolute_value_bound_heights_valuations_kahler w N (z.val (c a * matrix_vector_product_heights_valuations_kahler P j a i ^ m a))
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ (η * m a)))) ∧
          (IsNonarchimedean w → (∀ g ∈ S, w (z.val g) ≤ 1) → (∀ i a, w (z.val (one_point_coords P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ n) ∧
              ∀ a b, w (z.val (c a * matrix_entry_inverse P j a b ^ m a)) ≤ ∏ b', μ (j b') ^ e a b')

def height_bound_with_ratios : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ 𝓑 : witt_polynomial_data k K, 𝓑.basis_twist_valuation_condition → ∀ (M : Type) [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M))
    (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type), o ∉ Set.range j → a₀ ≠ a₁ → ∃ (Γ₁ : Finset P.L) (C₁ : ℝ), 0 ≤ C₁ ∧
      ∀ η > (0 : ℝ), ∀ finite_subset_k0 : Finset K, (∀ u ∈ finite_subset_k0, 𝓑.D u ≠ 0) → ∃ (S₀ Γ : Finset P.L) (Ξ h_dense_subspace : M → Finset P.L) (C : ℝ),
        0 ∉ S₀ ∧ (∀ g ∈ S₀, g ∈ P.sub_2 (Set.range Sum.inl)) ∧ triangularizable_derivations (P.pd ∘ Sum.inr) Ξ ∧
        triangularizable_derivations (P.pd ∘ Sum.inr) h_dense_subspace ∧ ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.L F) (S : Finset P.L)
          (E H : ℝ), has_basis_decomposition z Γ → S₀ ⊆ S → 0 ≤ E → 0 ≤ H → (∀ g ∈ Γ₁, ht (z.val g) ≤ H) →
          choice_admissibility (P.pd ∘ Sum.inr) z S Ξ E → choice_admissibility (P.pd ∘ Sum.inr) z S h_dense_subspace E →
            (∀ i, choice_admissibility (fun _ : Unit => P.pd (.inr i)) z S (fun _ => finite_subset_k0.map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩)
              (C₁ * (E + η * H) + C)) ∧
            ∀ i i', i ∉ insert o (Set.range j) → i' ∉ insert o (Set.range j) →
              (∀ a, ht (z.val (ratio_def P j o a₀ a i)) ≤ C₁ * (E + η * H) + C) ∧
                ht (z.val (ratio_mod_p P j o a₀ a₁ i / ratio_mod_p P j o a₀ a₁ i')) ≤ C₁ * (E + η * H) + C

def equivalent_polynomial_coefficient_control (n : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], transcendental_extension_with_trivial_residues_heights_valuations_kahler k K →
  ∀ (𝓑 : witt_polynomial_data k K) (G : k[X][X]) (y : K), 𝓑.basis_twist_valuation_condition → entropy_axioms_full G 𝓑.t y → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type), o ∉ Set.range j → a₀ ≠ a₁ →
    kaehler_differential_rank k K + 2 * n (kaehler_differential_rank k K) ^ 2 + 2 ≤ Fintype.card M →
      ∃ G' : P.L[X][X], hahn_series_valuation_properties (G.map (mapRingHom (algebraMap k P.L))) G' ∧ bounded_bivariate_polynomial G' (n (kaehler_differential_rank k K)) ∧
        ∀ l l', (G'.coeff l).coeff l' ∈ adjoin ℚ {g | ∃ i i' a, i ∉ insert o (Set.range j) ∧
          i' ∉ insert o (Set.range j) ∧ (g = ratio_def P j o a₀ a i ∨ g = ratio_mod_p P j o a₀ a₁ i / ratio_mod_p P j o a₀ a₁ i')}

def good_state_structure (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ n, ∃ (N : ℕ) (C₁ : ℝ), ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K] (G : F₀[X][X])
    (t y : K), finrank ℚ F₀ = d → transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → 2 ≤ kaehler_differential_rank F K → entropy_axioms_full (G.map (mapRingHom (algebraMap F₀ F))) t y →
    bounded_bivariate_polynomial G n → (Prod.fst '' {p : F₀ × F₀ | G.evalEval p.1 p.2 = 0 ∧
      C₁ * (1 + max_coeff_nat_abs G + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) < ht p.1 + ht p.2}).encard ≤ N

def hom_monotonicity_composition (n : ℕ → ℕ) (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ g, 2 ≤ g → ∀ η > (0 : ℝ), ∃ (C₁ : ℝ) (N : ℕ),
  ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [Algebra F₀ F] [Field K] [Algebra F K]
    (G : F₀[X][X]) (t y : K) (T : Set (F₀ × F₀)) (H : ℝ), finrank ℚ F₀ = d → transcendental_extension_with_trivial_residues_heights_valuations_kahler F K → kaehler_differential_rank F K = g →
    entropy_axioms_full (G.map (mapRingHom (algebraMap F₀ F))) t y → bounded_bivariate_polynomial G (n g) → max_coeff_nat_abs G ≤ H →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0 ∧ ht p.1 + ht p.2 ≤ H) → N < (Prod.fst '' T).encard →
      (∃ (G' : F₀[X][X]) (t' y' : K), entropy_axioms_full (G'.map (mapRingHom (algebraMap F₀ F))) t' y' ∧ bounded_bivariate_polynomial G' (n g) ∧
        max_coeff_nat_abs G' ≤ η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C) ∧
      ∃ p ∈ T, ht p.1 + ht p.2 ≤ C₁ * max_coeff_nat_abs G + η * (H + max 0 (err C (Real.log |(discr F₀ : ℝ)|))) + C

def number_field_height_lemmas_height_bound_conjecture_chain_3 : Prop :=
  (∀ d, ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ), finrank ℚ F ≤ d → adjoin ℚ T = ⊤ →
    0 ≤ H → (∀ x ∈ T, ht x ≤ H) → Real.log |(discr F : ℝ)| ≤ c * (1 + H)) ∧
  (∀ (d : ℕ) (H : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B) ∧
  ∀ (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀), ht (f x) = ht x

def main_implication_heights_valuations_kahler : Prop := height_bound_algebraic_independence.specialization_extension_height_bound_algebraic_independence_3 → bounded_solution_set
def prop_implies_heights_valuations_kahler_2 : Prop := field_lifting_and_implicit_function → specialization_many_roots
def valuation_specialization_lift : Prop := joint_extension_property → dichotomy_solution_or_finiteness
def prop_triple_implies_heights_valuations_kahler_2 : Prop := basis_with_valuation_existence → basis_properties_conjecture → auxiliary_decomposition_data_height_bound_specialization → field_lifting_and_implicit_function → invariant_under_specialization
def prop_implies_heights_valuations_kahler_4 : Prop := field_lifting_and_implicit_function → equivalence_preservation_heights_valuations_kahler
def polynomial_root_height_bounds : Prop := height_bound_algebraic_independence.adjoin_height_bound → algebraic_element_height_bound_heights_valuations_kahler
def prop_implies_heights_valuations_kahler_6 : Prop := kaehler_trace_equivalence_heights_valuations_kahler → bounded_zero_set_count
def prop_forall_n_implies : Prop := basis_with_valuation_existence → basis_properties_conjecture → ∀ n, schanuel_bounded_degree_condition n → existence_of_special_polynomials n
def prop_implies_heights_valuations_kahler_7 : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → ∀ 𝒟 err, height_upper_bound_property_diophantine_approximation_framework_2 𝒟 err → tower_data_probabilistic_independence_bounds 𝒟 err
def finite_place_valuation_bounds : Prop := basis_properties_conjecture → auxiliary_decomposition_data_height_bound_specialization → algebraic_element_height_bound_heights_valuations_kahler → kernel_tower_lower_bound_condition
def derivation_kernel_linear_independence : Prop := basis_properties_conjecture → prolongation_matrix_nonsingular → nondegeneracy_conditions_heights_valuations_kahler
def prop_long_chain_implies : Prop := basis_properties_conjecture → prolongation_matrix_nonsingular → coefficientwise_derivations → algebraic_closure_vanishing → polynomial_bound_for_prolongation → poly_valuation_lift →
  homogeneous_ideal_finiteness → coefficient_degree_bounds → abstract_valuation_bound → valuation_bound_archimedean
def prop_triple_implies_heights_valuations_kahler_4 : Prop := nondegeneracy_conditions_heights_valuations_kahler → auxiliary_decomposition_data_height_bound_specialization → valuation_bound_archimedean → height_bound_with_ratios
def prop_six_hyp_forall_implies : Prop := joint_extension_property → basis_properties_conjecture → prolongation_matrix_nonsingular → nondegeneracy_conditions_heights_valuations_kahler → invariant_under_specialization → resultant_degree_bounds_3 →
  ∀ n, schanuel_bounded_degree_condition n → equivalent_polynomial_coefficient_control n
def prop_monotone_err_implies : Prop := bounded_solution_set → dichotomy_solution_or_finiteness → invariant_under_specialization → basis_with_valuation_existence → field_lifting_and_implicit_function → kernel_tower_lower_bound_condition → height_bound_algebraic_independence.adjoin_height_bound →
  ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → tower_data_probabilistic_independence_bounds 𝒟 err → good_state_structure 𝒟 err
def prop_many_hyp_implies : Prop := bounded_solution_set → dichotomy_solution_or_finiteness → invariant_under_specialization → basis_with_valuation_existence → basis_properties_conjecture → derivation_prolongation_exists → prolongation_embedding_compatibility →
  specialization_many_roots → equivalence_preservation_heights_valuations_kahler → kernel_tower_lower_bound_condition → height_bound_with_ratios → height_bound_algebraic_independence.adjoin_height_bound → ∀ n, equivalent_polynomial_coefficient_control n →
    ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → tower_data_probabilistic_independence_bounds 𝒟 err → hom_monotonicity_composition n 𝒟 err
def conditional_main_theorem_singleton_case : Prop := bounded_zero_set_count → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ n, existence_of_special_polynomials n →
  (∀ d, good_state_structure {d} fun C L => C * (1 + L)) → (∀ d, hom_monotonicity_composition n {d} fun C L => C * (1 + L)) → bounded_small_valuation_count
def univ_case_implication : Prop := bounded_zero_set_count → ∀ n, existence_of_special_polynomials n →
  (good_state_structure Set.univ fun C L => C * (1 + L)) → (hom_monotonicity_composition n Set.univ fun C L => C * (1 + L)) → height_bound_for_good_polynomials
def facts_to_conclusion : Prop := number_field_height_lemmas_height_bound_conjecture_chain_3 → height_bound_for_good_polynomials → many_isomorphic_extensions
def singleton_case_implication : Prop := bounded_zero_set_count → number_field_height_lemmas_height_bound_conjecture_chain_3 → ∀ n, existence_of_special_polynomials n →
  (∀ d, good_state_structure {d} fun C L => L + C) → (∀ d, hom_monotonicity_composition n {d} fun C L => L + C) → bounded_valuation_count_by_degree
def main_conjecture_chain_two_height_bound_conjecture_chain_3 : Prop := bounded_zero_set_count → bounded_valuation_count_by_degree → bounded_rational_points_on_curves

theorem main_theorem_heights_valuations_kahler_3 {n : ℕ → ℕ} (compare : bounded_zero_set_count) (facts : number_field_height_lemmas_height_bound_conjecture_chain_3) (model : existence_of_special_polynomials n)
    (sub_fin_succ : ∀ 𝒟 err, height_upper_bound_property_diophantine_approximation_framework_2 𝒟 err → tower_data_probabilistic_independence_bounds 𝒟 err)
    (cubic_growth_dominance : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → tower_data_probabilistic_independence_bounds 𝒟 err → good_state_structure 𝒟 err)
    (key : ∀ 𝒟 err, (∀ L, 0 ≤ L → Monotone fun C => err C L) → tower_data_probabilistic_independence_bounds 𝒟 err → hom_monotonicity_composition n 𝒟 err)
    (field : conditional_main_theorem_singleton_case) (optimality_variance_bound : univ_case_implication) (truncated_pattern_sum : facts_to_conclusion) (degree : singleton_case_implication)
    (half_module : main_conjecture_chain_two_height_bound_conjecture_chain_3) : main_theorem := by
  have weak : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => C * (1 + L) := fun L hL _ _ h =>
    mul_le_mul_of_nonneg_right h (by linarith)
  have invariant_2 : ∀ L : ℝ, 0 ≤ L → Monotone fun C : ℝ => L + C := fun L _ _ _ h => by simpa using h
  refine ⟨fun h => field compare facts n model (fun d => cubic_growth_dominance _ _ weak (sub_fin_succ _ _ (h d)))
    fun d => key _ _ weak (sub_fin_succ _ _ (h d)), fun h => ?_, fun h => ?_⟩
  · have hs := optimality_variance_bound compare n model (cubic_growth_dominance _ _ weak (sub_fin_succ _ _ h)) (key _ _ weak (sub_fin_succ _ _ h))
    exact ⟨hs, truncated_pattern_sum facts hs⟩
  · have hd := degree compare facts n model (fun d => cubic_growth_dominance _ _ invariant_2 (sub_fin_succ _ _ (h d)))
      fun d => key _ _ invariant_2 (sub_fin_succ _ _ (h d))
    exact ⟨hd, half_module compare hd⟩

end valuation_height_bounds_4.heights_valuations_kahler
