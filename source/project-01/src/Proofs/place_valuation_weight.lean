import Proofs.poly_eval_span_filtration

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def poly_q : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) ∧
  ∀ (D : ℕ) (u : L), (minpoly ℚ u).natDegree ≤ D → w u < 1 → w u ^ D ≤ w (p : L)

def lie_adjoint_and_bilinear_forms : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  ∀ (ι : Type) [Fintype ι] (a b : ι → L), Fintype.card ι + 1 < p →
    ∃ c : L, ∀ i, w (a i + c * b i) = max (w (a i)) (w (b i))

def matrix_bound_from_data : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (a b c : L),
  negation_equiv w ![a, 1] ![b, 1] = w (a - b) / (max (w a) 1 * max (w b) 1) ∧ negation_equiv w ![a, 1] ![b, 1] ≤ 1 ∧
  negation_equiv w ![a, 1] ![b, 1] = negation_equiv w ![b, 1] ![a, 1] ∧
  negation_equiv w ![a, 1] ![c, 1] ≤ max (negation_equiv w ![a, 1] ![b, 1]) (negation_equiv w ![b, 1] ![c, 1]) ∧
  (w a ≤ 1 → (negation_equiv w ![a, 1] ![b, 1] < 1 ↔ w (a - b) < 1))

def place_weight_properties : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D : ℕ) (Λ : shift_invariant_data s s' p₀)
  (a b c : FinitePlace L → L), (∀ w ∈ Λ.S, 0 < Λ.fst_2 w) ∧ Λ.global_pairing D a b = Λ.global_pairing D b a ∧
    Λ.global_pairing D a c ≤ Λ.global_pairing D a b + Λ.global_pairing D b c ∧ (1 ≤ D → Λ.global_pairing D a a = 0) ∧
    ∑ w ∈ Λ.S.filter (fun w => ¬ negation_equiv w ![a w, 1] ![b w, 1] < 1), Λ.fst_2 w ≤ Λ.global_pairing D a b

def place_weight_symmetry : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ : ℕ) (Λ : shift_invariant_data s s' p₀),
  ∃ Λ' : shift_invariant_data s' s p₀, Λ'.wt = Λ.wt

def local_parametrization_near_cusp : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : mirror_pair_structure K L) (τ : mobius_data K L)
  (x : K), S.weight_of_pair τ (S.bound_sum_involving_T6 x) = 0

def almost_finite_zeros : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (j : L →+* algebraic_closure_Q_galois_stabilizer_arithmetic),
  (∀ σ : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ s : K →+* L, j.comp s = σ) → ∀ (w : FinitePlace L) (p : ℕ), (p : ℤ) ∣ discr K → w (p : L) < 1 →
    ∃ s s' : K →+* L, s ≠ s' ∧ ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

def discriminant_log_bound_local_ring_discriminant : Prop := ∀ (K : Type) [Field K] [NumberField K],
  Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log p

def discriminant_log_bound_with_theta : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ), 0 ≤ θ →
  (∀ σ σ' : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic, σ ≠ σ' → ¬ section_data σ σ' p₀ θ) →
    Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)

def lift_scale_factor {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ :=
  if IsNonarchimedean v then 0 else 2 * r * Real.log r

def torsion_bound_explicit : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (S : Matrix (Fin r) (Fin r') L),
  (∀ c, S.mulVec c = 0 → c = 0) → ∃ g : Fin r' ↪ Fin r, (S.submatrix g id).det ≠ 0 ∧
    ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1

def valuation_shifted_count : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (M M' : Matrix (Fin r) (Fin r) L)
  (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ), M.det ≠ 0 → M'.det ≠ 0 →
  (∀ c, T.mulVec c = 0 → c = 0) → M * S = Matrix.diagonal la * (M * T) → M' * S = Matrix.diagonal la' * (M' * T) →
  0 < a → (∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i)) →
  (∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') →
    Real.log a - Real.log a' ≤ codimension_irreducible_component_dimension_3 v M + codimension_irreducible_component_dimension_3 v M' + 2 * lift_scale_factor v r

def place_wise_height_bound : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (M : Matrix (Fin r) (Fin r) L), M.det ≠ 0 →
  (∀ S : Finset (FinitePlace L), ∑ w ∈ S, codimension_irreducible_component_dimension_3 w.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)) ∧
  ∀ v : InfinitePlace L, codimension_irreducible_component_dimension_3 v.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)

def zeta_theta_valuation_subring : Prop := ∀ (L valuation_ring_structure ι : Type) [Field L] [Fintype ι] (V V' : Submodule L (valuation_ring_structure → L)) (g : ι → valuation_ring_structure → L)
  (Z Z' : Finset valuation_ring_structure), V' ≤ V → Submodule.span L (Set.range g) = V →
  (∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) →
  ∃ (z z' : Fin (rank_in_subset V Z) ↪ valuation_ring_structure) (c : Fin (rank_in_subset V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
    (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧ (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
    ∀ (v : AbsoluteValue L ℝ) (s t : valuation_ring_structure → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
      (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
      (∀ I : Finset (Fin (rank_in_subset V Z)), I.card = rank_in_subset V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
      (∀ I : Finset (Fin (rank_in_subset V Z)), I.card = rank_in_subset V' Z → ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
        Real.log a - Real.log a' ≤ codimension_irreducible_component_dimension_3 v (Matrix.of fun i l => g (c l) (z i)) +
          codimension_irreducible_component_dimension_3 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * lift_scale_factor v (rank_in_subset V Z)

def final_height_dichotomy : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D n k j : ℕ)
  (Λ : shift_invariant_data s s' p₀) (U : ℝ) (A A' : Set L) (Z Z' : Finset (L × L)) (α β α' β' : FinitePlace L → L),
  (finrank ℚ L : ℝ) ≤ U → parameterized_hypothesis_scheme U n A → parameterized_hypothesis_scheme U n A' → n ^ 2 = k + 1 → j * D ≤ k →
  (∀ z, z ∈ Z ∨ z ∈ Z' → z.1 ∈ A ∧ z.2 ∈ A') →
  (∀ G ∈ box k k, (∀ z ∈ Z, ev G z = 0) ↔ ∀ z ∈ Z', ev G z = 0) → 2 * rank_in_subset (span_evals_box L k k) Z + 1 ≤ p₀ →
  ∃ T ⊆ Z, ∃ T' ⊆ Z', T.card = rank_in_subset (span_evals_box L k k) Z ∧ T'.card = rank_in_subset (span_evals_box L k k) Z ∧
    j * (∑ z ∈ T, Λ.global_pairing D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ∑ z ∈ T', Λ.global_pairing D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ((rank_in_subset (span_evals_box L k k) Z : ℝ) - rank_in_subset (span_evals_box L (k - j * D) (k - j * D)) Z) * Λ.wt) ≤
        16 * rank_in_subset (span_evals_box L k k) Z * n * U

def box_properties : Prop := ∀ (L : Type) [Field L] (p q p' q' : ℕ) (G H : L[X][X]),
  (G ∈ box p q → H ∈ box p' q' → G * H ∈ box (p + p') (q + q')) ∧ (G ∈ box p q → H ∈ box p q → G + H ∈ box p q) ∧
  (∀ c : L, G ∈ box p q → c • G ∈ box p q) ∧ (G ∈ box p q ↔ swap G ∈ box q p) ∧
  (G ≠ 0 → H ≠ 0 → bivariate_swap_nat_degree (G * H) = bivariate_swap_nat_degree G + bivariate_swap_nat_degree H ∧ bivariate_nat_degree (G * H) = bivariate_nat_degree G + bivariate_nat_degree H) ∧
  (G ∈ box p q ↔ G.natDegree ≤ q ∧ ∀ l, (G.coeff l).natDegree ≤ p) ∧
  (∀ z : L × L, ev (swap G) z.swap = ev G z) ∧ bivariate_swap_nat_degree (swap G) = bivariate_nat_degree G ∧ bivariate_nat_degree (swap G) = bivariate_swap_nat_degree G ∧
  (∀ m, transcendental_extension_class_derivation_conductor_valuation m G → transcendental_extension_class_derivation_conductor_valuation m (swap G)) ∧
  finrank L (Submodule.span L (box p q : Set L[X][X])) = (p + 1) * (q + 1) ∧
  ∀ φ, φ ∈ span_evals_box L p q ↔ ∃ G ∈ box p q, ev G = φ

def fiber_nonvanishing_and_roots : Prop := ∀ (L : Type) [Field L] (m : ℕ) (product_finite_type : L[X][X]) (x : L), transcendental_extension_class_derivation_conductor_valuation m product_finite_type →
  ef product_finite_type x ≠ 0 ∧ (matrix_factorization_consequence product_finite_type x).card ≤ bivariate_nat_degree product_finite_type ∧ ∀ y, y ∈ matrix_factorization_consequence product_finite_type x ↔ ev product_finite_type (x, y) = 0

def grid_vanishing_and_interpolation : Prop := ∀ (L : Type) [Field L] (p q : ℕ) (A B : Finset L), p < A.card →
  (q < B.card → (∀ G ∈ box p q, (∀ z ∈ A ×ˢ B, ev G z = 0) → G = 0) ∧ rank_in_subset (span_evals_box L p q) (A ×ˢ B) = (p + 1) * (q + 1)) ∧
  ∀ y : L, rank_in_subset (span_evals_box L p q) (A ×ˢ {y}) = p + 1 ∧ ∀ G ∈ box p q, (∀ x ∈ A, ev G (x, y) = 0) → ∀ x, ev G (x, y) = 0

def tensor_product_span : Prop := ∀ (L ι : Type) [Field L] (k : ℕ) (g g' : ι → L[X]), Submodule.span L (Set.range g) = degreeLT L (k + 1) →
  Submodule.span L (Set.range g') = degreeLT L (k + 1) →
    Submodule.span L (Set.range fun (a : ι × ι) (z : L × L) => (g a.1).eval z.1 * (g' a.2).eval z.2) = span_evals_box L k k

def zero_sum_existence : Prop := ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] [FiniteDimensional L W] (product_finite_type : L[X][X]) (p q : ℕ)
  (ψ : W →ₗ[L] L[X][X]), product_finite_type ≠ 0 → bivariate_swap_nat_degree product_finite_type ≤ p → bivariate_nat_degree product_finite_type ≤ q → (∀ c, ψ c ∈ box p q) →
  (p + 1) * (q + 1) < finrank L W + (p + 1 - bivariate_swap_nat_degree product_finite_type) * (q + 1 - bivariate_nat_degree product_finite_type) → ∃ c, c ≠ 0 ∧ product_finite_type ∣ ψ c

def main_rank_bound : Prop := ∀ (L : Type) [Field L] (m p q : ℕ) (product_finite_type G : L[X][X]) (Z : Finset (L × L)), transcendental_extension_class_derivation_conductor_valuation m product_finite_type → G ∈ box p q →
  ¬ product_finite_type ∣ G → (∀ z ∈ Z, ev product_finite_type z = 0 ∧ ev G z = 0) → Z.card ≤ m ^ 2 * (p + q)

def ring_hom_commutes : Prop := ∀ (L : Type) [Field L] (m k : ℕ) (product_finite_type : L[X][X]) (Z : Finset (L × L)), transcendental_extension_class_derivation_conductor_valuation m product_finite_type → m ≤ k →
  (∀ z ∈ Z, ev product_finite_type z = 0) → 2 * m ^ 2 * k < Z.card →
    rank_in_subset (span_evals_box L k k) Z + bivariate_swap_nat_degree product_finite_type * bivariate_nat_degree product_finite_type = (bivariate_swap_nat_degree product_finite_type + bivariate_nat_degree product_finite_type) * (k + 1)

def small_height_null_vector : Prop := ∀ (L ι κ : Type) [Field L] [NumberField L] [Fintype κ] (row : ι → κ → L) (J : ℝ) (c : κ → L), 0 ≤ J →
  (∀ i, logHeight (row i) ≤ J) → c ≠ 0 → (∀ i, row i ⬝ᵥ c = 0) → ∃ c' : κ → L, c' ≠ 0 ∧ (∀ i, row i ⬝ᵥ c' = 0) ∧
    logHeight c' ≤ Fintype.card κ * J + finrank ℚ L * (Fintype.card κ : ℝ) ^ 2

def pigeonhole_height_bound_height_comparison_framework : Prop := ∀ (L : Type) [Field L] [NumberField L] (m M : ℕ) (U : ℝ) (product_finite_type : L[X][X]) (Z : Finset (L × L)),
  transcendental_extension_class_derivation_conductor_valuation m product_finite_type → 2 ≤ M → (finrank ℚ L : ℝ) ≤ U →
  (∀ z ∈ Z, ev product_finite_type z = 0 ∧ logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U) → 3 * m ^ 3 * M < Z.card →
  ∃ bounded_poly_property : Finset (L × L), bounded_poly_property.card ≤ 3 * m ^ 3 * M ∧ ∀ z, ev product_finite_type z = 0 → z ∉ bounded_poly_property →
    bivariate_nat_degree product_finite_type * (M - 1 : ℝ) * logHeight₁ z.2 ≤ bivariate_swap_nat_degree product_finite_type * M * logHeight₁ z.1 + 44 * m ^ 4 * M ^ 2 * U

def existence_of_good_step : Prop := ∀ (L : Type) [Field L] (m E : ℕ) (G : L[X][X]) (B₀ B₁ h_second_bound B₁' : L[X]), G ∈ box m m →
  B₀.natDegree ≤ E → B₁.natDegree ≤ E → h_second_bound.natDegree ≤ E → B₁'.natDegree ≤ E →
  ∃ H ∈ box (m * E) (m * E), ∀ x y : L, B₁.eval x ≠ 0 → B₁'.eval y ≠ 0 →
    (ev H (x, y) = 0 ↔ ev G (B₀.eval x / B₁.eval x, h_second_bound.eval y / B₁'.eval y) = 0)

def monomial_decomposition : Prop := ∀ (L : Type) [Field L] (m : ℕ) (relation_data_fast_growing_bounds_algebraic : L[X][X]), relation_data_fast_growing_bounds_algebraic ≠ 0 → relation_data_fast_growing_bounds_algebraic ∈ box m m →
  (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧ (∀ z, ev relation_data_fast_growing_bounds_algebraic z = 0 → ∃ product_finite_type ∈ F, ev product_finite_type z = 0) ∧ ∀ product_finite_type ∈ F, product_finite_type ∣ relation_data_fast_growing_bounds_algebraic ∧
    ∀ Z : Finset (L × L), (∀ z ∈ Z, ev product_finite_type z = 0) → Set.InjOn Prod.fst (Z : Set (L × L)) →
      Set.InjOn Prod.snd (Z : Set (L × L)) → m < Z.card → transcendental_extension_class_derivation_conductor_valuation m product_finite_type) ∧
  ∃ B : Finset L, B.card ≤ m ∧ ∀ x, x ∉ B → ef relation_data_fast_growing_bounds_algebraic x ≠ 0

def mv_poly_subst_adjoin : Prop := ∀ (L : Type) [Field L] [CharZero L] (m : ℕ) (product_finite_type : L[X][X]), transcendental_extension_class_derivation_conductor_valuation m product_finite_type →
  ∃ B : Finset L, B.card ≤ 2 * m ^ 3 + m ∧ ∀ x, x ∉ B → (ef product_finite_type x).Splits → (matrix_factorization_consequence product_finite_type x).card = bivariate_nat_degree product_finite_type

def weight_bound_via_dp : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]), transcendental_extension_class_derivation_conductor_valuation m O₁ → transcendental_extension_class_derivation_conductor_valuation m O₂ →
  ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
    ∀ x, normalization_structure O₁ O₂ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * weighted_root_sum O₁ O₂ x

end height_comparison_framework.valuation_compatible_data
