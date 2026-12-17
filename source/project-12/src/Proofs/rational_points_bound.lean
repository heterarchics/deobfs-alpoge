module
public import Proofs.diophantine_approx_bound_2
public import Proofs.cross_ratio_coprime_forms

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField Height IsDedekindDomain Real Module MvPolynomial diophantine_approximation_height_bounds

def mth_root_graph_set {F : Type} [Field F] (m : ℕ) (f : Polynomial F) : Set (F × F) :=
  {p | p.2 ^ m = f.eval p.1}

def bounded_rational_points_squarefree : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (mth_root_graph_set 2 f).encard ≤ B

def bounded_rational_points_split : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ n : ℕ, 5 ≤ n → ∃ B : ℕ, ∀ f : Polynomial F, f.natDegree = n →
    Squarefree f → Multiset.card f.roots = n → (mth_root_graph_set 2 f).encard ≤ B

def bounded_rational_points_general_m : Prop :=
  ∀ m n : ℕ, 2 ≤ m → (∃ N : ℕ, (N = n ∨ N = n + 1) ∧ m ∣ N ∧ N + 2 * m < m * N) → ∀ d : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (mth_root_graph_set m f).encard ≤ B

def bounded_elliptic_curve_integral_points : Prop :=
  ∃ B : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def affine_slope_bound_implies_rational_points_squarefree : Prop := affine_slope_growth_bound_diophantine_approximation_height_bounds → bounded_rational_points_squarefree

def uniform_linear_bound_implies_rational_points_split : Prop := uniform_linear_growth_bound → bounded_rational_points_split

def affine_slope_implies_bounded_rational_points_general : Prop := affine_slope_growth_bound_diophantine_approximation_height_bounds → bounded_rational_points_general_m

def affine_slope_implies_bounded_elliptic_integral_points : Prop := affine_slope_growth_bound_diophantine_approximation_height_bounds → bounded_elliptic_curve_integral_points

namespace mordell_heights_and_laurent_derivatives

section Defs

variable {L : Type} [Field L] [NumberField L]

def normalized_log_height_height_bounds_special_sets {ι : Type} (v : ι → L) : ℝ := logHeight v / finrank ℚ L

def sum_of_heights_height_bounds_special_sets {N : ℕ} (e : Fin N → L) : ℝ := ∑ a, ht (e a)

def prod_x_minus_e {N : ℕ} (e : Fin N → L) (x : L) : L := ∏ a, (x - e a)

def inverse_differences {N : ℕ} (e : Fin N → L) (x : L) : Fin N → L := fun a => (x - e a)⁻¹

def pairwise_inverse_diff_sum {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  normalized_log_height_height_bounds_special_sets fun p : Fin N × Fin N => inverse_differences e x p.1 - inverse_differences e x p.2

def distinct_nonzero_tuple {N : ℕ} (e : Fin N → L) : Prop := Function.Injective e ∧ ∀ a, e a ≠ 0

def unit_valuation_at_e {N : ℕ} (e : Fin N → L) (v : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ a, v.valuation L (e a) = 1 ∧ ∀ b, a ≠ b → v.valuation L (e a - e b) = 1

def good_height_sum {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : unit_valuation_at_e e v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def bad_height_sum {N : ℕ} (e : Fin N → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ unit_valuation_at_e e v), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def square_discriminant_set {N : ℕ} (e : Fin N → L) : Set L := {x | (∀ a, x ≠ e a) ∧ IsSquare (prod_x_minus_e e x)}

def pair_embedding (x : L) : Fin 2 → L := ![x, 1]

def projective_set (S : Set L) : Set (Fin 2 → L) := insert ![1, 0] (pair_embedding '' S)

def transformed_tuple {N : ℕ} (e : Fin N → L) (p q r : Fin 2 → L) : Fin N → L :=
  fun a => bounded_height_framework.cross_ratio_and_torsion_bounds.cross_ratio_ratio p q r (pair_embedding (e a))

def descent_condition {N : ℕ} (e : Fin N → L) (S : Set L) : Prop :=
  distinct_nonzero_tuple e ∧ S ⊆ square_discriminant_set e ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∀ p ∈ projective_set S, ∀ q ∈ projective_set S, ∀ r ∈ projective_set S, bounded_height_framework.cross_ratio_and_torsion_bounds.pairwise_independent ![p, q, r] →
      sum_of_heights_height_bounds_special_sets e ≤ sum_of_heights_height_bounds_special_sets (transformed_tuple e p q r)

def extended_height_sum {N k : ℕ} (e : Fin N → L) (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨ (∃ i, 1 < v.valuation L (x i)) ∨
      (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨ ∃ i a, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def prepend_one_append {K : Type} [Field K] {N k : ℕ} (e : Fin N → K) (x : Fin k → K) : Fin (N + k + 1) → K :=
  Fin.cons (α := fun _ => K) 1 (Fin.append e x)

def ideal_vanishes_at_height_bounds_special_sets {K : Type} [Field K] [CharZero K] {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (e : Fin N → K) : Prop :=
  ∀ p ∈ P, aeval e p = 0

def prime_ideal_conditions {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) : Prop :=
  P.IsPrime ∧ (∀ a, X a ∉ P) ∧ ∀ a b, a ≠ b → X a - X b ∉ P

def ring_hom_from_pq {K : Type} [Field K] [CharZero K] {N k : ℕ} (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ))
    (e : Fin N → K) (x : Fin k → K) : K :=
  eval₂ (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K).toRingHom x G

def linear_bound_t_over_d_plus_c (d : ℕ) (C t : ℝ) : ℝ := t / d + C

def scaled_one_plus_t (_d : ℕ) (C t : ℝ) : ℝ := C * (1 + t)

def uniform_bounded_special_set_property : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (S : Set L), descent_condition e S → S.Finite → S.encard ≤ B

def bounded_special_set_property : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, 6 ≤ N → Even N → ∃ B : ℕ,
    ∀ (e : Fin N → L) (S : Set L), descent_condition e S → S.Finite → S.encard ≤ B

def Frame : Prop := uniform_bounded_special_set_property → bounded_rational_points_squarefree

def bounded_special_set_implies_bounded_rational_points_split : Prop := bounded_special_set_property → bounded_rational_points_split

def non_archimedean_height_contribution {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : unit_valuation_at_e e v ∧ 1 < v.valuation L x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ L

def finite_height_of_element {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : unit_valuation_at_e e v ∧ ∃ a, v.valuation L (x - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def height_lower_bound_via_inverse_differences : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L), distinct_nonzero_tuple e → (∀ a, x ≠ e a) →
    pairwise_inverse_diff_sum e x - log 2 ≤ normalized_log_height_height_bounds_special_sets (inverse_differences e x) - non_archimedean_height_contribution e x

def close_point_height_upper_bound : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    distinct_nonzero_tuple e → (∀ a, x ≠ e a) → IsSquare (prod_x_minus_e e x) → finite_height_of_element e x ≤ 3 / 4 * pairwise_inverse_diff_sum e x

def modular_action_structure : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    distinct_nonzero_tuple e → (∀ a, x ≠ e a) → IsSquare (prod_x_minus_e e x) →
      pairwise_inverse_diff_sum e x / 4 - log 2 ≤ normalized_log_height_height_bounds_special_sets (inverse_differences e x) - good_height_sum e x

def implication_to_padic_alg_cl : Prop := height_lower_bound_via_inverse_differences → close_point_height_upper_bound → modular_action_structure

def bounded_special_count_by_complexity : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L),
    distinct_nonzero_tuple e → bad_height_sum e ≤ C * (sum_of_heights_height_bounds_special_sets e + 1)

def height_by_complexity_bound : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    distinct_nonzero_tuple e → (∀ a, x ≠ e a) → ht x ≤ pairwise_inverse_diff_sum e x + C * (sum_of_heights_height_bounds_special_sets e + 1)

def triple_small_height_bound : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (η : ℝ) (p q r : L),
    distinct_nonzero_tuple e → p ≠ q → q ≠ r → p ≠ r → (∀ a, p ≠ e a ∧ q ≠ e a ∧ r ≠ e a) →
    pairwise_inverse_diff_sum e p ≤ η * (sum_of_heights_height_bounds_special_sets e + 1) → pairwise_inverse_diff_sum e q ≤ η * (sum_of_heights_height_bounds_special_sets e + 1) →
    pairwise_inverse_diff_sum e r ≤ η * (sum_of_heights_height_bounds_special_sets e + 1) →
      sum_of_heights_height_bounds_special_sets (transformed_tuple e (pair_embedding p) (pair_embedding q) (pair_embedding r)) ≤ C * η * (sum_of_heights_height_bounds_special_sets e + 1) + C

def ultraproduct_transfer_framework : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ c > (0 : ℝ), ∀ T : ℝ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L), descent_condition e S →
      {x ∈ S | ¬ (c * (ht x + sum_of_heights_height_bounds_special_sets e + 1) ≤ pairwise_inverse_diff_sum e x ∧ T ≤ ht x + sum_of_heights_height_bounds_special_sets e + 1)}.encard ≤ B

def main_implication_heights_valuations_kahler : Prop := height_by_complexity_bound → triple_small_height_bound → bounded_height_framework.cross_ratio_and_torsion_bounds.bounded_log_height_finite → ultraproduct_transfer_framework

def discriminant_bound_for_subfields : Prop :=
  ∀ N D : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (z y : ℕ → L), Monotone (fun j => ht (z j)) → (∀ j, y j ^ 2 = prod_x_minus_e e (z j)) →
      ∃ i, i + R ≤ (Nat.log 2 D + 1) * R ∧ ∃ K : IntermediateField ℚ L, (∀ a, e a ∈ K) ∧
        (∀ j, i ≤ j → j < i + R → z j ∈ K ∧ y j ∈ K) ∧
          log |(discr K : ℝ)| ≤ C * (sum_of_heights_height_bounds_special_sets e + 1 + ht (z i))

def auxiliary_polynomial_height_bound_height_bounds_special_sets (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), prime_ideal_conditions P → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ (e : Fin N → L) (x : Fin k → L),
        ideal_vanishes_at_height_bounds_special_sets P e → distinct_nonzero_tuple e → (∀ i a, x i ≠ e a) → ring_hom_from_pq G e x ≠ 0 →
          ∑ i, normalized_log_height_height_bounds_special_sets (inverse_differences e (x i)) ≤
            extended_height_sum e x + ε * normalized_log_height_height_bounds_special_sets (prepend_one_append e x) + err d C (log |(discr L : ℝ)|)

def embed_first_block {N k : ℕ} (a : Fin N) : Fin (N + k + 1) := (Fin.castAdd k a).succ

def embed_second_block {N k : ℕ} (i : Fin k) : Fin (N + k + 1) := (Fin.natAdd N i).succ

def row_add_scaled (N k : ℕ) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (embed_first_block (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (embed_first_block (k := k) p.1) - X (embed_first_block (k := k) p.2))) *
    ∏ q : Fin k × Fin N, (X (embed_second_block (N := N) q.1) - X (embed_first_block (k := k) q.2))

def pair_satisfaction_condition_height_bounds_special_sets {N k m : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K)
    (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = prepend_one_append E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k), Q.shift_deriv (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) (row_add_scaled N k)

def pair_existence : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), prime_ideal_conditions P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N) (hM : Q.M = N + k)
      (hn : Q.n = m + k), pair_satisfaction_condition_height_bounds_special_sets P Q E Y I hM hn

def pair_nonvanishing : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_height_bounds_special_sets P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.unit_condition b q (E a)) ∧ ∀ i a, Q.unit_condition b q (Y i - E a)

def pair_determinant_formula : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_height_bounds_special_sets P Q E Y I hM hn →
      ∀ α : Fin k → Fin N, Q.determinant_ratio (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
        (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def log_height_product_rule : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k N : ℕ) (c : L) (w : Fin k → Fin N → L), c ≠ 0 → (∀ i, w i ≠ 0) →
    logHeight (fun α : Fin k → Fin N => c * ∏ i, w i (α i)) = ∑ i, logHeight (w i)

def pair_height_bound_height_bounds_special_sets : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_height_bounds_special_sets P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.FinitelyGeneratedSubalgebra f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.x_map_in_span_singleton _⟩ = prepend_one_append e x i) →
        distinct_nonzero_tuple e → (∀ i a, x i ≠ e a) → Q.defect_sum (fun i => φ ⟨Q.x i, U.x_map_in_span_singleton i⟩) ≤ extended_height_sum e x

def pair_polynomial_existence : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), prime_ideal_conditions P → pair_satisfaction_condition_height_bounds_special_sets P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.FinitelyGeneratedSubalgebra f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), ideal_vanishes_at_height_bounds_special_sets P e →
            ring_hom_from_pq G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.x_map_in_span_singleton _⟩ = prepend_one_append e x i

def main_theorem_conditional_height_bounds_special_sets : Prop :=
  pair_existence → pair_nonvanishing → pair_determinant_formula → log_height_product_rule → pair_height_bound_height_bounds_special_sets → pair_polynomial_existence →
    (affine_slope_growth_bound_diophantine_approximation_height_bounds → auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c) ∧ (uniform_linear_growth_bound → auxiliary_polynomial_height_bound_height_bounds_special_sets scaled_one_plus_t)

def height_compatibility : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (K : IntermediateField ℚ L),
    (∀ (ι : Type) [Fintype ι] (v : ι → K), normalized_log_height_height_bounds_special_sets (fun i => (v i : L)) = normalized_log_height_height_bounds_special_sets v) ∧
      ∀ t : K, ht (t : L) = ht t

def discriminant_bound_via_height_compatibility : Prop := bounded_height_framework.cross_ratio_and_torsion_bounds.homogeneous_polynomials → height_compatibility → discriminant_bound_for_subfields

def uniform_bounded_rational_points : Prop :=
  ∀ (N D : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N → prime_ideal_conditions P → ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L),
      descent_condition e S → S.Finite → ideal_vanishes_at_height_bounds_special_sets P e → S.encard ≤ B

def uniform_bounded_fixed_field : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N →
    prime_ideal_conditions P → ∃ B : ℕ, ∀ (e : Fin N → L) (S : Set L),
      descent_condition e S → S.Finite → ideal_vanishes_at_height_bounds_special_sets P e → S.encard ≤ B

def weight_exponent_support_bounds : Prop := auxiliary_polynomial_height_bound_height_bounds_special_sets linear_bound_t_over_d_plus_c → modular_action_structure → bounded_special_count_by_complexity → ultraproduct_transfer_framework → discriminant_bound_for_subfields → height_compatibility → uniform_bounded_rational_points

def secondary_implication_chain_height_bounds_special_sets : Prop := auxiliary_polynomial_height_bound_height_bounds_special_sets scaled_one_plus_t → modular_action_structure → bounded_special_count_by_complexity → ultraproduct_transfer_framework → uniform_bounded_fixed_field

def boundedness_implies_conclusions : Prop := (uniform_bounded_rational_points → uniform_bounded_special_set_property) ∧ (uniform_bounded_fixed_field → bounded_special_set_property)

def field_structure_main_convergence : Prop :=
  Frame → height_lower_bound_via_inverse_differences → close_point_height_upper_bound → implication_to_padic_alg_cl → bounded_special_count_by_complexity → height_by_complexity_bound → triple_small_height_bound →
    bounded_height_framework.cross_ratio_and_torsion_bounds.bounded_log_height_finite → main_implication_heights_valuations_kahler → bounded_height_framework.cross_ratio_and_torsion_bounds.homogeneous_polynomials → discriminant_bound_via_height_compatibility →
    pair_existence → pair_nonvanishing → pair_determinant_formula → log_height_product_rule → pair_height_bound_height_bounds_special_sets → pair_polynomial_existence →
    main_theorem_conditional_height_bounds_special_sets → height_compatibility → weight_exponent_support_bounds → boundedness_implies_conclusions → affine_slope_bound_implies_rational_points_squarefree

def alternative_main_statement : Prop :=
  bounded_special_set_implies_bounded_rational_points_split → height_lower_bound_via_inverse_differences → close_point_height_upper_bound → implication_to_padic_alg_cl → bounded_special_count_by_complexity → height_by_complexity_bound → triple_small_height_bound →
    bounded_height_framework.cross_ratio_and_torsion_bounds.bounded_log_height_finite → main_implication_heights_valuations_kahler →
    pair_existence → pair_nonvanishing → pair_determinant_formula → log_height_product_rule → pair_height_bound_height_bounds_special_sets → pair_polynomial_existence →
    main_theorem_conditional_height_bounds_special_sets → secondary_implication_chain_height_bounds_special_sets → boundedness_implies_conclusions → uniform_linear_bound_implies_rational_points_split

end mordell_heights_and_laurent_derivatives

end valuation_height_bounds_4
