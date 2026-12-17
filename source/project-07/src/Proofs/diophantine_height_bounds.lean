module
public import Proofs.elliptic_curve_height_bounds_4
public import Proofs.discriminant_height_bound_2
public import Proofs.witt_kahler_derivation
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_conjectures
  bounded_height_framework.height_valuation_decomposition valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.elliptic_curve_height_bounds

def has_nontrivial_univariate_representative {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def bounded_counting_function (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ has_nontrivial_univariate_representative I x) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def basis_structure (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ exp h

def common_zero_of_integer_set {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0

def degenerate_or_pell_form {σ : Type} (I : Set (MvPolynomial σ ℤ)) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (u : σ → Ω), common_zero_of_integer_set I u → ∀ a ∈ Algebra.adjoin ℚ (Set.range u), ∀ b ∈ Algebra.adjoin ℚ (Set.range u),
    ¬ AlgebraicIndependent ℚ ![a, b]

def integer_transfer_statement : Prop := ∀ (n m : ℕ) (I : Set (MvPolynomial (Fin m) ℚ)), (∀ F ∈ I, F.totalDegree ≤ n) →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 → ∃ (I' : Set (MvPolynomial (Fin m) ℤ)) (h : ℝ),
    0 ≤ h ∧ (∀ f ∈ I', basis_structure n h f) ∧ degenerate_or_pell_form I' ∧
      ∀ x : Fin m → ℤ, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) → common_zero_of_integer_set I' x

variable (G : ℕ → ℕ)

def coefficient_degree_bounds : Prop := ∀ (g m : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, basis_structure g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, basis_structure g (h + G g) (F.coeff j)) ∧ (∀ f ∈ I', basis_structure (G g) (G g * (1 + h)) f) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω),
        (∀ t, common_zero_of_integer_set I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) →
          common_zero_of_integer_set I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → common_zero_of_integer_set I' u → ∃ t, common_zero_of_integer_set I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω))

def number_field_bounded_rank_discriminant (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F : ℝ)| ≤ J

def height_aeval_bounds : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, basis_structure g h f) → (∃ u : σ → AlgebraicClosure ℚ, common_zero_of_integer_set I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), number_field_bounded_rank_discriminant (G g) (G g * (1 + h)) F ∧ common_zero_of_integer_set I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)

def cardinality_bound_or_parametrization (n : ℕ) (J : ℝ) {ι : Type} (T : Finset (ι → ℤ)) : Prop := (T.card : ℝ) ≤ G n * exp (J / (n + 1)) ∨
  ∃ (p : ι → ℚ[X]) (T' : Finset (ι → ℤ)), T' ⊆ T ∧ T.card ≤ G n * T'.card ∧ (∀ i, (p i).natDegree ≤ G n) ∧
    ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i

def bounded_height_rational_points (P : ℚ[X][X]) (J : ℝ) (T : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ exp J) ∧ P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0

def factor_degree_growth_bounds : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic → bounded_bivariate_polynomial P n →
  bounded_height_rational_points P J T → cardinality_bound_or_parametrization G n J T

def multivariate_cardinality_bound : Prop := ∀ (n m : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)) (T : Finset (Fin (m + 1) → ℤ)),
  m ≤ n → 1 ≤ J → 0 ≤ h → (∀ f ∈ I, basis_structure n h f) → degenerate_or_pell_form I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ common_zero_of_integer_set I x) →
    cardinality_bound_or_parametrization G n J T

section Data
variable {k : Type} [Field k] (S : k → Prop) (d n : ℕ)

def bounded_degree_poly_pair (A : k[X][X]) (B : k[X]) : Prop := A.natDegree < d ∧ (∀ i, (A.coeff i).natDegree ≤ n) ∧ B ≠ 0 ∧
  B.natDegree ≤ n ∧ (∀ i j, S ((A.coeff i).coeff j)) ∧ ∀ j, S (B.coeff j)

def valuation_apply_x (A : k[X][X]) (B : k[X]) (z : Fin 2 → ℤ) : k := A.evalEval (z 0 : k) (z 1 : k) / B.eval (z 0 : k)

def quadratic_factorization_of_rational_function (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A : k[X][X]) (B p r : k[X]) (α β : k) (E : Finset ℤ),
  bounded_degree_poly_pair S d n A B ∧ (∀ c, A ≠ C (C c * B)) ∧ α ≠ β ∧ p.eval α ≠ 0 ∧ p.eval β ≠ 0 ∧ p.natDegree ≤ n ∧
    r.natDegree ≤ n ∧ S α ∧ S β ∧ (∀ j, S (p.coeff j) ∧ S (r.coeff j)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E →
      B.eval (z 0 : k) ≠ 0 ∧ z 0 * (valuation_apply_x A B z - α) * (valuation_apply_x A B z - β) * r.eval (valuation_apply_x A B z) = p.eval (valuation_apply_x A B z)

def square_factorization_property (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℤ),
  bounded_degree_poly_pair S d n A B ∧ bounded_degree_poly_pair S d n A' B ∧ (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧
    E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧ valuation_apply_x A' B z ^ 2 = ∏ a, (valuation_apply_x A B z - e a)
end Data

def rational_parametrization_of_curve (P : ℚ[X][X]) (n : ℕ) : Prop := ∃ (A : ℚ[X][X]) (B p q : ℚ[X]), B ≠ 0 ∧ B.natDegree ≤ n ∧
  0 < p.natDegree ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω),
    aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y

section Functions
variable {K : Type} [Field K] [Algebra ℚ K]

def valuation_ring_order_condition (ι : K →ₐ[ℚ] LaurentSeries ℚ) (j : ℕ) (f : K) : Prop := -(j : ℤ) ≤ (ι f).order ∧
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ ∀ u, u ∈ O ↔ 0 ≤ (ι u).order

def hensel_lift_condition_diophantine_counting_height_bounds (ι : K →ₐ[ℚ] LaurentSeries ℚ) (x y : K) (x₀ y₀ : ℚ) : Prop :=
  ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 ∧ 0 < (ι (y - algebraMap ℚ K y₀)).orderTop ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → O.valuation (x - algebraMap ℚ K x₀) < 1 →
      O.valuation (y - algebraMap ℚ K y₀) < 1 → ∀ u, u ∈ O ↔ 0 ≤ (ι u).order
end Functions

def power_series_hahn_embedding : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ), P.Monic →
  entropy_axioms_full P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K ∧ ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ, hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀

def valuation_submodule_existence : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ)
  (ι : K →ₐ[ℚ] LaurentSeries ℚ), P.Monic → entropy_axioms_full P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K → hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀ → ∀ j : ℕ, ∃ V : Submodule ℚ K, j + 1 ≤ finrank ℚ V + kaehler_differential_rank ℚ K ∧
      ∀ f ∈ V, valuation_ring_order_condition ι j f

def order_ge_submodule : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ), transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K →
  (∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ finrank ℚ V ∧ ∀ f ∈ V, valuation_ring_order_condition ι j f) →
    (∃ s, valuation_ring_order_condition ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤) ∨ ∃ (u v : K) (c : ℚ[X]), valuation_ring_order_condition ι 2 u ∧ valuation_ring_order_condition ι 3 v ∧
      (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def integral_dependence_and_valuation : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y f : K) (n : ℕ), P.Monic →
  entropy_axioms_full P x y → transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K → bounded_bivariate_polynomial P n → (∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) → ∃ (A : ℚ[X][X]) (B : ℚ[X]),
      bounded_degree_poly_pair (fun _ => True) P.natDegree ((n + 2) ^ 3) A B ∧ aeval x B * f = aevalAeval x y A

def main_inductive_hypothesis_diophantine_counting_height_bounds (Q : ∀ (K : Type) [Field K] [Algebra ℚ K], (K →ₐ[ℚ] LaurentSeries ℚ) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (ι : K →ₐ[ℚ] LaurentSeries ℚ) (n : ℕ)
    (J : ℝ) (T : Finset (Fin 2 → ℤ)), P.Monic → entropy_axioms_full P x y → transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K → bounded_bivariate_polynomial P n → hensel_lift_condition_diophantine_counting_height_bounds ι x y x₀ y₀ →
      bounded_height_rational_points P J T → Q K ι → rational_parametrization_of_curve P ((n + 2) ^ 4) ∨
        quadratic_factorization_of_rational_function (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T ∨
          square_factorization_property (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def ramification_case : Prop := integral_dependence_and_valuation → main_inductive_hypothesis_diophantine_counting_height_bounds fun _ _ _ ι => ∃ s, valuation_ring_order_condition ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤

def approximation_and_divisibility : Prop := integral_dependence_and_valuation → main_inductive_hypothesis_diophantine_counting_height_bounds fun K _ _ ι => ∃ (u v : K) (c : ℚ[X]), valuation_ring_order_condition ι 2 u ∧
  valuation_ring_order_condition ι 3 v ∧ (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def vanishing_weight_condition (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (d n : ℕ) (J : ℝ) (T : Finset (Fin 2 → ℤ)), d ≤ n → 1 ≤ J → (∀ z ∈ T, ∀ i, |(z i : ℝ)| ≤ exp J) →
    D (k := AlgebraicClosure ℚ) (fun _ => True) d n T → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      number_field_bounded_rank_discriminant (G n) (G n * J) F ∧ D (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def bounded_height_interpolation : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic →
  bounded_bivariate_polynomial P n → bounded_height_rational_points P J T → rational_parametrization_of_curve P n → cardinality_bound_or_parametrization G n J T

def common_zeros_bound : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → bounded_bivariate_polynomial P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0}.encard ≤
      (16 * n ^ 3 : ℕ)

def nonvanishing_spectrum_set {L : Type} [Field L] [NumberField L] {n : ℕ} (z : Fin n → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ j, valuation_log_at v (z j) ≠ 0}

def cell_counting_bound : Prop := ∀ (k n g : ℕ) (J θ : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (w : InfinitePlace L) (x₀ : L) (X : Finset L), k ≤ n → number_field_bounded_rank_discriminant n J L → (n + 4) ^ 2 ≤ g → 1 ≤ J →
    0 < θ → θ ≤ 1 → good_tuple_condition_height_bound_conjectures_2 ρ → (∀ j, logHeight₁ (ρ j) ≤ J) → (∀ j, logHeight₁ (z j) ≤ J) → logHeight₁ x₀ ≤ J →
    prod_x_minus_elements ρ x₀ ≠ 0 → (∀ x ∈ X, prod_x_minus_elements ρ x ≠ 0 ∧ x ≠ x₀ ∧ logHeight₁ x ≤ J ∧
      ∀ a, w (x - x₀) ≤ θ * w (x - cons_zero_extend ρ a)) → G g < X.card → ∃ x ∈ X, log_height_of_inverses ρ x - log θ ≤
        sum_of_weights_over_set (nonvanishing_set_of_rho ρ x \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀ ∪ nonvanishing_spectrum_set z)) + (n + 4) ^ 3 * J / g + G g

def pair_with_step_bound : Prop := ∀ (α : Type) (T : Finset α) (f : α → ℂ) (R θ : ℝ) (M : ℕ), 1 ≤ R → 0 < θ → θ ≤ 1 →
  (∀ a ∈ T, f a ≠ 0 ∧ |log ‖f a‖| ≤ R) → (∀ T' ⊆ T, (∀ a ∈ T', ∀ b ∈ T', ‖f a - f b‖ ≤ θ * ‖f a‖) → T'.card ≤ M) →
    (T.card : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * M

def line_counting_bound : Prop := ∀ (k n : ℕ) (J : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (X : Finset L), k ≤ n → number_field_bounded_rank_discriminant n J L → 1 ≤ J → good_tuple_condition_height_bound_conjectures_2 ρ → (∀ j, logHeight₁ (ρ j) ≤ J) →
    (∀ j, logHeight₁ (z j) ≤ J) → (∀ x ∈ X, prod_x_minus_elements ρ x ≠ 0 ∧ logHeight₁ x ≤ J ∧ ∀ x₀ ∈ X,
      sum_of_weights_over_set (nonvanishing_set_of_rho ρ x \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀ ∪ nonvanishing_spectrum_set z)) ≤ log_height_of_inverses ρ x + n) →
        (X.card : ℝ) ≤ G n * exp (J / (n + 1))

def height_and_cardinality_bounds (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)) (F : Type) [Field F] [NumberField F], 1 ≤ J → P.Monic →
    Irreducible P → bounded_bivariate_polynomial P n → bounded_height_rational_points P J T → number_field_bounded_rank_discriminant n J F →
      D (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure lift_structure_monic_lift_counting_bound : Prop where
  thin : integer_transfer_statement
  lift_implies_growth_bound : ∀ G G', Lift G G' → coefficient_degree_bounds G'
  main_theorem_diophantine_counting_height_bounds_3 : ∀ G G', level_relation 1 G G' → discriminant_and_height_bound G → coefficient_degree_bounds G → height_aeval_bounds G'
  branch : power_series_hahn_embedding
  submodule_order_ge : integral_basis_existence_heights_valuations_kahler_3 → valuation_submodule_rank_formula_heights_valuations_kahler → valuation_submodule_existence
  main_result_15 : order_ge_submodule
  fraction : integral_basis_existence_heights_valuations_kahler_3 → integral_dependence_and_valuation
  ramification_case_2 : ramification_case
  approx_and_divis : approximation_and_divisibility
  lift_implies_diophantine_counting_height_bounds : ∀ G G', Lift G G' → height_aeval_bounds G → vanishing_weight_condition G' quadratic_factorization_of_rational_function
  lift_preserves_property_diophantine_counting_height_bounds_3 : ∀ G G', Lift G G' → height_aeval_bounds G → vanishing_weight_condition G' square_factorization_property
  polynomial : ∀ G G', Lift G G' → height_aeval_bounds G → bounded_height_interpolation G'
  common : common_zeros_bound
  cell : log_height_product_formula → ∀ G, degree_constrained_height_bound G → cell_counting_bound G
  cells : pair_with_step_bound
  lineCount : pair_with_step_bound → ∀ G G', Lift G G' → discriminant_and_height_bound G → cell_counting_bound G → line_counting_bound G'
  count_unit_absolute_values : common_zeros_bound → ∀ G G', Lift G G' → line_counting_bound G → height_and_cardinality_bounds G' quadratic_factorization_of_rational_function
  cubic_factorization : common_zeros_bound → cardinality_bound_conjecture_height_bound_conjectures_2 → ∀ G G', Lift G G' → line_counting_bound G → height_and_cardinality_bounds G' square_factorization_property
  half_module : power_series_hahn_embedding → valuation_submodule_existence → order_ge_submodule → integral_dependence_and_valuation → ramification_case → approximation_and_divisibility → common_zeros_bound →
    ∀ G G', Lift G G' → zero_set_cardinality_bound_heights_valuations_kahler G → vanishing_weight_condition G quadratic_factorization_of_rational_function → vanishing_weight_condition G square_factorization_property → bounded_height_interpolation G →
      height_and_cardinality_bounds G quadratic_factorization_of_rational_function → height_and_cardinality_bounds G square_factorization_property → factor_degree_growth_bounds G'
  space : ∀ G G', level_relation 1 G G' → coefficient_degree_bounds G → factor_degree_growth_bounds G → multivariate_cardinality_bound G'
  top : integer_transfer_statement → ∀ G G', Lift G G' → multivariate_cardinality_bound G → bounded_counting_function G'

theorem lift_structure_monic_lift_counting_bound.counting_bound_via_iterated_growth (s : lift_structure_monic_lift_counting_bound) (reduced : integral_basis_existence_heights_valuations_kahler_3) (degree_plus_one_le_val_plus_bound : valuation_submodule_rank_formula_heights_valuations_kahler) (argmax_index : log_height_product_formula)
    (meet : cardinality_bound_conjecture_height_bound_conjectures_2) (facts : discriminant_log_height_bounds) {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (fibre : lift_chain_structure G degree_constrained_height_bound)
    (high : lift_chain_structure G zero_set_cardinality_bound_heights_valuations_kahler) : lift_chain_structure (iterated_99_composition^[6] G) bounded_counting_function := by
  have up : ∀ i {G'}, (∀ b, iterated_99_composition^[i + 1] G b ≤ G' b) → level_relation 1 (iterated_99_composition^[i] G) G' := fun i _ hG =>
    ⟨h.iterate_f_omega_is_fast_growing i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' iterated_99_composition]; exact hG b⟩
  have le : ∀ i j b, iterated_99_composition^[i] G b ≤ iterated_99_composition^[i + j] G b := h.iterate_f_omega_monotone
  have f₁ : lift_chain_structure (iterated_99_composition^[1] G) discriminant_and_height_bound := fun _ hG => facts _ _ (up 0 hG).lift
  have e₁ : lift_chain_structure (iterated_99_composition^[1] G) coefficient_degree_bounds := fun _ hG => s.lift_implies_growth_bound _ _ (up 0 hG).lift
  have z₂ : height_aeval_bounds (iterated_99_composition^[2] G) := s.main_theorem_diophantine_counting_height_bounds_3 _ _ (up 1 (le 2 0)) (f₁ _ (le 1 0)) (e₁ _ (le 1 0))
  have l₂ : line_counting_bound (iterated_99_composition^[2] G) := s.lineCount s.cells _ _ (up 1 (le 2 0)).lift (f₁ _ (le 1 0))
    (s.cell argmax_index _ (fibre _ (le 0 1)))
  have u₃ := (up 2 (le 3 0)).lift
  have p₄ : factor_degree_growth_bounds (iterated_99_composition^[4] G) := s.half_module s.branch (s.submodule_order_ge reduced degree_plus_one_le_val_plus_bound) s.main_result_15 (s.fraction reduced)
    s.ramification_case_2 s.approx_and_divis s.common _ _ (up 3 (le 4 0)).lift (high _ (le 0 3)) (s.lift_implies_diophantine_counting_height_bounds _ _ u₃ z₂)
    (s.lift_preserves_property_diophantine_counting_height_bounds_3 _ _ u₃ z₂) (s.polynomial _ _ u₃ z₂) (s.count_unit_absolute_values s.common _ _ u₃ l₂)
    (s.cubic_factorization s.common meet _ _ u₃ l₂)
  exact fun _ hG => s.top s.thin _ _ (up 5 hG).lift (s.space _ _ (up 4 (le 5 0)) (e₁ _ (le 1 3)) p₄)

end valuation_height_bounds_4.diophantine_counting_height_bounds
