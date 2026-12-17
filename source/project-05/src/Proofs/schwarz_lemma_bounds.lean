module
public import Proofs.height_product_lattice
public import Proofs.uniform_height_bound_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def height_bound_alpha (α : Fin n → K) : ℝ := 1 + height_with_unity_prepended α + Real.log |(discr K : ℝ)|

def lower_bound_existence (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * height_bound_alpha α)) * sup_norm_integer_vector x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖

def lower_bound_with_function : Prop := ∀ n d t : ℕ, ∃ A : ℕ, lower_bound_existence n d t A
def lower_bound_explicit_function (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, lower_bound_existence n d t (A n d t)
def lower_bound_computable_existence : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ lower_bound_explicit_function fun n d t => A (n, d, t)

def distance_to_round (r : ℝ) : ℝ := |r - round r|

def schwarz_lemma_type_bound_height_and_lattice_definitions (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * height_bound_alpha α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, distance_to_round (q * σ (α i))

def schwarz_lemma_bound_existence : Prop := ∀ n d t : ℕ, ∃ A : ℕ, schwarz_lemma_type_bound_height_and_lattice_definitions n d t A
def height_bound_property_height_and_lattice_definitions_2 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, schwarz_lemma_type_bound_height_and_lattice_definitions n d t (A n d t)
def computable_height_bound_exists_height_and_lattice_definitions_3 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ height_bound_property_height_and_lattice_definitions_2 fun n d t => A (n, d, t)

def mahler_measure_lower_bound_height_and_lattice_definitions (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * height_bound_alpha ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖

def mahler_measure_bound_exists : Prop := ∀ k d t : ℕ, ∃ A : ℕ, mahler_measure_lower_bound_height_and_lattice_definitions k d t A
def mahler_measure_bound_property (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, mahler_measure_lower_bound_height_and_lattice_definitions k d t (A k d t)
def computable_mahler_measure_bound_exists : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ mahler_measure_bound_property fun k d t => A (k, d, t)

def unit_outside_finite_places (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1

def subspace_theorem_bound_height_and_lattice_definitions_3 (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, unit_outside_finite_places T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      height_with_unity_prepended x ≤ A * (1 + height_with_unity_prepended a + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T))

def subspace_theorem_bound_exists : Prop := ∀ n d : ℕ, ∃ A : ℕ, subspace_theorem_bound_height_and_lattice_definitions_3 n d A
def subspace_theorem_bound_property (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, subspace_theorem_bound_height_and_lattice_definitions_3 n d (A n d)
def computable_subspace_theorem_bound_exists_height_and_lattice_definitions_2 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ subspace_theorem_bound_property fun n d => A (n, d)

def radical_height_and_lattice_definitions (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def sum_zero_coefficient_bound (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (radical_height_and_lattice_definitions (∏ j, (a j).natAbs) : ℝ)) ^ A

def sum_zero_bound_exists : Prop := ∀ n : ℕ, ∃ A : ℕ, sum_zero_coefficient_bound n A
def sum_zero_bound_property (A : ℕ → ℕ) : Prop := ∀ n : ℕ, sum_zero_coefficient_bound n (A n)
def computable_sum_zero_bound_exists_height_and_lattice_definitions_2 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ sum_zero_bound_property A

def nonreal_span_condition {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))

def norm_log_bound (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → nonreal_span_condition (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (sup_norm_integer_vector z) ≤
        A * (1 + height_with_unity_prepended (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)

def norm_bound_exists_height_and_lattice_definitions : Prop := ∀ r d : ℕ, ∃ A : ℕ, norm_log_bound r d A
def norm_bound_uniform_height_and_lattice_definitions (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, norm_log_bound r d (A r d)
def norm_bound_computable : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ norm_bound_uniform_height_and_lattice_definitions fun r d => A (r, d)

def combined_height (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  height_with_unity_prepended α + ∑ i, height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j)

def multiplicative_independence_height_and_lattice_definitions (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def vanishing_sum_bound (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    multiplicative_independence_height_and_lattice_definitions α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + combined_height e α P + Real.log |(discr K : ℝ)|)

def vanishing_bound_exists : Prop := ∀ n e d : ℕ, ∃ A : ℕ, vanishing_sum_bound n e d A
def vanishing_bound_uniform (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, vanishing_sum_bound n e d (A n e d)
def vanishing_bound_computable : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ vanishing_bound_uniform fun n e d => A (n, e, d)

def infinite_place_lower_bound_height_and_lattice_definitions (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    multiplicative_independence_height_and_lattice_definitions α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * degree_weight_finsupp α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)

def infinite_place_bound_exists_height_and_lattice_definitions : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, infinite_place_lower_bound_height_and_lattice_definitions n e d t A
def infinite_place_bound_uniform (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n → infinite_place_lower_bound_height_and_lattice_definitions n e d t (A n e d t)
def infinite_place_bound_computable : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ infinite_place_bound_uniform fun n e d t => A (n, e, d, t)

def finite_place_lower_bound_height_and_lattice_definitions (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    multiplicative_independence_height_and_lattice_definitions α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + combined_height e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * degree_weight_finsupp α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)

def exists_bound_for_finite_place_lower_bound : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, finite_place_lower_bound_height_and_lattice_definitions n e d t A
def uniform_bound_for_finite_place_lower_bound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → finite_place_lower_bound_height_and_lattice_definitions n e d t (A n e d t)
def computable_uniform_bound_height_and_lattice_definitions : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ uniform_bound_for_finite_place_lower_bound fun n e d t => A (n, e, d, t)

def height_bound_over_number_field_height_and_lattice_definitions (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      no_proper_subsum_zero (fun i => a i * x i) →
      degree_weight_finsupp x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * normalized_place_height (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + degree_weight_finsupp a)

def exists_height_bound_height_and_lattice_definitions_3 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, height_bound_over_number_field_height_and_lattice_definitions n d t A
def uniform_height_bound_height_and_lattice_definitions_4 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → height_bound_over_number_field_height_and_lattice_definitions n d t (A n d t)
def computable_height_bound_height_and_lattice_definitions_3 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ uniform_height_bound_height_and_lattice_definitions_4 fun n d t => A (n, d, t)

def discriminant_bound_by_height_height_and_lattice_definitions (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + height_with_unity_prepended α)

def exists_discriminant_bound : Prop := ∀ n d : ℕ, ∃ C : ℕ, discriminant_bound_by_height_height_and_lattice_definitions n d C
def uniform_discriminant_bound_height_and_lattice_definitions_3 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, discriminant_bound_by_height_height_and_lattice_definitions n d (C n d)
def computable_discriminant_bound : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ uniform_discriminant_bound_height_and_lattice_definitions_3 fun n d => C (n, d)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
