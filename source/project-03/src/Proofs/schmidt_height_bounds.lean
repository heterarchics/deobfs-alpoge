module
public import Proofs.schwarz_lemma_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def height_function_properties_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ a b : K, height_with_unity_prepended ![a * b] ≤ height_with_unity_prepended ![a] + height_with_unity_prepended ![b]) ∧
    (∀ (a : K) (i : ℤ), a ≠ 0 → height_with_unity_prepended ![a ^ i] = |(i : ℝ)| * height_with_unity_prepended ![a]) ∧
    (∀ a b : K, height_with_unity_prepended ![a + b] ≤ height_with_unity_prepended ![a] + height_with_unity_prepended ![b] + Real.log 2) ∧
    (∀ (n : ℕ) (x : Fin n → K) (i j : Fin n), x j ≠ 0 → height_with_unity_prepended ![x i / x j] ≤ degree_weight_finsupp x) ∧
    (∀ a : K, a ≠ 0 → (∑ᶠ v : FinitePlace K, if v a ≠ 1 then
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ) ≤
      2 * height_with_unity_prepended ![a])

def minimal_zero_sum_subset : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (y : Fin k → K), ∑ i, y i = 0 → y ≠ 0 →
    ∃ I : Finset (Fin k), 2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧
      ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def height_pair_of_number_field_element {K : Type} [Field K] [NumberField K] (u v : K) : ℝ := normalized_place_height ![1, u, v]

def sup_A_k_d (A : ℕ → ℕ → ℕ → ℕ) (k d : ℕ) : ℕ := (Finset.range k).sup fun n => A n d 0

def schmidt_height_property (A : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (k : ℕ) (u v : K), u ≠ 0 → v ≠ 0 → ∀ (e : Fin k → ℤ × ℤ), Function.Injective e →
    ∀ c : Fin k → K, c ≠ 0 → ∑ m, c m * u ^ (e m).1 * v ^ (e m).2 = 0 →
      ∃ m m', m ≠ m' ∧
        height_with_unity_prepended ![u ^ ((e m).1 - (e m').1) * v ^ ((e m).2 - (e m').2)] ≤
          ((k : ℝ) ^ 2 / 2) * height_pair_of_number_field_element u v + ((k : ℝ) ^ 3 + 1) * degree_weight_finsupp c +
            sup_A_k_d A k d * (1 + Real.log |(discr K : ℝ)|)

def all_A_satisfy_property : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, computable_bound_family A → schmidt_height_property A

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
