import Proofs.number_field_discriminant_count_2
import Proofs.empty_module_3
import Mathlib.Computability.Partrec

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds
open NumberField Module malle_conjecture_number_field_counting

def bounded_discriminant_counting (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m M : ℕ, 0 < m → m ≤ M →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (M : ℝ) ^ (1 / (g + 1 : ℝ)))

def ramification_counting (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

def fixed_discriminant_counting (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

def discriminant_bound_counting (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

def index_restricted_counting (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

def bounded_cardinality_property (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l → ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ dirichlet_l_function_rh.is_l_th_power_locally m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C d l g * (m : ℝ) ^ (1 / (g + 1 : ℝ))

def class_group_torsion_bound_number_field_counting_bounds_3 (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

def adjusted_genus_parameter (C : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := C d ((d ^ 2 + 1) * (g + 1) - 1)

def derived_counting_constant (C : ℕ → ℕ → ℕ) (d l g : ℕ) : ℕ := l ^ l * l * ∑ j ∈ Finset.range (l + 1), C (d * j) g

def computable_binary_implies_computable_unary_transform : Prop :=
  ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (adjusted_genus_parameter C)

def computable_binary_implies_computable_triple : Prop := ∀ C : ℕ → ℕ → ℕ, Computable₂ C →
  Computable fun p : ℕ × ℕ × ℕ => derived_counting_constant C p.1 p.2.1 p.2.2

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds
