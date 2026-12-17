module
public import Proofs.periodic_points_height_bound
public import Proofs.cross_ratio_coprime_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.periodic_points_height_bound
open Module Real NumberField Matrix diophantine_approximation_height_bounds
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ := v.elim (fun v => v a ^ v.mult) fun w => w a

structure subadditive_monotone_functional (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  det_ne_zero_2 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace subadditive_monotone_functional
variable (g : subadditive_monotone_functional K n)
def conductor_sum (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) / finrank ℚ K
def atom_2 : ℝ := (∑ᶠ v, (log (size v (g.A v).det) + ∑ j, g.y v j)) / finrank ℚ K
def top_val : ℝ := (∑ᶠ (w : FinitePlace K) (_ : g.y (.inr w) ≠ 0), log (Ideal.absNorm w.maximalIdeal.asIdeal)) / finrank ℚ K
def bounded_height_number_field_conditions (κ : ℝ) : Prop :=
  (∑ᶠ v, (log (⨆ p : Fin n × Fin n, max 1 (max (size v (g.A v p.1 p.2)) (size v ((g.A v)⁻¹ p.1 p.2)))) +
    ∑ j, |g.y v j|)) / finrank ℚ K ≤ κ ∧ g.top_val ≤ κ ∧ IntermediateField.adjoin ℚ {a : K | ht a ≤ κ} = ⊤
def Over (g' : subadditive_monotone_functional K' n) (ι : K →+* K') : Prop := ∀ v', ∃ (v : InfinitePlace K ⊕ FinitePlace K) (e : ℕ),
  (∀ a, size v' (ι a) = size v a ^ e) ∧ g'.A v' = (g.A v).map ι ∧ g'.y v' = e • g.y v
def Dual (g' : subadditive_monotone_functional K n) : Prop := ∀ v, g'.A v = (g.A v)⁻¹ᵀ ∧ g'.y v = -g.y v
def exists_bounded_independent_vectors (r T : ℕ) (κ b : ℝ) : Prop := ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (ι : K →+* K')
  (g' : subadditive_monotone_functional K' n) (x : Fin r → Fin n → K'), finrank ℚ K' ≤ T ∧ g.Over g' ι ∧ g'.bounded_height_number_field_conditions κ ∧
    LinearIndependent K' x ∧ (∀ a j, ht (x a j) ≤ κ) ∧ ∑ a, g'.conductor_sum (x a) ≤ b
end subadditive_monotone_functional

def basic_height_inequality : Prop := ∀ n, 0 < n → ∀ (K : Type) [Field K] [NumberField K] (g : subadditive_monotone_functional K n),
  ∃ x ≠ 0, g.conductor_sum x ≤ g.atom_2 / n + g.top_val + log |(discr K : ℝ)| + 2
def over_preservation_properties : Prop := ∀ (n : ℕ) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
  (ι : K →+* K') (g : subadditive_monotone_functional K n), (∃ g', g.Over g' ι) ∧ ∀ g', g.Over g' ι → g'.atom_2 = g.atom_2 ∧
    (∀ x, x ≠ 0 → g'.conductor_sum (ι ∘ x) = g.conductor_sum x) ∧
    ∀ κ, g.bounded_height_number_field_conditions κ → IntermediateField.adjoin ℚ {a : K' | ht a ≤ κ} = ⊤ → g'.bounded_height_number_field_conditions κ
def dual_height_properties : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (g : subadditive_monotone_functional K n),
  (∀ x (c : K), x ≠ 0 → c ≠ 0 → g.conductor_sum (c • x) = g.conductor_sum x) ∧
  (∀ κ x, g.bounded_height_number_field_conditions κ → x ≠ 0 → |g.conductor_sum x - Height.logHeight x / finrank ℚ K| ≤ κ + n) ∧
  (∀ x : Fin n → Fin n → K, LinearIndependent K x → g.atom_2 ≤ ∑ a, g.conductor_sum (x a) + n ^ 2) ∧
  ∃ g', g.Dual g' ∧ g'.atom_2 = -g.atom_2 ∧ ∀ κ, g.bounded_height_number_field_conditions κ → g'.bounded_height_number_field_conditions κ
def inductive_step_dual : Prop := ∀ n, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g g' : subadditive_monotone_functional K (n + 1))
  (l : Fin (n + 1) → K) (κ : ℝ), 1 ≤ κ → g.Dual g' → l ≠ 0 → g.bounded_height_number_field_conditions κ → (∀ j, ht (l j) ≤ κ) →
    ∃ e : subadditive_monotone_functional K n, e.bounded_height_number_field_conditions (C * κ) ∧ e.atom_2 = g.atom_2 + g'.conductor_sum l ∧
      ∀ T κ' b, κ ≤ κ' → e.exists_bounded_independent_vectors 1 T κ' b → g.exists_bounded_independent_vectors 1 T (C * κ') (b + C)
def asymptotic_height_bound_n1 (n : ℕ) : Prop := ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : subadditive_monotone_functional K n), finrank ℚ K ≤ d → g.bounded_height_number_field_conditions (C * J) →
    g.exists_bounded_independent_vectors 1 T (C' * J) (g.atom_2 / n + δ * J)
def inductive_step_subtract : Prop := ∀ n, 0 < n → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (g : subadditive_monotone_functional K n)
  (x : Fin n → Fin n → K) (κ : ℝ), 1 ≤ κ → g.bounded_height_number_field_conditions κ → LinearIndependent K x → (∀ a j, ht (x a j) ≤ κ) →
    ∃ e : subadditive_monotone_functional K n, e.bounded_height_number_field_conditions (C * κ) ∧ e.atom_2 = g.atom_2 - ∑ a, g.conductor_sum (x a) ∧
      ∀ T κ' b, κ ≤ κ' → e.exists_bounded_independent_vectors 1 T κ' b → g.exists_bounded_independent_vectors n T κ' (∑ a, g.conductor_sum (x a) + b + C)
def asymptotic_height_bound_general : Prop := ∀ n, ∀ δ > (0 : ℝ), ∀ (C : ℝ) (d : ℕ), ∃ (T : ℕ) (C' J₀ : ℝ), ∀ J ≥ J₀,
  ∀ (K : Type) [Field K] [NumberField K] (g : subadditive_monotone_functional K n), finrank ℚ K ≤ d → g.bounded_height_number_field_conditions (C * J) →
    g.exists_bounded_independent_vectors n T (C' * J) (g.atom_2 + δ * J)
def normalized_det_height {r t : ℕ} (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ) (B : Fin r → Fin t → K) : ℝ :=
  (∑ᶠ v, log (⨆ s : Fin r ↪ Fin t, size v (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y v (s e)))) / finrank ℚ K
def subadditivity_det_height : Prop := ∀ t, ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (y : InfinitePlace K ⊕ FinitePlace K → Fin t → ℝ), (Function.support y).Finite → ∀ (a b c : ℕ)
  (P : Fin a → Fin t → K) (Q : Fin b → Fin t → K) (R : Fin c → Fin t → K),
    LinearIndependent K (Fin.append (Fin.append P Q) R) →
    normalized_det_height y (Fin.append (Fin.append P Q) R) + normalized_det_height y P ≤
      normalized_det_height y (Fin.append P Q) + normalized_det_height y (Fin.append P R) + C

def base_case_implication_periodic_points_height_bound : Prop := basic_height_inequality → over_preservation_properties → dual_height_properties → cross_ratio_and_torsion_bounds.homogeneous_polynomials → asymptotic_height_bound_n1 2
def induction_upward : Prop := over_preservation_properties → dual_height_properties → inductive_step_dual → asymptotic_height_bound_n1 2 → ∀ n, 0 < n → asymptotic_height_bound_n1 n
def general_bound_from_induction : Prop := over_preservation_properties → dual_height_properties → inductive_step_subtract → (∀ n, 0 < n → asymptotic_height_bound_n1 n) → asymptotic_height_bound_general
def refinement_chain_implication : Prop := over_preservation_properties → dual_height_properties → asymptotic_height_bound_general → subadditivity_det_height → minkowski_lattice_approximation

end bounded_height_framework_2.periodic_points_height_bound
