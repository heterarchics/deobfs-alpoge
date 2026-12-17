import Proofs.diophantine_pair_determinant
import Proofs.diophantine_approx_height_bounds
import Proofs.height_data_distance

section

noncomputable section
namespace bounded_height_framework.V
open NumberField Height Module diophantine_approximation_height_bounds

def wronskian_determinant_diophantine_approximation_framework_2_3 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure valuation_data_diophantine_approximation_framework_2 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def valuation_data_diophantine_approximation_framework_2.val {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (y : K) : F :=
  if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def height_sum_diophantine_approximation_framework_2_3 {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure transcendence_data_diophantine_approximation_framework_2 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  fg_condition : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] transcendence_data_diophantine_approximation_framework_2.field transcendence_data_diophantine_approximation_framework_2.charZero

def matrix_word_data (𝒟 : Set ℕ) : Prop := ∀ (X : transcendence_data_diophantine_approximation_framework_2), 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_3 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ,
        ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F],
          finrank ℚ F = d →
        ∀ (z : valuation_data_diophantine_approximation_framework_2 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ height_sum_diophantine_approximation_framework_2_3 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_3 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧
              (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

end bounded_height_framework.V
