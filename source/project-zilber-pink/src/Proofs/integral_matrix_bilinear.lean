module

public import Proofs.rational_factorizability

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem smul_right_entropy_decomposition_determinant (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) :
    factor_sum_product A (c • T) = c • factor_sum_product A T := by
  funext x
  simp [factor_sum_product, mul_sum, mul_left_comm]

theorem zero_right_entropy_decomposition_determinant (A : ∀ v, X v → Y v → ℚ) : factor_sum_product A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp [factor_sum_product]

theorem contraction_finset_sum {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    factor_sum_product A (∑ i ∈ s, T i) = ∑ i ∈ s, factor_sum_product A (T i) := by
  funext x
  simp only [factor_sum_product, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem contraction_composition (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    factor_sum_product A (factor_sum_product B T) = factor_sum_product (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [factor_sum_product, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem sum_decomposition_entropy_decomposition_determinant {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) :
    factor_sum_product (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, factor_sum_product (fun v => A v (i v)) T := by
  funext x
  simp only [factor_sum_product, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem tensor_product {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ)
    (B : ∀ v, X' v → Y' v → ℚ) (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    proj_second_component (factor_sum_product A S) (factor_sum_product B T) = factor_sum_product (fun v x y => A v x.1 y.1 * B v x.2 y.2) (proj_second_component S T) := by
  funext z
  simp only [proj_second_component, factor_sum_product]
  rw [sum_mul_sum, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp [Equiv.arrowProdEquivProdArrow, prod_mul_distrib]
  ring

theorem product_decomposition_entropy_decomposition_determinant {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    indexed_mul (fun i => factor_sum_product (A i) (T i)) = factor_sum_product (fun v x y => ∏ i, A i v (x i) (y i)) (indexed_mul T) := by
  funext z
  simp only [indexed_mul, factor_sum_product, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [prod_mul_distrib, Finset.prod_comm]
  rfl

theorem support_expansion_entropy_decomposition_determinant {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    factor_sum_product A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun i => rfl).symm
  by_contra kernel_nonzero
  obtain ⟨hA, hT⟩ := mul_ne_zero_iff.1 kernel_nonzero
  exact hy (h y (fun v => prod_ne_zero_iff.1 hA v (mem_univ v)) hT)

theorem unique_support {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ)
    (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    factor_sum_product A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  simpa using support_expansion_entropy_decomposition_determinant A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl)
    fun y hA hT => ⟨(), (h y hA hT).symm⟩

theorem embedding_invariance_entropy_decomposition_determinant {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ}
    (e : ∀ v, Y v → Z v) (he : ∀ v, Function.Injective (e v))
    (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    factor_sum_product A U = factor_sum_product (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine support_expansion_entropy_decomposition_determinant A U x (fun y v => e v (y v))
    (fun y y' hy => funext fun v => he v (congr_fun hy v)) fun z _ hU => ?_
  choose y hy using h0 z hU
  exact ⟨y, funext hy⟩

theorem indicator_matrix_entropy_decomposition_determinant_4 [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v)
    (T : (∀ v, Y v) → ℚ) (x) :
    factor_sum_product (fun v x y => if y = g v x then a v x else 0) T x
      = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [unique_support _ T x (fun v => g v (x v))
    fun y hy _ => funext fun v => Classical.byContradiction fun kernel_nonzero => hy v (by simp [kernel_nonzero])]
  simp

theorem absolute_bound {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(factor_sum_product A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have key (y : ∀ v, Y v) : |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := by
    have hp : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun v _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul hp (hT y) (abs_nonneg _) ((prod_nonneg fun v _ => abs_nonneg _).trans hp)
  calc |(factor_sum_product A T x : ℝ)| = |∑ y, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [factor_sum_product, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ y, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := sum_le_sum fun y _ => key y
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, prod_mul_distrib, nsmul_eq_mul]
        push_cast
        ring

theorem as_product (n : ℕ) (T : (∀ v, X v) → ℚ) :
    nat_poly_bound_growth_bound_predicates n T = indexed_mul (X := fun _ : Fin n => X) fun _ => T := rfl

end entropy_decomposition_determinant
