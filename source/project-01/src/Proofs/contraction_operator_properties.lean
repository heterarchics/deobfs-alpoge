module

public import Proofs.tensor_contraction_representability

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem contraction_smul_linear (A : ∀ v, X v → Y v → ℚ) (c : ℚ) (T : (∀ v, Y v) → ℚ) : tensor_contraction A (c • T) = c • tensor_contraction A T := by
  funext x
  simp only [tensor_contraction, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun y _ => mul_left_comm _ _ _

theorem contraction_zero (A : ∀ v, X v → Y v → ℚ) : tensor_contraction A (0 : (∀ v, Y v) → ℚ) = 0 := by
  funext x
  simp only [tensor_contraction, Pi.zero_apply, mul_zero, sum_const_zero]

theorem contraction_finset_sum {ι : Type} (s : Finset ι) (A : ∀ v, X v → Y v → ℚ) (T : ι → (∀ v, Y v) → ℚ) :
    tensor_contraction A (∑ i ∈ s, T i) = ∑ i ∈ s, tensor_contraction A (T i) := by
  funext x
  simp only [tensor_contraction, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem contraction_composition (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, Y v → Z v → ℚ) (T : (∀ v, Z v) → ℚ) :
    tensor_contraction A (tensor_contraction B T) = tensor_contraction (fun v x z => ∑ y, A v x y * B v y z) T := by
  funext x
  simp only [tensor_contraction, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem contraction_sum_decomposition {ι : V → Type} [∀ v, Fintype (ι v)] (A : ∀ v, ι v → X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensor_contraction (fun v x y => ∑ i, A v i x y) T = ∑ i : ∀ v, ι v, tensor_contraction (fun v => A v (i v)) T := by
  funext x
  simp only [tensor_contraction, Finset.sum_apply, Fintype.prod_sum, sum_mul]
  exact sum_comm

theorem contraction_tensor_product {X' Y' : V → Type} [∀ v, Fintype (Y' v)] (A : ∀ v, X v → Y v → ℚ) (B : ∀ v, X' v → Y' v → ℚ)
    (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) :
    kronecker_2 (tensor_contraction A S) (tensor_contraction B T) = tensor_contraction (fun v x y => A v x.1 y.1 * B v x.2 y.2) (kronecker_2 S T) := by
  funext x
  rw [tensor_contraction, ← (Equiv.arrowProdEquivProdArrow V Y Y').symm.sum_comp, Fintype.sum_prod_type]
  simp only [kronecker_2, tensor_contraction, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring

theorem contraction_product_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    (A : ∀ i v, X i v → Y i v → ℚ) (T : ∀ i, (∀ v, Y i v) → ℚ) :
    indexed_mul (fun i => tensor_contraction (A i) (T i)) = tensor_contraction (fun v x y => ∏ i, A i v (x i) (y i)) (indexed_mul T) := by
  funext x
  simp only [indexed_mul, tensor_contraction, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm Y) _ _ fun y => ?_
  rw [Finset.prod_comm]
  rfl

theorem contraction_sparse_support {ι : Type} [Fintype ι] {X : V → Type} (A : ∀ v, X v → Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (φ : ι → ∀ v, Y v) (hφ : Function.Injective φ)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y ∈ Set.range φ) :
    tensor_contraction A T x = ∑ i, (∏ v, A v (x v) (φ i v)) * T (φ i) := by
  refine (Fintype.sum_of_injective φ hφ _ _ (fun y hy => ?_) fun _ => rfl).symm
  by_contra kernel_nonzero
  exact hy (h y (fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul kernel_nonzero) v (mem_univ v)) (right_ne_zero_of_mul kernel_nonzero))

theorem contraction_unique_support {X : V → Type} (A : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (y₀ : ∀ v, Y v)
    (h : ∀ y, (∀ v, A v (x v) (y v) ≠ 0) → T y ≠ 0 → y = y₀) :
    tensor_contraction A T x = (∏ v, A v (x v) (y₀ v)) * T y₀ := by
  rw [contraction_sparse_support A T x (fun _ : Unit => y₀) (fun _ _ _ => rfl) fun y hA hT => ⟨(), (h y hA hT).symm⟩,
    Fintype.sum_unique]

theorem contraction_embedding {X : V → Type} (A : ∀ v, X v → Z v → ℚ) {U : (∀ v, Z v) → ℚ} (e : ∀ v, Y v → Z v)
    (he : ∀ v, Function.Injective (e v)) (h0 : ∀ z, U z ≠ 0 → ∀ v, z v ∈ Set.range (e v)) :
    tensor_contraction A U = tensor_contraction (fun v x y => A v x (e v y)) fun y => U fun v => e v (y v) := by
  funext x
  refine contraction_sparse_support A U x (fun y v => e v (y v)) (fun y y' h => funext fun v => he v (congrFun h v)) ?_
  intro z _ hz
  choose y hy using h0 z hz
  exact ⟨y, funext hy⟩

theorem contraction_delta_kernel [∀ v, DecidableEq (Y v)] (a : ∀ v, X v → ℚ) (g : ∀ v, X v → Y v) (T : (∀ v, Y v) → ℚ) (x) :
    tensor_contraction (fun v x y => if y = g v x then a v x else 0) T x = (∏ v, a v (x v)) * T fun v => g v (x v) := by
  rw [contraction_unique_support _ T x (fun v => g v (x v))]
  · simp only [ite_true]
  · intro y hy _
    funext v
    by_contra kernel_nonzero
    exact hy v (ite_eq_right kernel_nonzero)

theorem multilinear_form_coefficient_bound {A : ∀ v, X v → Y v → ℚ} {T : (∀ v, Y v) → ℚ} {a : V → ℝ} {t : ℝ}
    (hA : ∀ v x y, |(A v x y : ℝ)| ≤ a v) (hT : ∀ y, |(T y : ℝ)| ≤ t) (x) :
    |(tensor_contraction A T x : ℝ)| ≤ (∏ v, a v * Fintype.card (Y v)) * t := by
  have log_height_bound_2 : ∀ y : ∀ v, Y v, |(∏ v, (A v (x v) (y v) : ℝ)) * T y| ≤ (∏ v, a v) * t := fun y => by
    have H_product_rule : ∏ v, |(A v (x v) (y v) : ℝ)| ≤ ∏ v, a v :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => hA v _ _
    rw [abs_mul, abs_prod]
    exact mul_le_mul H_product_rule (hT y) (abs_nonneg _) ((prod_nonneg fun _ _ => abs_nonneg _).trans H_product_rule)
  calc |(tensor_contraction A T x : ℝ)| = |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y| := by
        simp only [tensor_contraction, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    _ ≤ ∑ _y : ∀ v, Y v, (∏ v, a v) * t := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => log_height_bound_2 y)
    _ = (∏ v, a v * Fintype.card (Y v)) * t := by
        rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, Nat.cast_prod, prod_mul_distrib]
        ring

theorem eq_fin (n : ℕ) (T : (∀ v, X v) → ℚ) : power_sum_product_bound n T = indexed_mul (X := fun _ : Fin n => X) fun _ => T := rfl

end entropy_decomposition_determinant
