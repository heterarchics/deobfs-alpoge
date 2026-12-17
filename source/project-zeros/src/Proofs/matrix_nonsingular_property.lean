module

public import Mathlib

@[expose] public section

namespace entropy_decomposition_determinant
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem injective_mulvec_has_integer_adjugate [Fintype κ] {t : Matrix κ ι ℤ}
    (ht : Function.Injective t.mulVec) :
    ∃ (s : Matrix ι κ ℤ) (q : ℤ), q ≠ 0 ∧ s * t = q • (1 : Matrix ι ι ℤ) := by
  have hg : (tᵀ * t).det ≠ 0 := by
    intro h0
    obtain ⟨v, boolean_component_weight, coeff_eval_eq⟩ := exists_mulVec_eq_zero_iff.mpr h0
    have h : t *ᵥ v ⬝ᵥ t *ᵥ v = 0 := calc
      _ = (v ᵥ* tᵀ) ⬝ᵥ t *ᵥ v := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (tᵀ * t) *ᵥ v := by rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = 0 := by rw [coeff_eval_eq, dotProduct_zero]
    exact boolean_component_weight (ht (by rw [dotProduct_self_eq_zero.mp h, mulVec_zero]))
  exact ⟨adjugate (tᵀ * t) * tᵀ, _, hg, by rw [Matrix.mul_assoc, adjugate_mul]⟩

private theorem diagonal_product_closure {R : Type} [CommRing R] (Q : Matrix ι ι R → Prop) (one : Q 1)
    (mul : ∀ a b, Q a → Q b → Q (a * b)) (d : ι → R)
    (injective_update : ∀ i, Q (diagonal (Function.update 1 i (d i)))) : Q (diagonal d) := by
  have key : ∀ s : Finset ι, Q (diagonal fun k => if k ∈ s then d k else 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert a s ha ih =>
      convert mul _ _ (injective_update a) ih using 1
      rw [diagonal_mul_diagonal]
      congr 1; ext k
      by_cases hk : k = a <;> simp [hk, ha]
  simpa using key Finset.univ

theorem matrix_property_all_nonsingular (P : Matrix ι ι ℤ → Prop) (one : P 1)
    (diag : ∀ i q, q ≠ 0 → P (diagonal (Function.update 1 i q)))
    (trans : ∀ i j c, i ≠ j → P (transvection i j c))
    (mul : ∀ a b, a.det ≠ 0 → b.det ≠ 0 → P a → P b → P (a * b))
    (cancel : ∀ (c : ℤ) a, c ≠ 0 → a.det ≠ 0 → P (c • 1) → P (c • a) → P a)
    {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : P p := by
  have kernel_nonzero_2 : ∀ (a b : ℤ) (i k : ι), a ≠ 0 → b ≠ 0 → Function.update (fun _ => a) i b k ≠ 0 :=
    fun a b i k ha hb => by by_cases h : k = i <;> simp [h, ha, hb]
  have big_o_mul_of_big_o : ∀ a b, a.det ≠ 0 ∧ P a → b.det ≠ 0 ∧ P b → (a * b).det ≠ 0 ∧ P (a * b) :=
    fun a b ha hb => ⟨by rw [det_mul]; exact mul_ne_zero ha.1 hb.1, mul a b ha.1 hb.1 ha.2 hb.2⟩
  have hD : ∀ d : ι → ℤ, (∀ k, d k ≠ 0) → (diagonal d).det ≠ 0 ∧ P (diagonal d) := fun d hd =>
    diagonal_product_closure _ ⟨by simp, one⟩ big_o_mul_of_big_o d fun i => ⟨by
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => kernel_nonzero_2 1 _ i k one_ne_zero (hd i),
      diag i (d i) (hd i)⟩
  let Q : Matrix ι ι ℚ → Prop := fun M => ∃ c : ℤ, c ≠ 0 ∧ ∃ A : Matrix ι ι ℤ,
    (A.det ≠ 0 ∧ P A) ∧ A.map (Int.castRingHom ℚ) = (c : ℚ) • M
  have computable_mul_computable_function_closure_2_3 : ∀ a b, Q a → Q b → Q (a * b) := by
    rintro a b ⟨c, hc, A, hA, h_chart_def⟩ ⟨e, he, B, hB, hBe⟩
    refine ⟨c * e, mul_ne_zero hc he, A * B, big_o_mul_of_big_o A B hA hB, ?_⟩
    rw [Matrix.map_mul, h_chart_def, hBe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have h_diag_det_ne_zero : ∀ D : ι → ℚ, (diagonal D).det ≠ 0 → Q (diagonal D) := fun D hD0 => by
    rw [det_diagonal, Finset.prod_ne_zero_iff] at hD0
    refine diagonal_product_closure Q ⟨1, one_ne_zero, 1, ⟨by simp, one⟩, by simp⟩ computable_mul_computable_function_closure_2_3 D fun i => ?_
    have h := fun k => kernel_nonzero_2 (D i).den _ i k (by positivity) (Rat.num_ne_zero.mpr (hD0 i (by simp)))
    refine ⟨(D i).den, by positivity, _, hD _ h, ?_⟩
    rw [diagonal_map (map_zero _), ← diagonal_smul]
    congr 1; ext k
    by_cases h : k = i <;> simp [h]
  have transvection_matrix : ∀ t : TransvectionStruct ι ℚ, Q t.toMatrix := by
    rintro ⟨i, j, hij, x⟩
    refine ⟨x.den, by positivity, _, big_o_mul_of_big_o _ _ (big_o_mul_of_big_o _ _ (hD _ fun k => kernel_nonzero_2 x.den 1 i k
      (by positivity) one_ne_zero)
      ⟨by rw [det_transvection_of_ne _ _ hij]; simp, trans i j x.num hij⟩)
      (hD _ fun k => kernel_nonzero_2 1 x.den i k one_ne_zero (by positivity)), ?_⟩
    ext k l
    simp only [TransvectionStruct.toMatrix_mk, map_apply, mul_diagonal, diagonal_mul, transvection,
      Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, one_apply]
    by_cases hk : k = i <;> by_cases hl : l = j <;> by_cases exists_compatible_beta : k = l <;>
      simp_all [Function.update_apply, hij.symm, eq_comm (a := i) (b := k),
        eq_comm (a := i) (b := l), eq_comm (a := j) (b := l)]
  obtain ⟨c, hc, A, ⟨-, shift_span_pair_third⟩, is_unit_preserved_under_ring_map⟩ := diagonal_transvection_induction_of_det_ne_zero Q
    (p.map (Int.castRingHom ℚ)) (fun h => hp (by simpa using (RingHom.map_det _ p).trans h))
    h_diag_det_ne_zero transvection_matrix fun a b _ _ => computable_mul_computable_function_closure_2_3 a b
  obtain rfl : A = c • p :=
    map_injective (Int.castRingHom ℚ).injective_int (is_unit_preserved_under_ring_map.trans (by ext; simp [-zsmul_eq_mul]))
  exact cancel c p hc hp (by rw [smul_one_eq_diagonal]; exact (hD _ fun _ => hc).2) shift_span_pair_third

end entropy_decomposition_determinant
