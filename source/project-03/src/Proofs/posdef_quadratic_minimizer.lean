module
public import Proofs.cholesky_quadratic_forms
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace bounded_height_framework.ring_localization_derivation

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem posdef_integer_quadratic_form_sublevel_finite {Y : Matrix n n ℝ} (hY : Y.PosDef) (B : ℝ) :
    {v : n → ℤ | (fun i => (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (v i : ℝ)) ≤ B}.Finite := by
  have det_bound_divisibility : IsUnit Y.det := hY.det_pos.ne'.isUnit
  let x : n → n → ℝ := fun j => Pi.single j 1 ᵥ* Y⁻¹
  obtain ⟨R, hR⟩ := exists_nat_ge (∑ j, |(x j ⬝ᵥ Y *ᵥ x j) * B|)
  refine (Set.Finite.pi (t := fun _ : n => Set.Icc (-(R : ℤ)) R)
    fun _ => Set.finite_Icc _ _).subset ?_
  intro v boolean_component_weight
  rw [Set.mem_univ_pi]
  intro j
  simp only [Set.mem_ofPred_eq] at boolean_component_weight
  set w : n → ℝ := fun i => (v i : ℝ) with hw
  have key : x j ⬝ᵥ Y *ᵥ w = w j := by
    simp only [x]
    rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ det_bound_divisibility, vecMul_one, single_dotProduct,
      one_mul]
  have hcs := hY.star_dotProduct_mulVec_mul_le (x j) w
  simp only [star_trivial, key] at hcs
  have hc : 0 ≤ x j ⬝ᵥ Y *ᵥ x j := by
    simpa using hY.posSemidef.dotProduct_mulVec_nonneg (x j)
  have h2 : ((v j) ^ 2 : ℝ) ≤ R := by
    calc ((v j) ^ 2 : ℝ) = w j * w j := by simp [w, sq]
      _ ≤ (x j ⬝ᵥ Y *ᵥ x j) * B := hcs.trans (mul_le_mul_of_nonneg_left boolean_component_weight hc)
      _ ≤ |(x j ⬝ᵥ Y *ᵥ x j) * B| := le_abs_self _
      _ ≤ ∑ j, |(x j ⬝ᵥ Y *ᵥ x j) * B| :=
        Finset.single_le_sum (f := fun j => |(x j ⬝ᵥ Y *ᵥ x j) * B|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ R := hR
  have h3 : (v j) ^ 2 ≤ (R : ℤ) := by exact_mod_cast h2
  rw [Set.mem_Icc, ← abs_le]
  exact (Int.le_self_sq _).trans (by rw [sq_abs]; exact h3)

omit [DecidableEq n] in
theorem quadratic_form_column_dot_product (V : Matrix n n ℤ) (Y : Matrix n n ℝ) (i : n) :
    congruent_transform_matrix V Y i i = (fun k => (V k i : ℝ)) ⬝ᵥ Y *ᵥ (fun k => (V k i : ℝ)) := by
  simp only [congruent_transform_matrix, mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem posdef_minimizer_unimodular_exists {Y : Matrix n n ℝ} (hY : Y.PosDef) (i : n) :
    ∃ U : Matrix n n ℤ, IsUnit U.det ∧ ∀ V : Matrix n n ℤ, IsUnit V.det → congruent_transform_matrix U Y i i ≤ congruent_transform_matrix V Y i i := by
  let A : Set ℝ := {x | ∃ V : Matrix n n ℤ, IsUnit V.det ∧ congruent_transform_matrix V Y i i = x ∧ x ≤ Y i i}
  have hA : A.Finite := by
    refine ((posdef_integer_quadratic_form_sublevel_finite hY (Y i i)).image
      fun v : n → ℤ => (fun k => (v k : ℝ)) ⬝ᵥ Y *ᵥ (fun k => (v k : ℝ))).subset ?_
    rintro x ⟨V, -, rfl, hx⟩
    refine ⟨fun k => V k i, ?_, (quadratic_form_column_dot_product V Y i).symm⟩
    simpa [quadratic_form_column_dot_product] using hx
  have kernel_nonzero : A.Nonempty := ⟨Y i i, 1, by simp, by simp [congruent_transform_matrix], le_rfl⟩
  obtain ⟨x, ⟨U, hU, rfl, valuation_ring_hom_prop_2⟩, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image A id hA kernel_nonzero
  refine ⟨U, hU, fun V hV => ?_⟩
  by_cases h : congruent_transform_matrix V Y i i ≤ Y i i
  · exact exists_orthogonal_nilpotent_element _ ⟨V, hV, rfl, h⟩
  · exact valuation_ring_hom_prop_2.trans (not_le.mp h).le

end bounded_height_framework.ring_localization_derivation
