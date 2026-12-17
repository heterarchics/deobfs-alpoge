import Proofs.minkowski_lattice_reduction
import Proofs.block_matrix_reindexing

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace number_field_moment_matrix

abbrev integral_data (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (integral_data F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def repr_matrix_forward (ι : Type) : Matrix (ι × integral_data F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def repr_matrix_inverse (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × integral_data F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def scaled_repr_matrix {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × integral_data F) (ι × integral_data F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem repr_sum_identity (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem repr_sum_decomp_second_component (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem repr_sum_first_component (x : 𝓞 F) (p : integral_data F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem repr_sum_second_component (x : 𝓞 F) (p : integral_data F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem repr_sum_pair_decomposition (v : 𝓞 F × 𝓞 F) (p : integral_data F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [repr_sum_first_component, repr_sum_second_component, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem repr_sum_scalar_compat (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : integral_data F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem matrix_inverse_right [DecidableEq ι] : repr_matrix_inverse ω e ι * repr_matrix_forward ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, repr_matrix_forward, repr_matrix_inverse, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      repr_sum_identity, repr_sum_decomp_second_component, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem matrix_inverse_left [DecidableEq ι] : repr_matrix_forward ω e ι * repr_matrix_inverse ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [repr_matrix_forward, repr_matrix_inverse, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    repr_sum_pair_decomposition, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem matrix_block_intertwining (t : Matrix κ ι (𝓞 F)) :
    repr_matrix_forward ω e κ * Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) = scaled_repr_matrix e t * repr_matrix_forward ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [repr_matrix_forward, scaled_repr_matrix, left_mul_matrix_block_algebraic_number_theory_minkowski_2, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, repr_sum_first_component, repr_sum_second_component, repr_sum_scalar_compat, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem integer_matrix_to_q_basis (t : Matrix κ ι ℤ) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (matrix_map_int_to_ring (𝓞 F) t) = scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, scalar_block_matrix_algebraic_number_theory_minkowski_2, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem integer_matrix_to_e_basis (t : Matrix κ ι ℤ) : scaled_repr_matrix e (matrix_map_int_to_ring (𝓞 F) t) = scalar_block_matrix_algebraic_number_theory_minkowski_2 (integral_data F) t := by
  ext k i
  simp only [scaled_repr_matrix, matrix_map_int_to_ring, scalar_block_matrix_algebraic_number_theory_minkowski_2, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem injective_mulVec_preserved {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (scaled_repr_matrix e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : scaled_repr_matrix e g = repr_matrix_forward ω e κ * Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω g) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω g) *
      repr_matrix_inverse ω e ι := by
    rw [matrix_block_intertwining, Matrix.mul_assoc, matrix_inverse_left, Matrix.mul_one]
  have hR : Function.Injective (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω g).mulVec := block_matrix_lattice_determinant.expand_matrix_mulVec_injective ω hg
  have hB : Function.Injective (Matrix.fromBlocks (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω g) 0 0 (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (repr_matrix_forward ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrix_inverse_right] using congrArg (repr_matrix_inverse ω e κ).mulVec h
  have hC' : Function.Injective (repr_matrix_inverse ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, matrix_inverse_left] using congrArg (repr_matrix_forward ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem coeff_height_bound_number_field_moment_matrix (he : house_bound_for_basis e) (t : Matrix κ ι (𝓞 F)) (k : κ × integral_data F) (i : ι × integral_data F) :
    |(scaled_repr_matrix e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end number_field_moment_matrix

end bounded_height_framework.algebraic_number_theory_minkowski
