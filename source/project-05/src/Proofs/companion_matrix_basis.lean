import Mathlib.RingTheory.PowerBasis
import Proofs.companion_matrix_encoding

namespace matrix_quadratic_forms.solution_search_encoding

open Polynomial

variable {s : ℕ} {f : Fin (s + 1) → ℤ}

private def extract_first_column : short_element_data f →ₗ[ℚ] Fin (s + 1) → ℚ where
  toFun x i := x.1 i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem matrix_mul_apply (x y : short_element_data f) (i : Fin (s + 1)) :
    extract_first_column (x * y) i = ∑ k, x.1 i k * extract_first_column y k :=
  Matrix.mul_apply (M := x.1) (N := y.1)

private theorem extract_first_column_of_powers : ∀ (n : ℕ) (h : n < s + 1), extract_first_column (tensor_decomposition_full f ^ n) = Pi.single ⟨n, h⟩ 1
  | 0, _ => funext fun i => by
    rw [pow_zero, Pi.single_apply]
    exact Matrix.one_apply
  | n + 1, h => funext fun i => by
    have ne : (⟨n, by omega⟩ : Fin (s + 1)) ≠ Fin.last s := Fin.ne_of_val_ne (by simp; omega)
    rw [pow_succ', matrix_mul_apply, extract_first_column_of_powers n (by omega)]
    simp [Pi.single_apply, tensor_decomposition_full, companion_matrix_solution_search_encoding, ne, Fin.ext_iff (a := i)]

private theorem matrix_pow_shift_apply (x : short_element_data f) (i j : Fin (s + 1)) :
    extract_first_column (x * tensor_decomposition_full f ^ j.1) i = x.1 i j := by
  rw [matrix_mul_apply, extract_first_column_of_powers _ j.2]
  simp [Pi.single_apply]

private theorem extract_first_column_injective : Function.Injective (extract_first_column (f := f)) := fun x y h =>
  Subtype.ext (Matrix.ext fun i j => by
    rw [← matrix_pow_shift_apply, ← matrix_pow_shift_apply, mul_comm x, mul_comm y, matrix_mul_apply, matrix_mul_apply, h])

private theorem extract_first_column_surjective (v : Fin (s + 1) → ℚ) : extract_first_column (∑ i, v i • tensor_decomposition_full f ^ i.1) = v := by
  rw [map_sum]
  simp only [map_smul, extract_first_column_of_powers _ (Fin.isLt _), ← Pi.single_smul, smul_eq_mul, mul_one, Fin.eta]
  exact Finset.univ_sum_single v

private noncomputable def companion_matrix_basis : Module.Basis (Fin (s + 1)) ℚ (short_element_data f) :=
  .ofEquivFun (.ofBijective extract_first_column ⟨extract_first_column_injective, fun v => ⟨_, extract_first_column_surjective v⟩⟩)

private theorem basis_repr_eq_equiv (x : short_element_data f) (i : Fin (s + 1)) : companion_matrix_basis.repr x i = extract_first_column x i := rfl

private theorem basis_element_is_power (i : Fin (s + 1)) : companion_matrix_basis i = tensor_decomposition_full f ^ i.1 :=
  extract_first_column_injective (funext fun j => by
    rw [← basis_repr_eq_equiv, Module.Basis.repr_self, extract_first_column_of_powers _ i.2, Finsupp.single_eq_pi_single])

private theorem equiv_of_power_eq_f (i : Fin (s + 1)) : extract_first_column (tensor_decomposition_full f ^ (s + 1)) i = f i := by
  rw [pow_succ']
  exact (matrix_pow_shift_apply (tensor_decomposition_full f) i (Fin.last s)).trans (ite_eq_left rfl)

theorem companion_matrix_char_poly_relation : tensor_decomposition_full f ^ (s + 1) = ∑ i, f i • tensor_decomposition_full f ^ i.1 := by
  refine (extract_first_column_injective ((funext equiv_of_power_eq_f).trans (extract_first_column_surjective fun i => (f i : ℚ)).symm)).trans
    ?_
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, zsmul_eq_mul, map_intCast]

theorem matrix_linear_combination_coeff (v : Fin (s + 1) → ℚ) (j : Fin (s + 1)) :
    (∑ i, v i • tensor_decomposition_full f ^ i.1 : short_element_data f).1 j 0 = v j :=
  congrFun (extract_first_column_surjective v) j

theorem coeff_extraction_surjective (x : short_element_data f) : preserved_under_relation (tensor_decomposition_full f) x = x :=
  extract_first_column_injective (extract_first_column_surjective _)

theorem algebra_adjoin_extension {A : Type} [CommRing A] [Algebra ℚ A] {r : A} (h : r ^ (s + 1) = ∑ i,
    f i • r ^ i.1) :
    ∃ ψ : short_element_data f →ₐ[ℚ] A, ψ (tensor_decomposition_full f) = r ∧ ∀ x, ψ x = ∑ i, x.1 i 0 • r ^ i.1 := by
  let powers : PowerBasis ℚ (short_element_data f) := ⟨tensor_decomposition_full f, s + 1, companion_matrix_basis, basis_element_is_power⟩
  have zero : aeval r (minpoly ℚ powers.gen) = 0 := by
    rw [← PowerBasis.minpolyGen_eq, PowerBasis.minpolyGen]
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.2 (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℚ, ← equiv_of_power_eq_f]
    rfl
  have gen : powers.lift r zero (tensor_decomposition_full f) = r := powers.lift_gen r zero
  refine ⟨powers.lift r zero, gen, fun x => ?_⟩
  conv_lhs => rw [← coeff_extraction_surjective x, preserved_under_relation]
  simp only [map_sum, map_smul, map_pow, gen]

theorem exists_wronskian_pair_injective : ∃ b : Module.Basis (Fin (s + 1)) ℚ (short_element_data f), (∀ i, b i = tensor_decomposition_full f ^ i.1) ∧
    ∀ x, Algebra.leftMulMatrix b x = x.1 :=
  ⟨companion_matrix_basis, basis_element_is_power, fun x => Matrix.ext fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul, basis_repr_eq_equiv, basis_element_is_power, matrix_pow_shift_apply]⟩

end matrix_quadratic_forms.solution_search_encoding
