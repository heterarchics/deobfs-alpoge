module

public import Proofs.truncation_matrix_poly_mul
public import Proofs.sylvester_matrix_invertibility

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace linear_product_factorization_valuations
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem matrix_support_commutes_with_sup (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    reindex_T t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).reindex_T t : M.Sub ι) := by
  refine valued_complete_lattice.lipschitz_monotone_commutes_iSup_public (L := M.Sub κ) (L' := M.Sub ι) (f := reindex_T t) (fun _ _ => sub_comap_mono t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, val_unfold, val_unfold, val_unfold, val_unfold, ← rel_toReal_eq_rank_sub hxy,
    ← rel_toReal_eq_rank_sub (sub_comap_mono t hxy)]
  exact ENNReal.toReal_mono (rank_relation_finite _ _) (M.rel_comap_le_ultrafilter_limit_completeness_2 t x y)

theorem rank_bound_of_directed_family {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, log_cubed_bound (A j) ≤ c) :
    log_cubed_bound (⨆ j, A j : M.Sub ι) ≤ c :=
  (valued_complete_lattice.val_iSup_is_lub (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive poly_factorization_step_inductive : K[X] → ℕ → Prop
  | one : poly_factorization_step_inductive 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : poly_factorization_step_inductive q m → poly_factorization_step_inductive ((C α * X + C β) * q) (m + 1)

theorem poly_factorization_step_inductive.natDegree_le_of_isLinearProduct {q : K[X]} {m : ℕ} (h : poly_factorization_step_inductive q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (linear_form_natDegree_le_one _ _) ih).trans_eq (add_comm _ _))

theorem poly_factorization_step_inductive.mul {q q' : K[X]} {m m' : ℕ} (h : poly_factorization_step_inductive q m) (h' : poly_factorization_step_inductive q' m') : poly_factorization_step_inductive (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => exact mul_assoc _ _ q' ▸ ih.cons h₀

theorem prod_linear_factors_isLinearProduct {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    poly_factorization_step_inductive (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using poly_factorization_step_inductive.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)

theorem poly_factorization_step_inductive.exists_linear_factor_decomposition {q : K[X]} {m : ℕ} (h : poly_factorization_step_inductive q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩

section compatible_valuation_sequences
variable {a : good_tuple_structure_truncated_gauge_approximation M}

abbrev LinearProductData (K : Type) [Field K] := {x : K[X] × ℕ // poly_factorization_step_inductive x.1 x.2}

instance : Nonempty (LinearProductData K) := ⟨⟨(1, 0), .one⟩⟩

def good_pair_to_element (a : good_tuple_structure_truncated_gauge_approximation M) (e : ℕ) (x : LinearProductData K) : M.Sub (Fin e) := (a (e + x.1.2)).reindex_T (poly_shift_matrix x.1.1 e (e + x.1.2))

theorem sup_eq_iSup_linearProduct (a : good_tuple_structure_truncated_gauge_approximation M) (e : ℕ) : a.polynomial_closure_of_family e = ⨆ x, good_pair_to_element a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (good_pair_to_element a e) ⟨(_, m), prod_linear_factors_isLinearProduct l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.exists_linear_factor_decomposition
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [good_pair_to_element, hx]))

theorem linearProduct_component_le {q : K[X]} {m e e' : ℕ} (h : poly_factorization_step_inductive q m) (he : e' = e + m) :
    (a e').reindex_T (poly_shift_matrix q e e') ≤ a.polynomial_closure_of_family e := by
  subst he
  exact sup_eq_iSup_linearProduct a e ▸ le_iSup (good_pair_to_element a e) ⟨(q, m), h⟩

theorem le_sup_linearProduct (a : good_tuple_structure_truncated_gauge_approximation M) (e : ℕ) : a e ≤ a.polynomial_closure_of_family e := by
  simpa [trunc_matrix_one_diag] using linearProduct_component_le (a := a) (e := e) (e' := e) poly_factorization_step_inductive.one rfl

theorem mul_component_inequality (h : a.is_stable_under_polynomials) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').reindex_T (poly_shift_matrix q e e') ≤ (a e'').reindex_T (poly_shift_matrix (q' * q) e e'') := by
  rw [← trunc_matrix_mul_trunc_matrix q' hq, ← sub_comap_comap]
  exact sub_comap_mono _ (sub_map_le_iff_le_comap.1 (poly_trunc_bound h fun j hj => by omega))

theorem directed_linearProduct_submodules (h : a.is_stable_under_polynomials) (e : ℕ) : Directed (· ≤ ·) (good_pair_to_element a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.natDegree_le_of_isLinearProduct
  have d' := hq'.natDegree_le_of_isLinearProduct
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, mul_component_inequality h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [good_pair_to_element, mul_comm q' q] at *
    exact mul_component_inequality h (by omega) (by omega)

theorem sup_isCompleteLattice (h : a.is_stable_under_polynomials) : a.polynomial_closure_of_family.truncation_cone_approximation := fun α β e h₀ => by
  have hl : (C α * X + C β).natDegree + e ≤ e + 1 := by
    have := linear_form_natDegree_le_one α β
    omega
  have lin : poly_factorization_step_inductive (C α * X + C β) 1 := by simpa using poly_factorization_step_inductive.one.cons h₀
  rw [sup_eq_iSup_linearProduct a (e + 1), matrix_support_commutes_with_sup _ (directed_linearProduct_submodules h _)]
  simp only [good_pair_to_element, sub_comap_comap, binary_fn_equals_poly_fn, trunc_matrix_mul_trunc_matrix _ hl]
  refine le_antisymm (iSup_le fun x => linearProduct_component_le (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [sup_eq_iSup_linearProduct]
  refine iSup_mono fun x => ?_
  have d := x.2.natDegree_le_of_isLinearProduct
  have := linear_form_natDegree_le_one α β
  rw [mul_comm x.1.1]
  exact mul_component_inequality h (by omega) (by omega)

end compatible_valuation_sequences

theorem const_sub_pow_eq {J : Type} [Fintype J] (S : M.Sub Unit) : (singletons_iInf fun _ : J => S) = S.pow J :=
  sub_ext_iff_mem fun x => (pi_sub_mem_iff _ x).trans mem_sub_pow.symm

theorem const_seq_isCompleteLattice (S : M.Sub Unit) : good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation fun e => singletons_iInf fun _ : Fin e => S := fun α β e h₀ => by
  simp only [const_sub_pow_eq]
  refine le_antisymm ?_ (sub_map_le_iff_le_comap.1 (sub_pow_map_le _ S))
  obtain ⟨s, hs⟩ := coprime_sylvester_invertible
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc reindex_T (bidiagonal_matrix α β e) (S.pow _) ≤ reindex_T (bidiagonal_matrix α β e) (reindex_T s (S.pow _)) :=
        sub_comap_mono _ (sub_map_le_iff_le_comap.1 (sub_pow_map_le s S))
    _ = S.pow _ := by rw [sub_comap_comap, hs, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one]

theorem matrix_recurrence_identity_linear_product_factorization_valuations_2 (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    matrix_to_companion_matrix g (e + 1) * bidiagonal_matrix α β e =
      bidiagonal_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * matrix_to_companion_matrix g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * matrix_row_to_poly g 0 + C β * matrix_row_to_poly g 1 := by
    simp only [matrix_row_to_poly, map_add, map_mul]
    ring
  rw [binary_fn_equals_poly_fn (α * g 0 0 + β * g 1 0), hl]
  refine Eq.trans ?_ (mul_by_poly_coeff_matrix _ (matrix_entry_product_natDegree_lt g) (e + 1)).symm
  ext i j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [sylvester_matrix_column_product, matrix_to_companion_matrix, sup_map_matrix, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem gl2_map_eq_inverse (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrix_to_companion_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) = A.reindex_T (matrix_to_companion_matrix (γ⁻¹ : GL (Fin 2) K) e) :=
  sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (by rw [← charpoly_mul_reversal, Units.inv_mul, charpoly_one_x])
    (by rw [← charpoly_mul_reversal, Units.mul_inv, charpoly_one_x]) A

theorem gl2_preserves (γ : GL (Fin 2) K) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation fun e => (a e).reindex_T (matrix_to_companion_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [sub_comap_comap, matrix_recurrence_identity_linear_product_factorization_valuations_2, ← sub_comap_comap, h]
  intro h₁
  have h₂ : Matrix.vecMul ![α, β] (γ : Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))

theorem gl2_preserves_map (γ : GL (Fin 2) K) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation fun e => (a e).map (matrix_to_companion_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [gl2_map_eq_inverse] using gl2_preserves γ⁻¹ h

end linear_product_factorization_valuations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
