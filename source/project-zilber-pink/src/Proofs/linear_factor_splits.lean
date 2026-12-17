module
public import Proofs.trunc_coeff_matrix
public import Proofs.companion_matrix_inverse_2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace linear_product_factorization_valuations
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance cocycle_rotation_degree_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Directed
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Nonempty J]

theorem matrix_col_rank_sup_commutes (t : Matrix κ ι K) {A : J → M.Sub κ} (h : Directed (· ≤ ·) A) :
    preimage_2 t (⨆ j, A j : M.Sub κ) = (⨆ j, (A j).preimage_2 t : M.Sub ι) := by
  refine valued_complete_lattice.lipschitz_monotone_commutes_iSup_valued_lattice_interval_properties_3 (f := fun B : M.Sub κ => (B.preimage_2 t : M.Sub ι))
    (fun _ _ hxy => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ENNReal.toReal_mono (finite_strict_complete_distance.rel_C_L_finite x y) (M.rel_monotone_under_map t x y)
  rw [finite_strict_complete_distance.rel_toReal_eq_rel, finite_strict_complete_distance.rel_toReal_eq_rel] at h₁
  simp only [valued_lattice.rel, inf_eq_right.2 hxy, inf_eq_right.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono t hxy)] at h₁
  linarith

theorem column_rank_sup_bound {A : J → M.Sub ι} (h : Directed (· ≤ ·) A) {c : ℝ} (hc : ∀ j, theta_log_map (A j) ≤ c) :
    theta_log_map (⨆ j, A j : M.Sub ι) ≤ c :=
  (valued_complete_lattice.val_iSup_isLUB h).2 (Set.forall_mem_range.2 hc)
end Directed

inductive poly_factorization_step_inductive : K[X] → ℕ → Prop
  | one : poly_factorization_step_inductive 1 0
  | cons {α β : K} (h : (α, β) ≠ 0) {q : K[X]} {m : ℕ} : poly_factorization_step_inductive q m → poly_factorization_step_inductive ((C α * X + C β) * q) (m + 1)

theorem poly_factorization_step_inductive.splits_as_degree_bound {q : K[X]} {m : ℕ} (h : poly_factorization_step_inductive q m) : q.natDegree ≤ m := by
  induction h with
  | one => simp
  | @cons α β _ q m _ ih => exact natDegree_mul_le.trans (by have := one_point_poly_degree_le_one α β; omega)

theorem poly_factorization_step_inductive.mul {q q' : K[X]} {m m' : ℕ} (h : poly_factorization_step_inductive q m) (h' : poly_factorization_step_inductive q' m') : poly_factorization_step_inductive (q * q') (m' + m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc, ← Nat.add_assoc]; exact ih.cons h₀

theorem product_linear_splits {m : ℕ} (l : Fin m → K × K) (hl : ∀ i, l i ≠ 0) :
    poly_factorization_step_inductive (∏ i, (C (l i).1 * X + C (l i).2)) m := by
  induction m with
  | zero => simpa using (poly_factorization_step_inductive.one : poly_factorization_step_inductive (1 : K[X]) 0)
  | succ m ih => rw [Fin.prod_univ_succ]; exact poly_factorization_step_inductive.cons (hl 0) (ih _ fun i => hl i.succ)

theorem poly_factorization_step_inductive.exists_witness_with_property {q : K[X]} {m : ℕ} (h : poly_factorization_step_inductive q m) :
    ∃ l : Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1 * X + C (l i).2) := by
  induction h with
  | one => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ q m _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, fun i => Fin.cases h₀ hl i, by simp [Fin.prod_univ_succ]⟩

section compatible_valuation_sequences
variable {a : compatible_family_truncated_gauge_approximation M}

abbrev LinearProductData (K : Type) [Field K] := {x : K[X] × ℕ // poly_factorization_step_inductive x.1 x.2}

instance : Nonempty (LinearProductData K) := ⟨⟨(1, 0), poly_factorization_step_inductive.one⟩⟩

def dense_embedding_construction_dense_module_evaluation_3 (a : compatible_family_truncated_gauge_approximation M) (e : ℕ) (x : LinearProductData K) : M.Sub (Fin e) := (a (e + x.1.2)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations x.1.1 e (e + x.1.2))

theorem ideal_col_rank_sup_formula (a : compatible_family_truncated_gauge_approximation M) (e : ℕ) : a.polynomial_closure_of_family e = ⨆ x, dense_embedding_construction_dense_module_evaluation_3 a e x := by
  dsimp only [compatible_family_truncated_gauge_approximation.polynomial_closure_of_family]
  refine le_antisymm (iSup_le fun m => iSup_le fun l => iSup_le fun hl => ?_) (iSup_le ?_)
  · exact le_iSup (dense_embedding_construction_dense_module_evaluation_3 a e) ⟨(_, m), product_linear_splits l hl⟩
  · rintro ⟨⟨q, m⟩, hq⟩
    obtain ⟨l, hl, rfl⟩ := poly_factorization_step_inductive.exists_witness_with_property (q := q) (m := m) hq
    exact le_iSup_of_le m (le_iSup_of_le l (le_iSup_of_le hl le_rfl))

theorem valuation_of_polynomial_apply_le {q : K[X]} {m e e' : ℕ} (h : poly_factorization_step_inductive q m) (he : e' = e + m) :
    (a e').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations q e e') ≤ a.polynomial_closure_of_family e := by
  subst he
  rw [ideal_col_rank_sup_formula]
  exact le_iSup (dense_embedding_construction_dense_module_evaluation_3 a e) ⟨(q, m), h⟩

theorem le_linear_product_factorization_valuations (a : compatible_family_truncated_gauge_approximation M) (e : ℕ) : a e ≤ a.polynomial_closure_of_family e := by
  have h := valuation_of_polynomial_apply_le (a := a) (poly_factorization_step_inductive.one (K := K)) (Nat.add_zero e).symm
  rwa [trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at h

theorem valuation_mul_polynomial_le (h : a.is_stable_under_polynomials) {q q' : K[X]} {e e' e'' : ℕ} (hq : q.natDegree + e ≤ e')
    (hq' : q'.natDegree + e' ≤ e'') : (a e').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations q e e') ≤ (a e'').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (q' * q) e e'') := by
  rw [← trunc_mul_trunc_eq_trunc_product q' hq e'', ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (polynomial_map_bound h fun j hj => by omega))

theorem directed_filtration_x (h : a.is_stable_under_polynomials) (e : ℕ) : Directed (· ≤ ·) (dense_embedding_construction_dense_module_evaluation_3 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have : q.natDegree ≤ m := hq.splits_as_degree_bound
  have : q'.natDegree ≤ m' := hq'.splits_as_degree_bound
  refine ⟨⟨(q' * q, m + m'), hq'.mul hq⟩, ?_, ?_⟩ <;> dsimp only [dense_embedding_construction_dense_module_evaluation_3]
  · exact valuation_mul_polynomial_le h (by omega) (by omega)
  · simp only [mul_comm q' q]
    exact valuation_mul_polynomial_le h (by omega) (by omega)

theorem is_cauchy_filter (h : a.is_stable_under_polynomials) : a.polynomial_closure_of_family.truncation_cone_approximation := by
  intro α β e h₀
  have hle : (C α * X + C β).natDegree + e ≤ e + 1 := by have := one_point_poly_degree_le_one α β; omega
  refine le_antisymm ?_ ?_
  · rw [ideal_col_rank_sup_formula a (e + 1), matrix_col_rank_sup_commutes _ (directed_filtration_x h (e + 1))]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    dsimp only [dense_embedding_construction_dense_module_evaluation_3]
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact valuation_of_polynomial_apply_le (hq.cons h₀) (by omega)
  · rw [ideal_col_rank_sup_formula a e]
    refine iSup_le fun ⟨⟨q, m⟩, hq⟩ => ?_
    have := hq.splits_as_degree_bound
    dsimp only [dense_embedding_construction_dense_module_evaluation_3] at *
    refine le_trans ?_ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono (bidiagonal_matrix α β e) (valuation_of_polynomial_apply_le (e := e + 1) hq rfl))
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product (e := e) (e' := e + 1) q hle (e + 1 + m), mul_comm q]
    exact valuation_mul_polynomial_le h (e' := e + m) (by omega) (by omega)

end compatible_valuation_sequences

theorem div_rel_sum_to_pow {J : Type} [Fintype J] (S : M.Sub Unit) : (singletons_iInf fun _ : J => S) = S.pow J :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => (pi_mem_iff_forall _ x).trans matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.symm

private theorem field_pair_is_coprime {α β : K} (h : (α, β) ≠ 0) : IsCoprime α β := by
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := fun hβ => h (by rw [hα, hβ]; rfl)
    exact ⟨0, β⁻¹, by simp [hβ]⟩
  · exact ⟨α⁻¹, 0, by simp [hα]⟩

theorem const_family_is_cauchy (S : M.Sub Unit) : compatible_family_truncated_gauge_approximation.truncation_cone_approximation fun e => singletons_iInf fun _ : Fin e => S := by
  intro α β e h₀
  show (singletons_iInf fun _ : Fin (e + 1) => S).preimage_2 (bidiagonal_matrix α β e) = singletons_iInf fun _ : Fin e => S
  rw [div_rel_sum_to_pow, div_rel_sum_to_pow]
  obtain ⟨s, hs⟩ := coprime_companion_right_inverse (field_pair_is_coprime h₀) e
  refine le_antisymm ?_ (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps _ S))
  calc _ = ((S.pow (Fin (e + 1))).preimage_2 (bidiagonal_matrix α β e)).map (s * bidiagonal_matrix α β e) := by
        rw [hs, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ (S.pow (Fin (e + 1))).map s := by
        rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono s (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 le_rfl)
    _ = S.pow (Fin e) := matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_eq_pow_of_right_inverse hs S

theorem unit_succ_mul_triv_eq_triv_mul_unit (g : Matrix (Fin 2) (Fin 2) K) (α β : K) (e : ℕ) :
    left_J_negation g (e + 1) * bidiagonal_matrix α β e =
      bidiagonal_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * left_J_negation g e := by
  ext r i
  rw [matrix_mul_col_add_vec_eq, linear_poly_trunc_eq,
    show left_J_negation g e = growth_from_cols (fun j : Fin e => matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)) e from rfl,
    trunc_mul_coeff_compat _ (matrix_poly_degree_bound g) (e + 1)]
  simp only [left_J_negation, growth_from_cols, Fin.val_succ, Fin.val_castSucc]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add]
  congr 2
  have hi := i.isLt
  obtain ⟨k, hk⟩ : ∃ k, e - 1 - (i : ℕ) = k := ⟨_, rfl⟩
  rw [show e + 1 - 1 - ((i : ℕ) + 1) = k by omega, show e + 1 - 1 - (i : ℕ) = k + 1 by omega, hk]
  simp only [matrix_row_to_poly, C_add, C_mul]
  ring

theorem gl_map_submodule_inverse (γ : GL (Fin 2) K) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (left_J_negation (γ : Matrix (Fin 2) (Fin 2) K) e) = A.preimage_2 (left_J_negation (γ⁻¹ : GL (Fin 2) K) e) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (by rw [← mul_anti, Units.inv_mul, matrix_fn_identity])
    (by rw [← mul_anti, Units.mul_inv, matrix_fn_identity]) A

private theorem g_pair_nonzero {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0) {α β : K} (h : (α, β) ≠ 0) :
    (α * g 0 0 + β * g 1 0, α * g 0 1 + β * g 1 1) ≠ 0 := by
  rw [Matrix.det_fin_two] at hd
  rw [Ne, Prod.mk_eq_zero] at h ⊢
  rintro ⟨h₁, h₂⟩
  refine h ⟨(mul_eq_zero.1 ?_).resolve_right hd, (mul_eq_zero.1 ?_).resolve_right hd⟩
  · linear_combination g 1 1 * h₁ - g 1 0 * h₂
  · linear_combination g 0 0 * h₂ - g 0 1 * h₁

theorem gl_preserves_cauchy_filter (γ : GL (Fin 2) K) {a : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    compatible_family_truncated_gauge_approximation.truncation_cone_approximation fun e => (a e).preimage_2 (left_J_negation (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  intro α β e h₀
  dsimp only
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, unit_succ_mul_triv_eq_triv_mul_unit, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    h _ _ _ (g_pair_nonzero (Matrix.isUnits_det_units γ).ne_zero h₀)]

theorem gl2_preserves_map (γ : GL (Fin 2) K) {a : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    compatible_family_truncated_gauge_approximation.truncation_cone_approximation fun e => (a e).map (left_J_negation (γ : Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [gl_map_submodule_inverse] using gl_preserves_cauchy_filter γ⁻¹ h

end linear_product_factorization_valuations
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
