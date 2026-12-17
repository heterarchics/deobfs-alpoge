module

public import Proofs.submodule_rank_lattice

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type}

def sup_map_matrix (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem mul_by_poly_coeff_matrix (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    poly_shift_matrix p n n' * sup_map_matrix f n = sup_map_matrix (fun j => p * f j) n' := by
  ext i j
  simp only [Matrix.mul_apply, poly_shift_matrix, sup_map_matrix]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem nat_degree_mul_X_pow_bound (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem trunc_matrix_mul_trunc_matrix (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    poly_shift_matrix p' e' e'' * poly_shift_matrix p e e' = poly_shift_matrix (p' * p) e e'' := by
  refine (mul_by_poly_coeff_matrix p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := nat_degree_mul_X_pow_bound p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem trunc_eq_trunc_matrix_one (q e : ℕ) : trunc K q e = poly_shift_matrix 1 e q := by
  ext i j
  simp [trunc, poly_shift_matrix, coeff_X_pow]

theorem trunc_matrix_one_diag (e : ℕ) : poly_shift_matrix (1 : K[X]) e e = 1 := by
  ext i j
  simp [poly_shift_matrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_coeff_matrix {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * sup_map_matrix f n = sup_map_matrix f q := by
  simp only [trunc_eq_trunc_matrix_one, mul_by_poly_coeff_matrix 1 hf, one_mul]

theorem trunc_mul_trunc_matrix_poly {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * poly_shift_matrix p e e' = poly_shift_matrix p e q := by
  rw [trunc_eq_trunc_matrix_one, trunc_matrix_mul_trunc_matrix 1 hp, one_mul]

theorem trunc_mul_X_pow_compat (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    poly_shift_matrix (r * X ^ i) q n * trunc K q e = poly_shift_matrix (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), poly_shift_matrix, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem trunc_transitive {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_trunc_matrix_one] using trunc_mul_X_pow_compat (1 : K[X]) (i := 0) h e

theorem X_pow_bot_eq_top_map (i q : ℕ) :
    reindex_T (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (poly_shift_matrix (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, top_sub_contains_all _, funext fun r => ?_⟩
    simp only [mulVec_apply_x, poly_shift_matrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (mem_submodule_bot_iff.1 (mem_sub_comap.1 hx)) ⟨r, hr⟩
      rw [mulVec_apply_x, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← sub_map_le_iff_le_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, trunc_mul_trunc_matrix_poly (by simp [add_comm])]
    have : poly_shift_matrix (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [poly_shift_matrix, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, sub_map_zero]

theorem X_pow_bot_is_bot (i q : ℕ) : reindex_T (poly_shift_matrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  companion_matrix_kernel_trivial (pow_ne_zero i X_ne_zero) q i (by simp)

theorem linear_form_natDegree_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem matrix_entry_product_natDegree_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (matrix_row_to_poly g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (linear_form_natDegree_le_one (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem trunc_commutes_with_v (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * matrix_to_companion_matrix g e =
    sup_map_matrix (fun j : Fin e => matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)) n :=
  trunc_mul_coeff_matrix (matrix_entry_product_natDegree_lt g) n

variable {a : good_tuple_structure_truncated_gauge_approximation M}

theorem implies_cocycle_rotation_degree_bounds (h : a.truncation_cone_approximation) : a.valuation_step_increment := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : bidiagonal_matrix (0 : K) 0 e = 0 := by
      ext i j
      simp [bidiagonal_matrix]
    rw [this, sub_map_zero]
    exact bot_le
  · exact sub_map_le_iff_le_comap.2 (h α β e h₀).ge

theorem monotone_trunc (h : a.valuation_step_increment) (e d : ℕ) : ∀ k ≤ d, (a e).map (poly_shift_matrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show poly_shift_matrix (1 : K[X]) e (e + 0) = 1 from trunc_matrix_one_diag e, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (poly_shift_matrix ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← trunc_matrix_mul_trunc_matrix _ (e' := e + d) (by simp; omega), ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings, ← binary_fn_equals_poly_fn]
      exact (sub_map_mono _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem poly_trunc_bound (h : a.valuation_step_increment) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (poly_shift_matrix p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (poly_shift_matrix p 0 e') 0, sub_map_zero]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : poly_shift_matrix p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • poly_shift_matrix (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [poly_shift_matrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, poly_shift_matrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact map_finset_sum_le_cocycle_rotation_degree_bounds _ _ fun k hk => (submodule_map_smul_monotone _ _ _).trans
    (monotone_trunc h e d k (by have := Finset.mem_range.1 hk; omega))

structure IsCompatibleWith (a : good_tuple_structure_truncated_gauge_approximation M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').reindex_T (poly_shift_matrix p e e') = a e

theorem IsCompatibleWith.multiset_nil : IsCompatibleWith a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), trunc_matrix_one_diag, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one]⟩

theorem IsCompatibleWith.valuation_eventually_max (h : a.truncation_cone_approximation) {α β : K} (h₀ : (α, β) ≠ 0) : IsCompatibleWith a (C α * X + C β) 1 :=
  ⟨linear_form_natDegree_le_one α β, by rintro e _ rfl; rw [← binary_fn_equals_poly_fn]; exact h α β e h₀⟩

theorem IsCompatibleWith.mul {p p' : K[X]} {d d' : ℕ} (h : IsCompatibleWith a p d) (h' : IsCompatibleWith a p' d') : IsCompatibleWith a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← trunc_matrix_mul_trunc_matrix p (e' := e + d') (by have := h'.deg; omega), ← sub_comap_comap,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem IsCompatibleWith.pow {p : K[X]} (h : IsCompatibleWith a p 1) (n : ℕ) : IsCompatibleWith a (p ^ n) n := by
  induction n with
  | zero => simpa using IsCompatibleWith.multiset_nil
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem IsCompatibleWith.finprod_2 {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, IsCompatibleWith a (p j) (d j)) :
    IsCompatibleWith a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCompatibleWith.multiset_nil
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem IsCompatibleWith.predicate_contains_x_pow (h : a.truncation_cone_approximation) (n : ℕ) : IsCompatibleWith a (X ^ n) n := by
  simpa using (IsCompatibleWith.valuation_eventually_max h (α := 1) (β := 0) (by simp)).pow n

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
