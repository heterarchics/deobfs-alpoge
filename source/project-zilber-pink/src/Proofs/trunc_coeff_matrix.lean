module
public import Proofs.submodule_matrix_rank_properties

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type}

def growth_from_cols (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem trunc_mul_coeff_compat (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations p n n' * growth_from_cols f n = growth_from_cols (fun j => p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, poly_coeff_matrix_matrix_step_filtration_foundations, growth_from_cols]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem nat_degree_mul_X_pow_bound (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem trunc_mul_trunc_eq_trunc_product (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations p' e' e'' * poly_coeff_matrix_matrix_step_filtration_foundations p e e' = poly_coeff_matrix_matrix_step_filtration_foundations (p' * p) e e'' := by
  refine (trunc_mul_coeff_compat p' (f := fun i : Fin e => p * X ^ (i : ℕ)) (n := e')
    (fun i => (nat_degree_mul_X_pow_bound p i).trans_lt (by omega)) e'').trans (by ext r i; simp [growth_from_cols, poly_coeff_matrix_matrix_step_filtration_foundations, mul_assoc])

theorem trunc_eq_trunc_one (q e : ℕ) : trunc K q e = poly_coeff_matrix_matrix_step_filtration_foundations 1 e q := by
  ext i j; simp [trunc, poly_coeff_matrix_matrix_step_filtration_foundations, coeff_X_pow]

theorem trunc_one_diag_eq_one (e : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations (1 : K[X]) e e = 1 := by
  ext i j; simp [poly_coeff_matrix_matrix_step_filtration_foundations, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_coeff_vec {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * growth_from_cols f n = growth_from_cols f q := by
  simpa [trunc_eq_trunc_one] using trunc_mul_coeff_compat 1 hf q

theorem trunc_mul_trunc_poly {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * poly_coeff_matrix_matrix_step_filtration_foundations p e e' = poly_coeff_matrix_matrix_step_filtration_foundations p e q := by
  rw [trunc_eq_trunc_one, trunc_mul_trunc_eq_trunc_product _ hp, one_mul]

theorem trunc_mul_shifted_poly (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations (r * X ^ i) q n * trunc K q e = poly_coeff_matrix_matrix_step_filtration_foundations (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, poly_coeff_matrix_matrix_step_filtration_foundations, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem trunc_mul_trunc_composition {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_trunc_one] using trunc_mul_shifted_poly (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem trunc_matrix_entry (q e : ℕ) (x : Fin e → M.W) (k : Fin q) :
    multiplicative_action_instance M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [mulVec_apply_x, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem shift_matrix_entry_cocycle_rotation_degree_bounds (i q n : ℕ) (y : Fin q → M.W) (r : Fin n) :
    multiplicative_action_instance M.W (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [mulVec_apply_x, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem trunc_annihilator_of_trunc (i q : ℕ) :
    preimage_2 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i) q (q + i)) := by
  ext x
  rw [mem_preimage_iff_x, mem_bot_iff_x, mem_map_iff_exists]
  refine ⟨fun hx => ⟨fun j => x ⟨j + i, by omega⟩, mem_top_submodule_lattice_operations_2 _, funext fun r => ?_⟩, ?_⟩
  · rw [shift_matrix_entry_cocycle_rotation_degree_bounds]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [trunc_matrix_entry] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [trunc_matrix_entry, shift_matrix_entry_cocycle_rotation_degree_bounds]

theorem shift_trunc_annihilator_trivial (i q : ℕ) : preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy => mem_bot_iff_x.2 (funext fun j => ?_)
  simpa [shift_matrix_entry_cocycle_rotation_degree_bounds] using congrFun ((mem_preimage_iff_x.trans mem_bot_iff_x).1 hy) ⟨j + i, by omega⟩

theorem one_point_poly_degree_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem matrix_poly_degree_bound (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, matrix_row_to_poly, matrix_row_to_poly, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem trunc_commutes (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * left_J_negation g e =
    growth_from_cols (fun j : Fin e => matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j)) n :=
  trunc_mul_coeff_vec (matrix_poly_degree_bound g) n

variable {a : compatible_family_truncated_gauge_approximation M}

private theorem linear_poly_trunc_eq (α β : K) (e : ℕ) : bidiagonal_matrix α β e = poly_coeff_matrix_matrix_step_filtration_foundations (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [bidiagonal_matrix, poly_coeff_matrix_matrix_step_filtration_foundations, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem base_condition_implies_main (h : a.truncation_cone_approximation) : a.is_stable_under_polynomials := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show bidiagonal_matrix (0 : K) 0 e = 0 by ext; simp [bidiagonal_matrix]]
  · exact map_le_iff_le_comap_2.2 (h α β e hab).ge

theorem monomial_map_bound (h : a.is_stable_under_polynomials) (e d : ℕ) : ∀ k ≤ d, (a e).map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, trunc_one_diag_eq_one]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp (poly_coeff_matrix_matrix_step_filtration_foundations (C α * X + C β) (e + d) (e + d + 1)) (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ k') e (e + d)) (a e)
    rw [trunc_mul_trunc_eq_trunc_product _ (by simp; omega), hX, ← linear_poly_trunc_eq] at hm
    rw [← add_assoc, ← hm]
    exact (sub_map_mono _ (ih k' hk')).trans (h α β _)

private theorem coefficient_expansion (p : K[X]) (e e' : ℕ) :
    poly_coeff_matrix_matrix_step_filtration_foundations p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • poly_coeff_matrix_matrix_step_filtration_foundations (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [poly_coeff_matrix_matrix_step_filtration_foundations, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, poly_coeff_matrix_matrix_step_filtration_foundations, mul_assoc]

theorem polynomial_map_bound (h : a.is_stable_under_polynomials) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (poly_coeff_matrix_matrix_step_filtration_foundations p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ => mem_bot_iff_x.2 (funext fun i => i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [coefficient_expansion]
  exact map_sum_matrix_le _ _ fun k hk =>
    (map_smul_le _ _ _).trans (monomial_map_bound h e d k (by simp at hk; omega))

structure IsCompatibleWith (a : compatible_family_truncated_gauge_approximation M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations p e e') = a e

theorem IsCompatibleWith.one_2 : IsCompatibleWith a 1 0 :=
  ⟨by simp, fun e _ he => by rw [he, add_zero, trunc_one_diag_eq_one, sub_comap_one_eq_self_matrix_split_and_selection]⟩

theorem IsCompatibleWith.linear_combination_of_evaluations (h : a.truncation_cone_approximation) {α β : K} (h₀ : (α, β) ≠ 0) : IsCompatibleWith a (C α * X + C β) 1 :=
  ⟨one_point_poly_degree_le_one α β, fun e _ he => he ▸ linear_poly_trunc_eq α β e ▸ h α β e h₀⟩

theorem IsCompatibleWith.mul {p p' : K[X]} {d d' : ℕ} (h : IsCompatibleWith a p d) (h' : IsCompatibleWith a p' d') : IsCompatibleWith a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he => ?_⟩
  rw [← trunc_mul_trunc_eq_trunc_product p (e' := e + d') (by have := h'.deg; omega), ← sub_comap_compose,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem IsCompatibleWith.height_prod_le {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, IsCompatibleWith a (p j) (d j)) :
    IsCompatibleWith a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsCompatibleWith.one_2
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem IsCompatibleWith.pow {p : K[X]} (h : IsCompatibleWith a p 1) (n : ℕ) : IsCompatibleWith a (p ^ n) n := by
  simpa using IsCompatibleWith.height_prod_le (Finset.range n) fun _ => h

theorem IsCompatibleWith.graded_poly_condition_X_pow (h : a.truncation_cone_approximation) (n : ℕ) : IsCompatibleWith a (X ^ n) n := by
  simpa using (IsCompatibleWith.linear_combination_of_evaluations h (α := 1) (β := 0) (by simp)).pow n

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
