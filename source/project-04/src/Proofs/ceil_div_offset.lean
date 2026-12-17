module

public import Proofs.truncation_matrix_poly_mul

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} {q : ℕ}

abbrev edge_length (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem ceil_div_offset_iff {r : ℕ} (hr : r < q) {e j : ℕ} : j < edge_length q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem ceil_div_offset_succ_mul {r : ℕ} (hr : r < q) (e : ℕ) : edge_length q r (e + q) = edge_length q r e + 1 := by
  rw [edge_length, edge_length, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem ceil_div_offset_exact_multiple {r : ℕ} (hr : r < q) (m : ℕ) : edge_length q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (ceil_div_offset_iff hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def top_index (e : ℕ) (r : Fin q) (j : Fin (edge_length q r e)) : Fin e := ⟨q * j + r, (ceil_div_offset_iff r.2).1 j.2⟩

theorem arith_progression_bijection (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (edge_length q r e) => top_index e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (ceil_div_offset_iff (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem sum_ceil_div_offset_eq (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, edge_length q r e = e := by
  simpa using Fintype.card_of_bijective (arith_progression_bijection hq e)

theorem ceil_div_offset_succ_case (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → edge_length q r e = e / q ∧ edge_length q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → edge_length q r (e + 1) = edge_length q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (ceil_div_offset_iff (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [ceil_div_offset_iff r.2, ceil_div_offset_iff r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem pull_equals_approx (a : good_tuple_structure_truncated_gauge_approximation M) (e : ℕ) : a.pull q e = indexed_comap_iInf (top_index e) fun r : Fin q => a (edge_length q r e) := by
  refine iInf_congr fun r => congrArg (reindex_T · _) ?_
  ext j i
  simp [swap_zero_eval, if_then_pick, top_index, Fin.ext_iff]

theorem pull_weight_sum_cocycle_rotation_degree_bounds_2 (hq : 0 < q) (a : good_tuple_structure_truncated_gauge_approximation M) (e : ℕ) : log_cubed_bound (a.pull q e) = ∑ r : Fin q, log_cubed_bound (a (edge_length q r e)) := by
  rw [pull_equals_approx, rank_sup_eq_sum_rank (arith_progression_bijection hq e)]

theorem pull_map_bound_by_residue_bounds (hq : 0 < q) {a a' : good_tuple_structure_truncated_gauge_approximation M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (edge_length q r e)).map (t.submatrix (top_index e' r') (top_index e r)) ≤ a' (edge_length q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_equals_approx, pull_equals_approx]
  exact map_sup_le_of_submatrix_le _ fun r' => sup_map_le_of_submatrix_map_le (arith_progression_bijection hq e) (h r')

theorem expand_coeff_formula {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu fatou_component => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, fatou_component]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem expand_submatrix_scalar {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (sup_map_matrix f n).submatrix (top_index n r) id = P.coeff r • sup_map_matrix u (edge_length q r n) := by
  ext i j
  exact (congrArg (coeff · _) (h j)).trans (expand_coeff_formula hP (u j) i r.2)

theorem monomial_expand_submatrix (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (poly_shift_matrix (X ^ k : K[X]) e e').submatrix (top_index e' r') (top_index e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • poly_shift_matrix (X ^ ((k + r) / q)) (edge_length q r e) (edge_length q r' e') := by
  refine expand_submatrix_scalar (f := fun j => X ^ k * X ^ (top_index e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [top_index, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem expand_submatrix_coefficient (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (poly_shift_matrix (expand K q u) e e').submatrix (top_index e' r') (top_index e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • poly_shift_matrix u (edge_length q r e) (edge_length q r' e') := by
  refine expand_submatrix_scalar (f := fun j => expand K q u * X ^ (top_index e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [top_index, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : good_tuple_structure_truncated_gauge_approximation M}

theorem pull_shift_bound (hq : 0 < q) (h : a.is_stable_under_polynomials) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (poly_shift_matrix (X ^ k) e e') ≤ a.pull q e' := by
  refine pull_map_bound_by_residue_bounds hq fun r' r => ?_
  rw [monomial_expand_submatrix hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine poly_trunc_bound h fun j hj => (ceil_div_offset_iff r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [ceil_div_offset_iff r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, sub_map_zero]
    exact bot_le

theorem pull_preserves_property_cocycle_rotation_degree_bounds_2 (hq : 0 < q) (h : a.is_stable_under_polynomials) : (a.pull q).is_stable_under_polynomials := fun α β e => by
  have : bidiagonal_matrix α β e = α • poly_shift_matrix (X ^ 1) e (e + 1) + β • poly_shift_matrix (X ^ 0) e (e + 1) := by
    ext i j
    simp [binary_fn_equals_poly_fn, poly_shift_matrix, add_mul, mul_assoc]
  rw [this]
  exact (map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le
    ((sub_map_smul_le_submodule_lattice_operations_3 _ _ _).trans (pull_shift_bound hq h (by omega)))
    ((sub_map_smul_le_submodule_lattice_operations_3 _ _ _).trans (pull_shift_bound hq h (by omega))))

theorem pull_expand_bound (hq : 0 < q) {u : K[X]} (h : IsCompatibleWith a u 1) (e : ℕ) :
    (a.pull q (e + q)).reindex_T (poly_shift_matrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [pull_equals_approx] at hx ⊢
  refine (mem_indexed_comap_iInf_iff _).2 fun r => ?_
  rw [← h.comap_eq _ _ (ceil_div_offset_succ_mul r.2 e)]
  have hr : base_tag_true M.W ((poly_shift_matrix (expand K q u) e (e + q)).submatrix (top_index _ r) id) x ∈ (a _).1 :=
    (mem_indexed_comap_iInf_iff _).1 (mem_sub_comap.1 hx) r
  rw [linear_map_submatrix_decomposition (arith_progression_bijection hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [expand_submatrix_coefficient] using hr
  · simp [expand_submatrix_coefficient, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem linear_binomial_expand (Λ : chain_threshold_structure K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.phi_factorization, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.phi_factorization, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem phi_preserves_nonzero (Λ : chain_threshold_structure K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem pull_preserves_property_under_frobenius (Λ : chain_threshold_structure K) (h : a.truncation_cone_approximation) : (a.pull Λ.q).truncation_cone_approximation := fun α β e h₀ => by
  have hmul := pull_preserves_property_cocycle_rotation_degree_bounds_2 Λ.q_pos (implies_cocycle_rotation_degree_bounds h)
  refine le_antisymm ?_ (sub_map_le_iff_le_comap.1 (hmul α β e))
  refine le_trans ?_ (pull_expand_bound Λ.q_pos (IsCompatibleWith.linear_map_preserves_reduction h (phi_preserves_nonzero Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := linear_form_natDegree_le_one α β
  rw [← linear_binomial_expand, ← pow_sub_one_mul hq.ne', ← trunc_matrix_mul_trunc_matrix _ (e' := e + 1) (by omega), ← sub_comap_comap, binary_fn_equals_poly_fn]
  refine sub_comap_mono _ (sub_map_le_iff_le_comap.1 (poly_trunc_bound hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
