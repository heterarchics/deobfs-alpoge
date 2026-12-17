module
public import Proofs.trunc_coeff_matrix

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_step_filtration_foundations
namespace cocycle_rotation_degree_bounds
open matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} {q : ℕ}

abbrev level_bound (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

private theorem division_uniqueness_mod_q {j j' r r' : ℕ} (hr : r < q) (hr' : r' < q) :
    q * j + r = q * j' + r' ↔ j = j' ∧ r = r' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hq : 0 < q := by omega
  have h1 := congrArg (· / q) h
  have h2 := congrArg (· % q) h
  simp only [Nat.mul_add_div hq, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr', add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem count_below_iff_lt {r : ℕ} (hr : r < q) {e j : ℕ} : j < level_bound q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, level_bound, Nat.le_div_iff_mul_le (by omega), add_mul, one_mul, mul_comm j]
  generalize q * j = m
  omega

theorem ceil_div_offset_succ_mul {r : ℕ} (hr : r < q) (e : ℕ) : level_bound q r (e + q) = level_bound q r e + 1 := by
  rw [level_bound, level_bound, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem product_inequalities {r : ℕ} (hr : r < q) (m : ℕ) : level_bound q r (q * m) = m := by
  rw [level_bound, show q * m + q - 1 - r =
      (q - 1 - r) + q * m by omega, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]

def property_R_monotone_with_params (e : ℕ) (r : Fin q) (j : Fin (level_bound q r e)) : Fin e := ⟨q * j + r, (count_below_iff_lt r.2).1 j.2⟩

theorem pairing_bijection_sigma (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (level_bound q r e) => property_R_monotone_with_params e p.1 p.2 := by
  refine ⟨fun ⟨r, j⟩ ⟨r', j'⟩ h => ?_, fun i => ?_⟩
  · obtain ⟨hj, hr⟩ := (division_uniqueness_mod_q r.2 r'.2).1 (congrArg Fin.val h)
    obtain rfl : r = r' := Fin.ext hr
    obtain rfl : j = j' := Fin.ext hj
    rfl
  · have hi : q * (i / q) + i % q < e := by rw [Nat.div_add_mod]; exact i.2
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (count_below_iff_lt (Nat.mod_lt _ hq)).2 hi⟩⟩,
        Fin.ext (Nat.div_add_mod _ _)⟩

theorem sum_counts_equals_e (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, level_bound q r e = e := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ (pairing_bijection_sigma hq e))

private theorem rank_eq_of_val_eq {r n : ℕ} (hr : r < q) (e : ℕ) (h : ∀ j, j < n ↔ q * j + r < e) : level_bound
    q r e = n :=
  le_antisymm (not_lt.1 fun hc => lt_irrefl n ((h n).2 ((count_below_iff_lt hr).1 hc)))
    (not_lt.1 fun hc => lt_irrefl _ ((count_below_iff_lt hr).2 ((h _).1 hc)))

theorem count_step_behavior (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → level_bound q r e = e / q ∧ level_bound q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → level_bound q r (e + 1) = level_bound q r e) := by
  have hd := Nat.div_add_mod e q
  have hm := Nat.mod_lt e hq
  refine ⟨fun h => ?_, fun h => rank_eq_of_val_eq r.2 _ fun j => ?_⟩
  · subst h
    refine ⟨rank_eq_of_val_eq hm e fun j => ?_, rank_eq_of_val_eq hm (e + 1) fun j => ?_⟩ <;>
      constructor <;> intro hj <;> nlinarith
  · rw [count_below_iff_lt r.2]
    refine ⟨fun hj => by omega, fun hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hj
    · have hr : (r : ℕ) = e % q := by rw [← hj, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      exact absurd (Fin.ext hr) h

theorem pull_equals_approx (a : compatible_family_truncated_gauge_approximation M) (e : ℕ) : a.pull q e = indexed_comap_iInf (property_R_monotone_with_params e) fun r : Fin q =>
    a (level_bound q r e) := by
  unfold compatible_family_truncated_gauge_approximation.pull indexed_comap_iInf
  congr 1
  funext r
  congr 1
  ext j i
  simp only [one_point_case_split_teichmuller_lift_aggregation, ite_choice, property_R_monotone_with_params]
  by_cases h : (i : ℕ) = q * j + r <;> simp [h, Fin.ext_iff]

theorem pull_weight_sum_cocycle_rotation_degree_bounds_3 (hq : 0 < q) (a : compatible_family_truncated_gauge_approximation M) (e : ℕ) : theta_log_map (a.pull q e) = ∑ r : Fin q,
    theta_log_map (a (level_bound q r e)) := by
  rw [pull_equals_approx, rank_lift_eq_sum (pairing_bijection_sigma hq e)]

theorem pull_map_bound_cocycle_rotation_degree_bounds_3 (hq : 0 < q) {a a' : compatible_family_truncated_gauge_approximation M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (level_bound q r e)).map (t.submatrix (property_R_monotone_with_params e' r') (property_R_monotone_with_params e r)) ≤
        a' (level_bound q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pull_equals_approx, pull_equals_approx]
  exact map_lift_le_of_submatrix_bound _ fun r' => lift_map_le_of_submatrix_bound (pairing_bijection_sigma hq e) fun r => h r' r

theorem coeff_mul_expand {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  have hq : 0 < q := by omega
  rw [coeff_mul, Finset.sum_eq_single (r, q * j)]
  · rw [mul_comm q j, coeff_expand_mul hq]
  · rintro ⟨b, c⟩ hbc kernel_nonzero
    replace hbc : b + c = q * j + r := by simpa using hbc
    by_cases hb : b < q
    · rw [coeff_expand hq]
      split_ifs with hd
      · obtain ⟨d, rfl⟩ := hd
        obtain ⟨h1, h2⟩ := (division_uniqueness_mod_q (j := d) (j' := j) hb hr).1 (by omega)
        exact absurd (by rw [h1, h2]) kernel_nonzero
      · exact mul_zero _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · intro h
    simp [add_comm] at h

theorem submatrix_expand_scalar {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q)
    (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (growth_from_cols f n).submatrix (property_R_monotone_with_params n r) id = P.coeff r • growth_from_cols u (level_bound q r n) := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, growth_from_cols, property_R_monotone_with_params, id, h]
  exact coeff_mul_expand hP _ _ r.2

theorem submatrix_X_pow (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ k : K[X]) e e').submatrix (property_R_monotone_with_params e' r') (property_R_monotone_with_params e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • poly_coeff_matrix_matrix_step_filtration_foundations (X ^ ((k + r) / q)) (level_bound q r e)
          (level_bound q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, poly_coeff_matrix_matrix_step_filtration_foundations, property_R_monotone_with_params]
  have hd := Nat.div_add_mod (k + r) q
  rw [show (X ^ k * X ^ (q * (j : ℕ) + r) : K[X]) =
      X ^ ((k + r) % q) * expand K q (X ^ ((k + r) / q) * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, _root_.map_pow, expand_X, ← pow_mul, ← pow_mul, ← pow_add,
        ← pow_add, ← pow_add]
    congr 1; omega]
  exact coeff_mul_expand (by rw [natDegree_X_pow]; exact Nat.mod_lt _ hq) _ _ r'.2

theorem submatrix_expand (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (poly_coeff_matrix_matrix_step_filtration_foundations (expand K q u) e e').submatrix (property_R_monotone_with_params e' r') (property_R_monotone_with_params e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • poly_coeff_matrix_matrix_step_filtration_foundations u (level_bound q r e) (level_bound q r' e') := by
  ext j' j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, poly_coeff_matrix_matrix_step_filtration_foundations, property_R_monotone_with_params]
  rw [show expand K q u * X ^ (q * (j : ℕ) + r) = X ^ (r : ℕ) * expand K q (u * X ^ (j : ℕ)) by
    rw [map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]; ring]
  exact coeff_mul_expand (by rw [natDegree_X_pow]; exact r.2) _ _ r'.2

variable {a : compatible_family_truncated_gauge_approximation M}

theorem pull_map_X_pow_bound (hq : 0 < q) (h : a.is_stable_under_polynomials) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ k) e e') ≤ a.pull q e' := by
  refine pull_map_bound_cocycle_rotation_degree_bounds_3 hq fun r' r => ?_
  rw [submatrix_X_pow hq, coeff_X_pow]
  split_ifs with ht
  · rw [one_smul]
    refine polynomial_map_bound h fun j hj => ?_
    rw [natDegree_X_pow]
    refine (count_below_iff_lt r'.2).2 ?_
    have h1 := (count_below_iff_lt r.2).1 hj
    have hd := Nat.div_add_mod (k + r) q
    rw [ht, mul_add]
    omega
  · rw [zero_smul]
    refine sub_le_iff_mem.2 fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := mem_map_iff_exists.1 hx
    rw [graded_map_preserves_zero]
    exact zero_mem _

theorem pull_preserves_property_cocycle_rotation_degree_bounds_4 (hq : 0 < q) (h : a.is_stable_under_polynomials) : (a.pull q).is_stable_under_polynomials := by
  intro α β e
  have hs : bidiagonal_matrix α β e = α • poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 1 : K[X]) e (e + 1) + β • poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 0 : K[X]) e
      (e + 1) := by
    ext i j
    simp only [bidiagonal_matrix, poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← pow_add,
        coeff_X_pow]
    split_ifs <;> simp_all <;> omega
  rw [hs]
  refine (submodule_map_add_subadditive _ _ _).trans (sup_le ?_ ?_) <;>
    exact (map_smul_le _ _ _).trans (pull_map_X_pow_bound hq h (by omega))

theorem pull_expand_valuation_bound (hq : 0 < q) {u : K[X]} (h : IsCompatibleWith a u 1) (e : ℕ) :
    (a.pull q (e + q)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (expand K q u) e (e + q)) ≤ a.pull q e := by
  rw [pull_equals_approx, pull_equals_approx]
  refine sub_le_iff_mem.2 fun x hx => (mem_lift_iff_forall_comp _).2 fun r => ?_
  have hx' := (mem_lift_iff_forall_comp _).1 (mem_preimage_iff_x.1 hx) r
  show x ∘ property_R_monotone_with_params e r ∈ (a (level_bound q r e)).1
  rw [← h.comap_eq _ _ (ceil_div_offset_succ_mul r.2 e), mem_preimage_iff_x]
  convert hx' using 1
  rw [show multiplicative_action_instance M.W (poly_coeff_matrix_matrix_step_filtration_foundations (expand K q u) e (e + q)) x ∘ property_R_monotone_with_params (e + q) r =
      multiplicative_action_instance M.W ((poly_coeff_matrix_matrix_step_filtration_foundations (expand K q u) e (e + q)).submatrix (property_R_monotone_with_params (e + q) r) id) x from rfl,
    linear_map_lift_decompose (pairing_bijection_sigma hq e), Finset.sum_eq_single r]
  · rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, submatrix_expand,
      coeff_X_pow]
    simp
  · intro r'' _ kernel_nonzero
    have hr : (r : ℕ) ≠ r'' := fun h => kernel_nonzero (Fin.ext h.symm)
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, submatrix_expand,
        coeff_X_pow]
    simp [hr]
  · intro h
    exact absurd (Finset.mem_univ r) h

theorem frobenius_twist_linear_polynomial (Λ : chain_threshold_structure K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.germ_limit_hom_eq_iff_eventually, Λ.q_pos.ne']
  have hφ : Λ.φ α ≠ 0 := (map_ne_zero Λ.φ).2 hα
  have h1 : α * (-β / α) = -β := by field_simp
  have h2 : Λ.φ α * (-Λ.φ β / Λ.φ α) = -Λ.φ β := by field_simp
  rw [show C α * X + C β = C α * (X - C (-β / α))
      by rw [mul_sub, ← C_mul, h1, C_neg, sub_neg_eq_add],
    mul_pow, Λ.poly, ← C_pow, ← Λ.germ_limit_hom_eq_iff_eventually α]
  simp only [map_add, map_mul, expand_C, expand_X, map_div₀, map_neg]
  rw [mul_sub, ← C_mul, h2, C_neg, sub_neg_eq_add]

theorem phi_preserves_nonzero (Λ : chain_threshold_structure K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem pull_preserves_something (Λ : chain_threshold_structure K) (h : a.truncation_cone_approximation) : (a.pull Λ.q).truncation_cone_approximation := by
  intro α β e hαβ
  have hq := Λ.q_pos
  have hm : (a.pull Λ.q).is_stable_under_polynomials := pull_preserves_property_cocycle_rotation_degree_bounds_4 hq (base_condition_implies_main h)
  refine le_antisymm ?_ (map_le_comap_iff.1 (hm α β e))
  have hl := one_point_poly_degree_le_one α β
  have hT : poly_coeff_matrix_matrix_step_filtration_foundations ((C α * X + C β) ^ (Λ.q - 1)) (e + 1) (e + Λ.q) * bidiagonal_matrix α β e =
      poly_coeff_matrix_matrix_step_filtration_foundations (expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β))) e (e + Λ.q) := by
    rw [linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product (p := C α * X + C β) _ (by omega),
        pow_sub_one_mul hq.ne', frobenius_twist_linear_polynomial]
  refine le_trans ?_ (pull_expand_valuation_bound hq (IsCompatibleWith.linear_combination_of_evaluations h (phi_preserves_nonzero Λ hαβ)) e)
  rw [← hT, ← sub_comap_compose]
  refine sub_comap_mono _ (map_le_comap_iff.1 (polynomial_map_bound hm fun j hj => ?_))
  have := natDegree_pow_le_of_le (Λ.q - 1) hl
  omega

end cocycle_rotation_degree_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
