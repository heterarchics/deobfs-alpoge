import Proofs.germ_height_bound

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace ackermann_bound_and_interpolation

private theorem tower_index_additive (h k x : ℕ) : sub_fin_succ (h + k) x = sub_fin_succ h (sub_fin_succ k x) := by
  induction h with
  | zero => simp [diophantine_approximation_height_bounds.sub_fin_succ]
  | succ h ih => rw [Nat.add_right_comm, diophantine_approximation_height_bounds.sub_fin_succ, ih, diophantine_approximation_height_bounds.sub_fin_succ]

private theorem f_h_monotone (h : ℕ) : Monotone (sub_fin_succ h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

private theorem iterate_increasing (h x : ℕ) : x ≤ sub_fin_succ h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

private theorem f_h_grows_by_one (h x : ℕ) : sub_fin_succ h x + 1 ≤ sub_fin_succ h (x + 1) := by
  induction h with
  | zero => simp [diophantine_approximation_height_bounds.sub_fin_succ]
  | succ h ih =>
    rw [diophantine_approximation_height_bounds.sub_fin_succ, diophantine_approximation_height_bounds.sub_fin_succ]
    calc 2 ^ sub_fin_succ h x + 1 ≤ 2 ^ sub_fin_succ h x * 2 := by have := Nat.one_le_two_pow (n := sub_fin_succ h x); omega
      _ = 2 ^ (sub_fin_succ h x + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ sub_fin_succ h (x + 1) := Nat.pow_le_pow_right   (by norm_num) ih

private theorem f_h_plus_one_grows_by_two (h x : ℕ) : 2 * sub_fin_succ (h + 1) x ≤ sub_fin_succ (h + 1) (x + 1) := by
  rw [diophantine_approximation_height_bounds.sub_fin_succ, diophantine_approximation_height_bounds.sub_fin_succ]
  calc 2 * 2 ^ sub_fin_succ h x = 2 ^ (sub_fin_succ h x + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ sub_fin_succ h (x + 1) := Nat.pow_le_pow_right (by norm_num) (f_h_grows_by_one h x)

private def top (n d β : ℕ) : ℕ := 10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)

private theorem ackermann_bounded_by_top (n d β : ℕ) : error_schedule_ab (n + d) β ≤ sub_fin_succ 5 (top n d β) := by
  unfold error_schedule_ab top
  rw [show (5 : ℕ) = 4 + 1 from rfl, tower_index_additive]
  refine f_h_monotone 4 ?_
  calc 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * (β + 1) ≤ 2 ^ (10 ^ 4 * (n + d + 1) ^ 3) * 2 ^ (β + 1) :=
        Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := (pow_add _ _ _).symm
    _ = sub_fin_succ 1 (10 ^ 4 * (n + d + 1) ^ 3 + (β + 1)) := rfl

private theorem top_le_cubic_bound {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    top n d (2 * (g + 1)) + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (n + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (n + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold top
  nlinarith

private theorem ackermann_le {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    error_schedule_ab (n + d) (2 * (g + 1)) ≤ error_schedule_g g :=
  (ackermann_bounded_by_top n d _).trans (f_h_monotone 5 (by have := top_le_cubic_bound hn hd; omega))

private theorem doubled_expr_le {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) :
    2 * (d * (n + 1) + error_schedule_ab (n + d) (2 * (g + 1))) ≤ error_schedule_g g := by
  set A := top n d (2 * (g + 1)) with hA
  have hT := ackermann_bounded_by_top n d (2 * (g + 1))
  rw [← hA] at hT
  have h_j_bound_2 : d * (n + 1) ≤ sub_fin_succ 5 A := by
    have : d * (n + 1) ≤ A := by
      rw [hA]; unfold top
      have h1 : d * (n + 1) ≤ (n + d + 1) ^ 3 :=
        calc d * (n + 1) ≤ (n + d + 1) * (n + d + 1) := Nat.mul_le_mul (by omega) (by omega)
          _ = (n + d + 1) ^ 2 := by ring
          _ ≤ (n + d + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact this.trans (iterate_increasing 5 A)
  have h4 : 4 * sub_fin_succ 5 A ≤ sub_fin_succ 5 (A + 2) := by
    have h1 := f_h_plus_one_grows_by_two 4 A
    have h2 := f_h_plus_one_grows_by_two 4 (A + 1)
    have h3 : 2 * sub_fin_succ 5 A ≤ sub_fin_succ 5 (A + 1) := h1
    have h_g3_fixed : 2 * sub_fin_succ 5 (A + 1) ≤ sub_fin_succ 5 (A + 2) := h2
    omega
  have hB : sub_fin_succ 5 (A + 2) ≤ error_schedule_g g := f_h_monotone 5 (top_le_cubic_bound hn hd)
  set T := sub_fin_succ 5 A
  set S := error_schedule_ab (n + d) (2 * (g + 1))
  omega

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)), R.support ⊆ s →
      ∑ a ∈ R.support, (R.coeff a).natAbs = ∑ a ∈ s, (R.coeff a).natAbs := fun R s h =>
    Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]
  rw [key (P + Q) (P.support ∪ Q.support) support_add, key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [AddMonoidAlgebra.coeff_add]; exact Int.natAbs_add_le _ _

private theorem sum_nat_abs_coeffs_neg {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private theorem mvpoly_linear_coeff_sum_bound {σ : Type} {n : ℕ} (f : Fin n → σ) :
    ∑ a ∈ (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).support,
      ((1 + ∑ i, X (f i) : MvPolynomial σ ℤ).coeff a).natAbs ≤ n + 1 := by
  classical
  let c : MvPolynomial σ ℤ → ℕ := fun P => ∑ a ∈ P.support, (P.coeff a).natAbs
  have hsum : c (∑ i, X (f i)) ≤ ∑ i, c (X (f i)) :=
    Finset.le_sum_of_subadditive c (by simp [c]) (mvpoly_coeff_sum_triangle) _ _
  have hX : ∀ i, c (X (f i)) = 1 := fun i => by simp [c, support_X]
  have h1 : c 1 = 1 := by simp [c]
  calc c (1 + ∑ i, X (f i)) ≤ c 1 + c (∑ i, X (f i)) := mvpoly_coeff_sum_triangle _ _
    _ ≤ 1 + ∑ i, c (X (f i)) := by rw [h1]; exact Nat.add_le_add_left hsum 1
    _ = n + 1 := by simp [hX, add_comm]

private theorem mvpoly_linear_total_degree_le_one {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]

private theorem mvpoly_linear_satisfies {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    main_estimates_and_descent b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) :=
  ⟨(mvpoly_linear_total_degree_le_one f).trans (by omega),
    (mvpoly_linear_coeff_sum_bound f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩

private theorem variable_has_bounded_coeff {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : main_estimates_and_descent b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem mvpoly_linear_nonzero {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private def sum_or_single_var_poly (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ :=
  k.elim (1 + ∑ i, X (some i)) fun i => X (some i)

private def none_minus_sum_or_single (n : ℕ) (k : Option (Fin n)) : MvPolynomial (Option (Fin n)) ℤ := X none - sum_or_single_var_poly n k

private theorem none_minus_sum_or_single_is {n b : ℕ} (hb : n + 2 ≤ b) (k : Option (Fin n)) : main_estimates_and_descent b (none_minus_sum_or_single n k) := by
  classical
  have total_coeff_degree : (sum_or_single_var_poly n k).totalDegree ≤ 1 := by
    cases k with
    | none => exact mvpoly_linear_total_degree_le_one _
    | some i => exact (totalDegree_X _).le
  have hc : ∑ a ∈ (sum_or_single_var_poly n k).support, ((sum_or_single_var_poly n k).coeff a).natAbs ≤ n + 1 := by
    cases k with
    | none => exact mvpoly_linear_coeff_sum_bound _
    | some i => simp [sum_or_single_var_poly, support_X]
  refine ⟨(totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) (by omega)), ?_⟩
  unfold none_minus_sum_or_single
  rw [sub_eq_add_neg]
  refine (mvpoly_coeff_sum_triangle _ _).trans ?_
  rw [sum_nat_abs_coeffs_neg]
  have hX : ∑ a ∈ (X none : MvPolynomial (Option (Fin n)) ℤ).support,
      ((X none : MvPolynomial (Option (Fin n)) ℤ).coeff a).natAbs = 1 := by simp [support_X]
  rw [hX]
  exact le_trans (b := b) (by omega) (Nat.lt_two_pow_self).le

private def pseudo_rank_sum {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

private def replace_key_with_none {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

private def kronecker_delta_shifted {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

private theorem shifted_kronecker_matrix_det_one {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
    (Matrix.of fun s t : Fin n => (kronecker_delta_shifted s (replace_key_with_none k t) : F)).det = 1 := by
  cases k with
  | none =>
    have : (Matrix.of fun s t : Fin n => (kronecker_delta_shifted s (replace_key_with_none none t) : F)) = 1 := by
      ext s t
      simp [kronecker_delta_shifted, replace_key_with_none, Matrix.one_apply]
    rw [this, Matrix.det_one]
  | some j =>
    have : (Matrix.of fun s t : Fin n => (kronecker_delta_shifted s (replace_key_with_none (some j) t) : F)) =
        1 + Matrix.replicateCol Unit (fun s => if s = j then (0 : F) else 1) *
          Matrix.replicateRow Unit (Pi.single j (1 : F)) := by
      ext s t
      by_cases ht : t = j
      · subst ht
        by_cases hs : s = t
        · subst hs; simp [kronecker_delta_shifted, replace_key_with_none, Matrix.mul_apply]
        · simp [kronecker_delta_shifted, replace_key_with_none, Matrix.mul_apply, hs]
      · simp [kronecker_delta_shifted, replace_key_with_none, Matrix.one_apply, Matrix.mul_apply, ht]
    rw [this]
    exact (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans (by simp)

private theorem interpolation_formula_ackermann_bound_and_interpolation {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
    (k : Option (Fin n)) : cauchy_determinant z kronecker_delta_shifted (replace_key_with_none k) = z k / ∏ k', z k' := by
  have hM : (Matrix.of fun s t => kronecker_delta_shifted s (replace_key_with_none k t) / z (replace_key_with_none k t)) =
      (Matrix.of fun s t : Fin n => (kronecker_delta_shifted s (replace_key_with_none k t) : F)) *
        Matrix.diagonal fun t => (z (replace_key_with_none k t))⁻¹ := by
    ext s t
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [cauchy_determinant, hM, Matrix.det_mul, shifted_kronecker_matrix_det_one, Matrix.det_diagonal, one_mul,
    Finset.prod_inv_distrib, Fintype.prod_option]
  have hP : ∏ t, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
  cases k with
  | none =>
    simp only [replace_key_with_none, reduceCtorEq, ite_false]
    field_simp [hz none]
  | some j =>
    have h1 : ∏ t, z (replace_key_with_none (some j) t) = z none * ∏ t ∈ Finset.univ.erase j, z (some t) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [replace_key_with_none]
      · exact Finset.prod_congr rfl fun t ht => by simp [replace_key_with_none, Finset.ne_of_mem_erase ht]
    have h2 : ∏ t, z (some t) = z (some j) * ∏ t ∈ Finset.univ.erase j, z (some t) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    have hE : ∏ t ∈ Finset.univ.erase j, z (some t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => hz _
    rw [h1, h2]
    field_simp [hz none, hz (some j), hE]

private theorem log_height_zero_for_unit_vector {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have kernel_nonzero : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have boolean_component_weight : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq kernel_nonzero]
  simp [boolean_component_weight]

private def identity_like_matrix_entry {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

private theorem log_height_cons_bound_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (pseudo_rank_sum x) := by
  have hA : logHeight (identity_like_matrix_entry (F := F) n) = 0 := by
    refine log_height_zero_for_unit_vector _ (fun e => ?_) (0, none) (by simp [identity_like_matrix_entry])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [identity_like_matrix_entry, hj]
    · by_cases hj : j = 0
      · simp [identity_like_matrix_entry, hj]
      · by_cases h : j = i.succ <;> simp [identity_like_matrix_entry, hj, h]
  have hy : (fun j => ∑ k, identity_like_matrix_entry n (j, k) * pseudo_rank_sum x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [identity_like_matrix_entry, pseudo_rank_sum, Fintype.sum_option]
    | succ i => simp [identity_like_matrix_entry, pseudo_rank_sum, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (identity_like_matrix_entry (F := F) n) (pseudo_rank_sum x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

private theorem mean_log_abs_norm_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ affine_cover_data_matrix_quadratic_forms.local_height_weight w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem nonunit_places_finite_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, pseudo_rank_sum x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem log_height_decomposition_bound_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, pseudo_rank_sum x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, cauchy_determinant (pseudo_rank_sum x) kronecker_delta_shifted (a w) ≠ 0) ∧ (∀ w, cauchy_determinant (pseudo_rank_sum x) kronecker_delta_shifted (b w) ≠ 0) ∧
      logHeight (pseudo_rank_sum x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        affine_cover_data_matrix_quadratic_forms.local_height_weight w ≤ height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (pseudo_rank_sum x) kronecker_delta_shifted) (fun I s => pseudo_rank_sum x (I s)) a b := by
  set z := pseudo_rank_sum x with z_def
  set P := ∏ k, z k with h_p_def_4
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hz k
  set J : Option (Fin n) → F := fun k => z k / P with def_j_eq
  have left_kernel_of_one_minus_eps : ∀ k, J k ≠ 0 := fun k => div_ne_zero (hz k) hP
  have hJ' : ∀ k, cauchy_determinant z kronecker_delta_shifted (replace_key_with_none k) = J k := interpolation_formula_ackermann_bound_and_interpolation z hz
  choose a1_2 hkv using fun v : InfinitePlace F => exists_eq_ciSup_of_finite (f := fun k => v (J k))
  choose kw h_nk_plus_k_bound using fun w : FinitePlace F => exists_eq_ciSup_of_finite (f := fun k => w (J k))
  refine ⟨fun v => replace_key_with_none (a1_2 v), fun w => replace_key_with_none (kw w), fun v => by rw [hJ']; exact left_kernel_of_one_minus_eps _,
    fun w => by rw [hJ']; exact left_kernel_of_one_minus_eps _, ?_⟩
  have hfin := nonunit_places_finite_ackermann_bound_and_interpolation x hz
  set S := hfin.toFinset with hS
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), affine_cover_data_matrix_quadratic_forms.local_height_weight w =
      ∑ w ∈ S, affine_cover_data_matrix_quadratic_forms.local_height_weight w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have cone_satisfaction_2 : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have h_sup_eq_one : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [h_p_def_4, map_prod]; exact Finset.prod_eq_one fun k _ => cone_satisfaction_2 w hw k
    simp [def_j_eq, map_div₀, cone_satisfaction_2 w hw, hwP]
  have h_sup_pos : ∀ v : InfinitePlace F, 0 < ⨆ k, v (J k) := fun v =>
    (v.pos_iff.2 (left_kernel_of_one_minus_eps none)).trans_le (le_ciSup (f := fun k => v (J k)) (Finite.bddAbove_range _) none)
  have sup_jk_positive : ∀ w : FinitePlace F, 0 < ⨆ k, w (J k) := fun w =>
    (FinitePlace.pos_iff.2 (left_kernel_of_one_minus_eps none)).trans_le (le_ciSup (f := fun k => w (J k)) (Finite.bddAbove_range _) none)
  have hH : logHeight z = ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) +
      ∑ w ∈ S, Real.log (⨆ k, w (J k)) := by
    have j_eq_inv_mul : J = P⁻¹ • z := funext fun k => by simp [def_j_eq, div_eq_inv_mul]
    have j_squared_eq_neg_one : J ≠ 0 := fun h => left_kernel_of_one_minus_eps none (congrFun h none)
    rw [← logHeight_smul_eq_logHeight z (inv_ne_zero hP), ← j_eq_inv_mul, logHeight_eq_log_mulHeight,
      NumberField.mulHeight_eq j_squared_eq_neg_one, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (h_sup_pos v).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (sup_jk_positive w).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (h_sup_pos v).ne'), Real.log_prod (fun w _ => (sup_jk_positive w).ne')]
    · simp only [Real.log_pow]
    · intro w hw
      by_contra w_in_s
      exact hw (h_sup_eq_one w w_in_s)
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ affine_cover_data_matrix_quadratic_forms.local_height_weight w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, affine_cover_data_matrix_quadratic_forms.local_height_weight w ≤
        ∑ v : InfinitePlace F, v.mult * Real.log (⨆ k, v (J k)) + ∑ᶠ w, (Real.log (⨆ k, w (J k)) - c w) := by
    intro c hc hc0
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, hH, Finset.sum_sub_distrib]
    · linarith [Finset.sum_le_sum fun w (_ : w ∈ S) => hc w]
    · intro w hw
      by_contra w_in_s
      exact hw (by simp [h_sup_eq_one w w_in_s, hc0 w w_in_s])
  rw [height_sum_diophantine_approximation_framework_2_2]
  simp only [hJ', hkv, h_nk_plus_k_bound]
  rw [hN]
  refine main _ (fun w => ?_) (fun w hw => ?_)
  · split_ifs
    · exact le_rfl
    · exact mean_log_abs_norm_nonneg w
  · simp [cone_satisfaction_2 w hw]

private theorem log_height_one_le_cons_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem of_none_minus_sum_or_single {n : ℕ} (k : Option (Fin n)) : rename_option_to_sum (none_minus_sum_or_single n) k =
    X (Sum.inr k) - k.elim (1 + ∑ i, X (Sum.inl i)) (fun i => X (Sum.inl i)) := by
  cases k <;> simp [rename_option_to_sum, none_minus_sum_or_single, sum_or_single_var_poly, map_sum]

private theorem lagrange_interpolation_identity_ackermann_bound_and_interpolation {F : Type} [Field F] {n : ℕ} (x : Fin n → F) :
    trivial_square_zero_spec (rename_option_to_sum (none_minus_sum_or_single n)) (Sum.elim x (pseudo_rank_sum x))
      (fun s => Sum.elim (fun t => if s = t then (1 : F) else 0) fun k => kronecker_delta_shifted s k) := by
  classical
  refine ⟨fun k => ?_, ?_, fun s t => rfl, fun s k => ?_⟩
  · cases k <;> simp [of_none_minus_sum_or_single, pseudo_rank_sum, map_sum]
  · have hM : (Matrix.of fun i j : Option (Fin n) =>
        aeval (Sum.elim x (pseudo_rank_sum x)) (pderiv (Sum.inr j) (rename_option_to_sum (none_minus_sum_or_single n) i))) = 1 := by
      ext i j
      cases i <;> simp [of_none_minus_sum_or_single, pderiv_X, Pi.single_apply, Matrix.one_apply, map_sum, eq_comm]
    rw [hM, Matrix.det_one]
    exact one_ne_zero
  · cases k <;> simp [of_none_minus_sum_or_single, pderiv_X, Pi.single_apply, map_sum, Fintype.sum_sum_type,
      kronecker_delta_shifted, Finset.sum_ite_eq, Finset.filter_eq']

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : main_estimates_and_descent e H) (he : e ≤ e') :
    main_estimates_and_descent e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩


private theorem function_bound_let_D {g n d : ℕ} {Y N L S T FS s c : ℝ} (hY : 0 ≤ Y) (hS1 : S ≤ n * Y)
    (hc : Y ≤ d * Real.log (n + 1) + T) (ideal_restriction_norm_bound : T - N ≤ FS)
    (bound_monotone_exponent : FS ≤ (1 / 2 ^ (2 * (g + 1)) : ℝ) * S + (L + s)) (h_exponent_bound : (n : ℝ) * (g + 2) ≤ 2 ^ (2 * (g + 1)))
    (hs : 0 ≤ s) (hC : 2 * ((d : ℝ) * (n + 1) + s) ≤ c) :
    Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + L) + c := by
  have nonvanishing_log_representation : Real.log (n + 1) ≤ n + 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set α : ℝ := 1 / 2 ^ (2 * (g + 1)) with h_alpha_def
  have hα0 : 0 ≤ α := by positivity
  have alpha_n_bound : α * n ≤ 1 / (g + 2) := by
    rw [h_alpha_def, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have alpha_s_le : α * S ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right alpha_n_bound hY)
  set K : ℝ := d * Real.log (n + 1) + s with h_k_def_2
  have h_log_nonneg_20 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK0 : 0 ≤ K := by positivity
  have y_upper_bound : Y - 1 / (g + 2) * Y ≤ (N + L) + K := by linarith
  have h_bound_plus_kappa : Y ≤ (1 + 1 / (g + 1 : ℝ)) * ((N + L) + K) := by
    have fiber_product_construction : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [fiber_product_construction]
    exact mul_le_mul_of_nonneg_left y_upper_bound (by positivity)
  have h_log_le_linear : (d : ℝ) * Real.log (n + 1) ≤ d * (n + 1) := mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg d)
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ c := by
    have inv_g_succ_le_one : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ ≤ 2 * ((d : ℝ) * (n + 1) + s) := by rw [h_k_def_2]; linarith
      _ ≤ c := hC
  rw [mul_add] at h_bound_plus_kappa
  linarith

end ackermann_bound_and_interpolation

open ackermann_bound_and_interpolation in
theorem conjecture_f_complexity_bound : ackermann_bound_and_interpolation := by
  intro _ hD g n hn F _ _ h_g_bound_2 x
  have g_plus_two_le_error : g + 2 ≤ error_schedule_g g := by
    unfold error_schedule_g
    have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact (show g + 2 ≤ 10 ^ 8 * (g + 1) ^ 3 by linarith).trans (iterate_increasing 5 _)
  by_cases hz : ∃ k, pseudo_rank_sum x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    generalize error_schedule_g g = c at g_plus_two_le_error
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, mvpoly_linear_nonzero id, mvpoly_linear_satisfies (by omega) id, ?_⟩
      simpa [pseudo_rank_sum] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, variable_has_bounded_coeff (by omega) i, by simpa [pseudo_rank_sum] using hk⟩
  push Not at hz
  clear g_plus_two_le_error
  have hg1 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have hsq : 2 ^ (2 * (g + 1)) = 2 ^ (g + 1) * 2 ^ (g + 1) := by rw [two_mul, pow_add]
  have h_exponent_bound : n * (g + 2) ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hn2 : n + 2 ≤ 2 ^ (2 * (g + 1)) := by rw [hsq]; nlinarith
  have hQ := hD n (2 * (g + 1)) (Fin n) (Option (Fin n)) (none_minus_sum_or_single n) (by simp) (by simp; omega) (none_minus_sum_or_single_is hn2) F
    (Sum.elim x (pseudo_rank_sum x)) _ (lagrange_interpolation_identity_ackermann_bound_and_interpolation x)
  clear hD
  rcases hQ with hE | cubic_diophantine_bound_for_helper_fn
  · left
    obtain ⟨H, h_alg_indep_apply, h_second_component_15, h_remaining_18⟩ := hE
    exact ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding h_second_component_15 (ackermann_le hn h_g_bound_2), h_remaining_18⟩
  right
  obtain ⟨a, b, ha, hb, ideal_restriction_norm_bound⟩ := log_height_decomposition_bound_ackermann_bound_and_interpolation x hz
  have bound_monotone_exponent := cubic_diophantine_bound_for_helper_fn (fun w => Sum.inr ∘ a w) (fun w => Sum.inr ∘ b w) ha hb
  clear cubic_diophantine_bound_for_helper_fn
  change height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (pseudo_rank_sum x) kronecker_delta_shifted) (fun I s => pseudo_rank_sum x (I s)) a b ≤
    (1 / 2 ^ (2 * (g + 1)) : ℝ) * ∑ i, logHeight₁ (x i) +
      (Real.log |(discr F : ℝ)| + (error_schedule_ab (n + finrank ℚ F) (2 * (g + 1)) : ℝ)) at bound_monotone_exponent
  have hC := doubled_expr_le hn h_g_bound_2
  generalize error_schedule_ab (n + finrank ℚ F) (2 * (g + 1)) = s at hC bound_monotone_exponent
  generalize error_schedule_g g = c at hC ⊢
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_one_le_cons_ackermann_bound_and_interpolation x i
  exact function_bound_let_D (logHeight_nonneg _) hS1 (log_height_cons_bound_ackermann_bound_and_interpolation x) ideal_restriction_norm_bound bound_monotone_exponent (by exact_mod_cast h_exponent_bound)
    (Nat.cast_nonneg _) (by exact_mod_cast hC)

end bounded_height_framework.V.height_bound_roth_theorem
