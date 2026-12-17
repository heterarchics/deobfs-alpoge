import Proofs.height_bound_conjectures

noncomputable section
namespace bounded_height_framework.number_field_height.theta_kernel_operator_norm
open NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent has_small_degree_annihilator trivial_square_zero_spec cauchy_determinant)
open Fintype (card)

def eval_sum_or_single {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
  k.elim (1 + ∑ i, x i) x

def replace_key_with_none {n : ℕ} (k : Option (Fin n)) (t : Fin n) : Option (Fin n) :=
  if some t = k then none else some t

def kronecker_delta_shifted {F : Type} [Field F] {n : ℕ} (s : Fin n) (k : Option (Fin n)) : F :=
  k.elim 1 fun i => if s = i then 1 else 0

theorem shifted_kronecker_matrix_det_one {F : Type} [Field F] {n : ℕ} (k : Option (Fin n)) :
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

theorem interpolation_formula_ackermann_bound_and_interpolation {F : Type} [Field F] {n : ℕ} (z : Option (Fin n) → F) (hz : ∀ k, z k ≠ 0)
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

theorem log_height_zero_for_unit_vector {F ι : Type} [Field F] [NumberField F] [Finite ι] (y : ι → F)
    (hy : ∀ e, y e = 0 ∨ y e = 1 ∨ y e = -1) (e₀ : ι) (he₀ : y e₀ = 1) : logHeight y = 0 := by
  have kernel_nonzero : y ≠ 0 := fun h => one_ne_zero (he₀.symm.trans (congrFun h e₀))
  have boolean_component_weight : ∀ v : AbsoluteValue F ℝ, ⨆ e, v (y e) = 1 := by
    intro v
    have : Nonempty ι := ⟨e₀⟩
    refine le_antisymm (ciSup_le fun e => ?_) (le_ciSup_of_le (Finite.bddAbove_range _) e₀ (by simp [he₀]))
    rcases hy e with h | h | h <;> simp [h]
  rw [logHeight_eq_log_mulHeight, Height.mulHeight_eq kernel_nonzero]
  simp [boolean_component_weight]

def identity_like_matrix_entry {F : Type} [Field F] (n : ℕ) (e : Fin (n + 1) × Option (Fin n)) : F :=
  if e.1 = 0 then e.2.elim 1 fun _ => -1 else e.2.elim 0 fun i => if e.1 = i.succ then 1 else 0

theorem log_height_cons_bound_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ finrank ℚ F * Real.log (n + 1) + logHeight (eval_sum_or_single x) := by
  have hA : logHeight (identity_like_matrix_entry (F := F) n) = 0 := by
    refine log_height_zero_for_unit_vector _ (fun e => ?_) (0, none) (by simp [identity_like_matrix_entry])
    rcases e with ⟨j, _ | i⟩
    · by_cases hj : j = 0 <;> simp [identity_like_matrix_entry, hj]
    · by_cases hj : j = 0
      · simp [identity_like_matrix_entry, hj]
      · by_cases h : j = i.succ <;> simp [identity_like_matrix_entry, hj, h]
  have hy : (fun j => ∑ k, identity_like_matrix_entry n (j, k) * eval_sum_or_single x k) = (Fin.cons 1 x : Fin (n + 1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [identity_like_matrix_entry, eval_sum_or_single, Fintype.sum_option]
    | succ i => simp [identity_like_matrix_entry, eval_sum_or_single, Fintype.sum_option, Fin.succ_ne_zero]
  have h := logHeight_linearMap_apply_le (identity_like_matrix_entry (F := F) n) (eval_sum_or_single x)
  rw [hy, hA, totalWeight_eq_finrank, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  push_cast at h
  linarith

theorem finite_place_value_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ height_bound_specialization.local_height_weight w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

theorem nonunit_places_finite_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, eval_sum_or_single x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

theorem log_height_decomposition_bound_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, eval_sum_or_single x k ≠ 0) :
    ∃ (a : InfinitePlace F → Fin n → Option (Fin n)) (b : FinitePlace F → Fin n → Option (Fin n)),
      (∀ w, cauchy_determinant (eval_sum_or_single x) kronecker_delta_shifted (a w) ≠ 0) ∧ (∀ w, cauchy_determinant (eval_sum_or_single x) kronecker_delta_shifted (b w) ≠ 0) ∧
      logHeight (eval_sum_or_single x) - ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        height_bound_specialization.local_height_weight w ≤ height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (eval_sum_or_single x) kronecker_delta_shifted) (fun I s => eval_sum_or_single x (I s)) a b := by
  set z := eval_sum_or_single x with z_def
  set P := ∏ k, z k with h_p_def_2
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
  have hN : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), height_bound_specialization.local_height_weight w =
      ∑ w ∈ S, height_bound_specialization.local_height_weight w := finsum_mem_eq_finite_toFinset_sum _ hfin
  have cone_satisfaction : ∀ w ∉ S, ∀ k, w (z k) = 1 := by
    intro w hw k
    rw [hS, Set.Finite.mem_toFinset] at hw
    simp only [Set.mem_ofPred_eq, not_or, not_exists, not_not] at hw
    cases k with
    | none => exact hw.1
    | some i => exact hw.2 i
  have h_sup_eq_one : ∀ w ∉ S, ⨆ k, w (J k) = 1 := by
    intro w hw
    have hwP : w P = 1 := by rw [h_p_def_2, map_prod]; exact Finset.prod_eq_one fun k _ => cone_satisfaction w hw k
    simp [def_j_eq, map_div₀, cone_satisfaction w hw, hwP]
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
  have main : ∀ c : FinitePlace F → ℝ, (∀ w, c w ≤ height_bound_specialization.local_height_weight w) → (∀ w ∉ S, c w = 0) →
      logHeight z - ∑ w ∈ S, height_bound_specialization.local_height_weight w ≤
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
    · exact finite_place_value_nonneg w
  · simp [cone_satisfaction w hw]

theorem log_height_one_le_cons_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

end bounded_height_framework.number_field_height.theta_kernel_operator_norm
