import Proofs.height_bound_statements

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open NumberField Height MvPolynomial Module bounded_height_framework.V
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds Lift main_estimates_and_descent has_small_degree_annihilator trivial_square_zero_spec cauchy_determinant)
open Fintype (card)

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

private theorem sum_of_variables_height_bound {σ : Type} {n b : ℕ} (hb : n + 1 ≤ b) (f : Fin n → σ) :
    main_estimates_and_descent b (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨?_, (mvpoly_linear_coeff_sum_bound f).trans (hb.trans (Nat.lt_two_pow_self).le)⟩
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X]; omega

private theorem mvpoly_variable_satisfies {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : main_estimates_and_descent b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_X i).le.trans hb, ?_⟩
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem one_has_property {σ : Type} (b : ℕ) : main_estimates_and_descent b (1 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩

private theorem mvpoly_linear_nonzero {σ : Type} {n : ℕ} (f : Fin n → σ) :
    (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) ≠ 0 := by
  classical
  intro h
  have := congrArg (fun P : MvPolynomial σ ℤ => P.coeff 0) h
  simp [coeff_zero_X] at this

private theorem g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_monotone_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  refine (hG.1.iterate i) ?_
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right i m)).trans (g_dominates_identity_bounded_complexity_framework hG _)

private def eval_sum_or_single {F : Type} [Field F] {n : ℕ} (x : Fin n → F) (k : Option (Fin n)) : F :=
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

private theorem finite_place_value_nonneg {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : 0 ≤ height_bound_specialization.local_height_weight w := by
  have hn : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)

private theorem nonunit_places_finite_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (hz : ∀ k, eval_sum_or_single x k ≠ 0) : {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}.Finite := by
  refine (Set.finite_iUnion fun k => Set.finite_coe_iff.mp (FinitePlace.hasFiniteMulSupport (hz k))).subset ?_
  rintro w (h | ⟨i, h⟩)
  · exact Set.mem_iUnion.2 ⟨none, h⟩
  · exact Set.mem_iUnion.2 ⟨some i, h⟩

private theorem log_height_decomposition_bound_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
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

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : main_estimates_and_descent e H) (he : e ≤ e') :
    main_estimates_and_descent e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem lift_gives_bound_at_squared {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G ((g + 2) ^ 2) ≤ G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hL.1.2 g)
  calc G ((g + 2) ^ 2) ≤ G^[2] g := hL.1.1 h1
    _ ≤ G^[99] g := iterate_monotone_height_bounds_transfer hL.1 (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem log_height_one_le_cons_ackermann_bound_and_interpolation {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) (i : Fin n) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
  have h : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
    funext j
    fin_cases j <;> simp
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _


private theorem lift_growth_inequality_parametrized_height_bounds_3 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 4 * G ((g + 2) ^ 2) ≤ G' g := by
  have hG := hL.1
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : G ((g + 2) ^ 2) ≤ G (G g) := hG.1 h1
  have h4 : ∀ c, 4 * c ≤ G c := fun c =>
    le_trans (by nlinarith) ((Nat.pow_le_pow_right (by omega) (by omega) : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2)).trans
      (hG.2 c))
  calc 4 * G ((g + 2) ^ 2) ≤ G (G (G g)) := (Nat.mul_le_mul_left 4 h2).trans (h4 _)
    _ = G^[3] g := rfl
    _ ≤ G^[99] g := iterate_monotone_height_bounds_transfer hG (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem lift_log_inequality (hT : properties_algebraic_number_theory_minkowski) {G G' : ℕ → ℕ} (hL : Lift G G') {g n : ℕ}
    (hn : n ≤ g) (F : Type) [Field F] [NumberField F] :
    2 * Real.log (n + 1) + 2 * height_error_bound (G ((g + 2) ^ 2)) F ≤ height_error_bound (G' g) F := by
  obtain ⟨-, hmono, homogeneous_component_id, -, hmul⟩ := hT F
  set c := G ((g + 2) ^ 2)
  have alg_elem_in_bot_over_alg_closed : g + 1 ≤ c :=
    le_trans (by nlinarith) (g_dominates_identity_bounded_complexity_framework hL.1 ((g + 2) ^ 2))
  have nonvanishing_log_representation : Real.log (n + 1) ≤ c := by
    have h1 : Real.log (n + 1) ≤ n + 1 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h2 : ((n : ℝ) + 1) ≤ c := by exact_mod_cast (Nat.succ_le_succ hn).trans alg_elem_in_bot_over_alg_closed
    linarith
  have hc : (c : ℝ) ≤ height_error_bound c F := homogeneous_component_id c
  have h4 := hmul c 4
  have hm := hmono (4 * c) (G' g) (lift_growth_inequality_parametrized_height_bounds_3 hL g)
  push_cast at h4
  linarith

theorem main_result_53 : implication_chain_step_7 := by
  intro hT G G' hL hQ g n hn F _ _ x
  have hG := hL.1
  have h_g_dominates : g + 2 ≤ G' g := by
    have h1 : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans (hG.2 g)
    exact h1.trans ((iterate_monotone_height_bounds_transfer hG (by norm_num : 1 ≤ 99) g).trans (hL.2 g))
  by_cases hz : ∃ k, eval_sum_or_single x k = 0
  · left
    obtain ⟨k, hk⟩ := hz
    cases k with
    | none =>
      refine ⟨1 + ∑ i, X i, mvpoly_linear_nonzero id, sum_of_variables_height_bound (by omega) id, ?_⟩
      simpa [eval_sum_or_single] using hk
    | some i =>
      exact ⟨X i, X_ne_zero i, mvpoly_variable_satisfies (by omega) i, by simpa [eval_sum_or_single] using hk⟩
  push Not at hz
  have hQ' := hQ ((g + 2) ^ 2) (Fin n) Empty (Option (Fin n)) (fun e => e.elim)
    (fun k => k.elim (1 + ∑ i, X (Sum.inl i)) fun i => X (Sum.inl i)) (fun _ => 1)
    (by simp; nlinarith) (fun e => e.elim)
    (fun k => by
      cases k with
      | none => exact ⟨sum_of_variables_height_bound (by nlinarith) _, one_has_property _⟩
      | some i => exact ⟨mvpoly_variable_satisfies (by nlinarith) _, one_has_property _⟩)
    F (Sum.elim x fun e => e.elim) (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun e => e.elim)
    (eval_sum_or_single x) kronecker_delta_shifted
    ⟨fun e => e.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => rfl, fun s e => e.elim⟩
    (fun k => by cases k <;> simp [eval_sum_or_single])
    (fun s k => by
      cases k with
      | none => simp [kronecker_delta_shifted, Fintype.sum_sum_type, pderiv_X, Pi.single_apply, Finset.filter_eq']
      | some i => simp [kronecker_delta_shifted, pderiv_X, Pi.single_apply])
  rcases hQ' with hE | cubic_diophantine_bound_for_helper_fn
  · left
    obtain ⟨H, h_alg_indep_apply, h_second_component_11, h_remaining_11⟩ := hE
    exact ⟨H, h_alg_indep_apply, integrality_degree_monotone_polynomial_homogenization_lift h_second_component_11 (lift_gives_bound_at_squared hL g), h_remaining_11⟩
  right
  obtain ⟨a, b, ha, hb, ideal_restriction_norm_bound⟩ := log_height_decomposition_bound_ackermann_bound_and_interpolation x hz
  have bound_monotone_exponent := cubic_diophantine_bound_for_helper_fn a b ha hb
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at bound_monotone_exponent
  set Y := logHeight (Fin.cons 1 x : Fin (n + 1) → F)
  set N := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), height_bound_specialization.local_height_weight w
  set d := finrank ℚ F
  set T₀ := height_error_bound (G ((g + 2) ^ 2)) F
  set T := height_error_bound (G' g) F
  have hY : 0 ≤ Y := logHeight_nonneg _
  have hN : 0 ≤ N := finsum_nonneg fun w => finsum_nonneg fun _ => finite_place_value_nonneg w
  have hS1 : ∑ i, logHeight₁ (x i) ≤ n * Y := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => log_height_one_le_cons_ackermann_bound_and_interpolation x i
  have hc := log_height_cons_bound_ackermann_bound_and_interpolation x
  set α : ℝ := 1 / ((((g + 2) ^ 2 : ℕ) : ℝ) + 1) with h_alpha_def
  have hα0 : 0 ≤ α := by positivity
  have alpha_n_bound : α * n ≤ 1 / (g + 2) := by
    have hng : (n : ℝ) * (g + 2) ≤ (((g + 2) ^ 2 : ℕ) : ℝ) + 1 := by
      have : n * (g + 2) ≤ (g + 2) ^ 2 + 1 := by nlinarith
      exact_mod_cast this
    rw [h_alpha_def, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have alpha_s_le : α * ∑ i, logHeight₁ (x i) ≤ 1 / (g + 2) * Y :=
    (mul_le_mul_of_nonneg_left hS1 hα0).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right alpha_n_bound hY)
  have h_log_nonneg_16 : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hT₀ : 0 ≤ T₀ := (Nat.cast_nonneg _).trans ((hT F).2.2.1 _)
  set K : ℝ := d * Real.log (n + 1) + d * T₀ with h_k_def_2
  have hK0 : 0 ≤ K := by positivity
  have y_upper_bound : Y - 1 / (g + 2) * Y ≤ N + K := by
    have := hc
    linarith
  have h_bound_plus_kappa : Y ≤ (1 + 1 / (g + 1 : ℝ)) * (N + K) := by
    have fiber_product_construction : Y = (1 + 1 / (g + 1 : ℝ)) * (Y - 1 / (g + 2) * Y) := by
      field_simp
      ring
    rw [fiber_product_construction]
    exact mul_le_mul_of_nonneg_left y_upper_bound (by positivity)
  have hB := lift_log_inequality hT hL hn F
  have h2 : (1 + 1 / (g + 1 : ℝ)) * K ≤ d * T := by
    have hg1 : 1 / (g + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    calc (1 + 1 / (g + 1 : ℝ)) * K ≤ 2 * K := mul_le_mul_of_nonneg_right (by linarith) hK0
      _ = d * (2 * Real.log (n + 1) + 2 * T₀) := by rw [h_k_def_2]; ring
      _ ≤ d * T := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg d)
  nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
