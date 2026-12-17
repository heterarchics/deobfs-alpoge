import Proofs.orbit_proportionality_height_bounds
import Mathlib.Combinatorics.Nullstellensatz
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.C.trivial_iteration_bounds
open MvPolynomial Matrix Height
open E291425 (dual_algebraic_closure_Q complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation number_field_data norm_compatible_with_embedding)
open Fintype (card)
open height_chain_conjectures (number_field_degree_positive)
variable {ι κ : Type} [Fintype ι] [Fintype κ] {H : ℝ} {k m n e : ℕ} {a b : dual_algebraic_closure_Q} {A : exponential_map_posdef 2} {y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2}

theorem lift (x : ι → dual_algebraic_closure_Q) : ∃ (K : number_field_data) (y : ι → K.F), x = fun i => (y i : dual_algebraic_closure_Q) := ⟨.gen x, fun i => ⟨_, number_field_data.mem_3 x i⟩, rfl⟩
theorem pair_lifts_to_number_field (a b : dual_algebraic_closure_Q) : ∃ (K : number_field_data) (x y : K.F), a = x ∧ b = y :=
  ⟨.gen ![a, b], ⟨_, number_field_data.mem_3 _ 0⟩, ⟨_, number_field_data.mem_3 _ 1⟩, rfl, rfl⟩
theorem pair_height (K : number_field_data) (x : K.F) : weighted_sum_sieve_parameters_and_approximation ![1, (x : dual_algebraic_closure_Q)] = logHeight₁ x / Module.finrank ℚ K.F := by
  rw [show ![1, (x : dual_algebraic_closure_Q)] = fun i => ((![1, x] i : K.F) : dual_algebraic_closure_Q) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), norm_compatible_with_embedding,
    logHeight_swap, logHeight₁_eq_logHeight]
def S (H : ℝ) (n : ℕ) (a : dual_algebraic_closure_Q) : Prop := weighted_sum_sieve_parameters_and_approximation ![1, a] ≤ n * H
theorem S.mono (h : 1 ≤ H) (p : S H m a) (l : m ≤ n) : S H n a :=
  le_trans p (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (zero_le_one.trans h))
theorem S.mul (p : S H m a) (q : S H n b) : S H (m + n) (a * b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := pair_lifts_to_number_field a b
  have := div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (number_field_degree_positive K.F).le
  rw [add_div, ← pair_height, ← pair_height, ← pair_height] at this
  rw [S, Nat.cast_add, add_mul]
  exact this.trans (add_le_add p q)
theorem S.add (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a + b) := by
  obtain ⟨K, x, y, rfl, rfl⟩ := pair_lifts_to_number_field a b
  have := div_le_div_of_nonneg_right (logHeight₁_add_le x y) (number_field_degree_positive K.F).le
  rw [add_div, add_div, ← pair_height, ← pair_height, ← pair_height, NumberField.totalWeight_eq_finrank, mul_div_cancel_left₀ _ (number_field_degree_positive K.F).ne'] at this
  rw [S] at p q
  refine this.trans ?_
  push_cast
  linarith [Real.log_two_lt_d9]
theorem S.int_neg_primrec (p : S H m a) : S H m (-a) := by
  obtain ⟨K, x, -, rfl, -⟩ := pair_lifts_to_number_field a 0
  have := pair_height K (-x)
  rw [logHeight₁_neg, ← pair_height] at this
  exact this.trans_le p
theorem S.sub_2 (h : 1 ≤ H) (p : S H m a) (q : S H n b) : S H (m + n + 1) (a - b) := sub_eq_add_neg a b ▸ p.add h q.int_neg_primrec
theorem S.one_2 : S H 0 1 := (pair_height (.gen ![0]) 1).trans_le (by simp)
theorem S.zero_2 : S H 0 0 := (pair_height (.gen ![0]) 0).trans_le (by simp)
theorem S.pow (p : S H m a) (k : ℕ) : S H (k * m) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact .one_2
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul p
theorem S.padic_alg_cl_nat_cast (h : 1 ≤ H) (n : ℕ) : S H n n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .zero_2
  | succ n ih => rw [Nat.cast_succ]; exact ih.add h .one_2
theorem S.G_sum (h : 1 ≤ H) {τ : Type} {s : Finset τ} {x : τ → dual_algebraic_closure_Q} (p : ∀ i ∈ s, S H m (x i)) :
    S H (s.card * (m + 1)) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact S.zero_2.mono h (Nat.zero_le _)
  | cons i s z ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((p i (Finset.mem_cons_self _ _)).add h (ih fun j u => p j (Finset.mem_cons_of_mem u))).mono h (le_of_eq (by ring))
theorem S.product_powers (p : ∀ i, S H m (y i)) (α : Fin 3 → ℕ) : S H ((∑ i, α i) * m) (∏ i, y i ^ α i) := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three, add_mul, add_mul]
  exact (((p 0).pow _).mul ((p 1).pow _)).mul ((p 2).pow _)
theorem support_function_set (d : A.totalDegree ≤ e) : A.support.card ≤ (e + 1) ^ 3 :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (e + 1)) (fun α i => α i)
    (fun _ z => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((monomial_le_degreeOf i z).trans ((degreeOf_le_totalDegree _ _).trans d)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
theorem monomial_degree_bound_smooth_height_number_field_lifts {α} (z : α ∈ A.support) : ∑ i, α i ≤ A.totalDegree :=
  (Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans_le (le_totalDegree z)
theorem S.ev (h : 1 ≤ H) (d : A.totalDegree ≤ e) (c : ∀ α ∈ A.support, S H k (A.coeff α)) (p : ∀ i, S H m (y i)) :
    S H ((e + 1) ^ 3 * (k + e * m + 1)) (eval y A) := by
  rw [eval_eq']
  exact (S.G_sum h fun α z => ((c α z).mul (S.product_powers p α)).mono h
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((monomial_degree_bound_smooth_height_number_field_lifts z).trans d)) _)).mono h (Nat.mul_le_mul_right _ (support_function_set d))
theorem to_int_finsupp {x : ι → dual_algebraic_closure_Q} (p : ∀ i, S H m (x i)) : weighted_sum_sieve_parameters_and_approximation x ≤ card ι * (m * H) := by
  classical
  obtain ⟨K, y, rfl⟩ := lift x
  have u : logHeight y ≤ ∑ s, logHeight ![1, y s] := by
    rw [← logHeight_fun_prod_eq (K := K.F) (α := ι) (ι := fun _ => Fin 2) (x := fun s => ![1, y s]) fun _ e =>
      one_ne_zero (congrFun e 0)]
    refine le_of_eq_of_le (congrArg _ (funext fun k => ?_)) (logHeight_comp_le (fun k => Pi.single k 1) _)
    rw [Function.comp_apply, Finset.prod_eq_single k (fun s _ z => by simp [z]) (by simp)]
    simp
  rw [norm_compatible_with_embedding]
  refine (div_le_div_of_nonneg_right u (number_field_degree_positive _).le).trans ?_
  rw [Finset.sum_div, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, ← pair_height]
  exact p s
theorem sub_2 (x : ι → dual_algebraic_closure_Q) (f : κ → ι) : weighted_sum_sieve_parameters_and_approximation (x ∘ f) ≤ weighted_sum_sieve_parameters_and_approximation x := by
  obtain ⟨K, y, rfl⟩ := lift x
  exact ((norm_compatible_with_embedding K (y ∘ f)).trans_le (div_le_div_of_nonneg_right (logHeight_comp_le f y) (number_field_degree_positive _).le)).trans_eq (norm_compatible_with_embedding K y).symm
theorem null_space_smooth_solution (R : ι → κ → dual_algebraic_closure_Q) {J : ℝ} (eisenstein_lambert_series : 0 ≤ J) (r : ∀ i, weighted_sum_sieve_parameters_and_approximation (R i) ≤ J) {v : κ → dual_algebraic_closure_Q} {o : κ} (n : v o ≠ 0)
    (z : ∀ i, R i ⬝ᵥ v = 0) : ∃ w : κ → dual_algebraic_closure_Q, w o ≠ 0 ∧ (∀ i, R i ⬝ᵥ w = 0) ∧ weighted_sum_sieve_parameters_and_approximation w ≤ card κ * J + card κ ^ 2 := by
  obtain ⟨K, R, v, rfl, rfl⟩ : ∃ (K : number_field_data) (R' : ι → κ → K.F) (v' : κ → K.F),
      (R = fun i k => (R' i k : dual_algebraic_closure_Q)) ∧ v = fun k => (v' k : dual_algebraic_closure_Q) :=
    ⟨.gen (Sum.elim (fun a : ι × κ => R a.1 a.2) v), fun i k => ⟨_, number_field_data.mem_3 _ (.inl (i, k))⟩,
      fun k => ⟨_, number_field_data.mem_3 _ (.inr k)⟩, rfl, rfl⟩
  have c : ∀ i (w : κ → K.F), ((fun k => (R i k : dual_algebraic_closure_Q)) ⬝ᵥ fun k => (w k : dual_algebraic_closure_Q)) = (R i ⬝ᵥ w : K.F) := fun i w =>
    ((algebraMap K.F dual_algebraic_closure_Q).map_dotProduct _ _).symm
  obtain ⟨w, a, b, d⟩ := height_chain_conjectures.small R eisenstein_lambert_series (fun i => (norm_compatible_with_embedding K _).symm.trans_le (r i)) (.proj o : (κ → K.F) →ₗ[K.F] K.F)
    ⟨v, fun e => n (congrArg Subtype.val e), fun i => Subtype.ext ((c i v).symm.trans (z i))⟩
  exact ⟨_, fun e => a (Subtype.ext e), fun i => (c i w).trans (congrArg _ (b i)), (norm_compatible_with_embedding K w).trans_le d⟩
theorem exists_homogeneous_auxiliary_bound (h : 1 ≤ H) (A : κ → exponential_map_posdef 2) (d : ∀ s, (A s).totalDegree ≤ e)
    (p : ∀ y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2, (∀ i, S H e (y i)) → ∀ s, S H m (eval y (A s))) {v : κ → dual_algebraic_closure_Q} {o : κ} (n : v o ≠ 0)
    (z : ∑ s, v s • A s = 0) : ∃ w : κ → dual_algebraic_closure_Q, w o ≠ 0 ∧ ∑ s, w s • A s = 0 ∧ weighted_sum_sieve_parameters_and_approximation w ≤ (card κ ^ 2 * (m + 1) : ℕ) * H := by
  classical
  have c : ∀ (y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2) (w : κ → dual_algebraic_closure_Q), (fun s => eval y (A s)) ⬝ᵥ w = eval y (∑ s, w s • A s) := fun y w => by
    simp [dotProduct, smul_eval, mul_comm]
  obtain ⟨w, a, b, u⟩ := null_space_smooth_solution (fun (y : Fin 3 → Fin (e + 1)) s => eval (fun i => ((y i : ℕ) : dual_algebraic_closure_Q)) (A s))
    (J := card κ * (m * H)) (by positivity) (fun y => to_int_finsupp (p _ fun i => (S.padic_alg_cl_nat_cast h _).mono h (y i).is_le)) n fun y => by rw [c, z, map_zero]
  refine ⟨w, a, eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (e + 1)).image Nat.cast) (fun i => ?_) fun x hx => ?_,
    u.trans ?_⟩
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans
      (totalDegree_finsetSum_le fun s _ => (totalDegree_smul_le _ _).trans (d s)))
  · choose y parameter_y_at_least_one y2 using fun i => Finset.mem_image.1 (hx i)
    rw [← c, ← show (fun i => (y i : dual_algebraic_closure_Q)) = x from funext y2]
    exact b fun i => ⟨y i, Finset.mem_range.1 (parameter_y_at_least_one i)⟩
  · push_cast
    linarith [mul_nonneg (sq_nonneg (card κ : ℝ)) (sub_nonneg.2 h)]
theorem mapped_sub (h : 1 ≤ H) (g : monomial_map_structure 2) (G : complex_structure_matrix A) (hk : 2 * A.totalDegree * g.d ≤ k) (he : g.d * (2 * k) = e)
    (p : ∀ y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2, (∀ i, S H e (y i)) → S H m (eval y A) ∧ ∀ i, S H m (g.primrec_fst_of_tuple y i)) : ∃ V, irreducible_bounded_degree (2 * k) V ∧
      poly_norm V ≤ (((k + 1) * (k + 1) + (e + 1) ^ 3) ^ 2 * (2 * k * m + (m + e * e) + 1) : ℕ) * H ∧ A ∣ g.pull V := by
  classical
  obtain ⟨ν, nu_nonzero_parabolic, h_intro_assumption_6⟩ : ∃ ν : Fin (k + 1) × Fin (k + 1) → Fin 3 →₀ ℕ, ν.Injective ∧ ∀ u, ∑ i, ν u i = 2 * k :=
    ⟨fun u => Finsupp.equivFunOnFinite.symm ![u.1, u.2, 2 * k - u.1 - u.2],
      fun u u' z => Prod.ext (Fin.ext (DFunLike.congr_fun z 0)) (Fin.ext (DFunLike.congr_fun z 1)), fun u => by
        have := u.1.2
        have := u.2.2
        rw [Fin.sum_univ_three]
        show (u.1 + u.2 + (2 * k - u.1 - u.2) : ℕ) = _
        omega⟩
  have hm : ∀ u, (monomial (ν u) (1 : dual_algebraic_closure_Q)).IsHomogeneous (2 * k) := fun u =>
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (h_intro_assumption_6 u))
  have cf : ∀ (c : _ → dual_algebraic_closure_Q) u, (∑ u, c u • monomial (ν u) (1 : dual_algebraic_closure_Q)).coeff (ν u) = c u := fun c u => by
    simp [coeff_sum, coeff_monomial, nu_nonzero_parabolic.eq_iff]
  have G_composition := fun (c : _ → dual_algebraic_closure_Q) u (n : c u ≠ 0) => complex_structure_matrix.is_nonzero_homogeneous_intro (A := ∑ u, c u • monomial (ν u) (1 : dual_algebraic_closure_Q))
    (.sum _ _ _ fun u _ => (homogeneousSubmodule _ dual_algebraic_closure_Q _).smul_mem _ (hm u)) fun z => n (by rw [← cf c u, z]; simp)
  have pl : ∀ c : _ → dual_algebraic_closure_Q, ∑ u, c u • g.pull (monomial (ν u) 1) = g.pull (∑ u, c u • monomial (ν u) 1) := fun c => by
    simp only [map_sum, map_smul]
  have ev : ∀ (y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2) α, eval y (monomial α 1) = ∏ i, y i ^ α i := fun y α => by
    rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  obtain ⟨c, c0, Q, q⟩ := E291425.linear_dependence_homogeneous_v2 G _ _ (fun u => g.pull_preserves_homogeneity (hm u)) (by
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_right k hk, Nat.mul_le_mul_left A.totalDegree g.d_pos])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 c0
  have F := g.pull_preserves_irreducibility_and_degree (G_composition c o ho).1
  rw [(G_composition c o ho).2, ← pl, q, he] at F
  have dq := (totalDegree_mul_of_isDomain G.1 (right_ne_zero_of_mul F.1.1)).symm.trans F.2
  obtain ⟨w, kronecker_delta_index, period_matrix_col0, period_matrix_col1⟩ := exists_homogeneous_auxiliary_bound h (Sum.elim (fun u => g.pull (monomial (ν u) 1)) fun α : Q.support => A * monomial α.1 1)
    (e := e) (m := 2 * k * m + (m + e * e)) (Sum.forall.2 ⟨fun u => he ▸ (g.pull_preserves_homogeneity (hm u)).totalDegree_le, fun α =>
      (totalDegree_mul _ _).trans ((Nat.add_le_add_left ((totalDegree_monomial_le _ _).trans (le_totalDegree α.2)) _).trans dq.le)⟩)
    (fun y s => Sum.forall.2 ⟨fun u => by
      rw [Sum.elim_inl, show eval y _ = eval (g.primrec_fst_of_tuple y) _ from g.pull_aeval_commute y _, ev]
      exact (S.product_powers (p y s).2 _).mono h (h_intro_assumption_6 u ▸ Nat.le_add_right _ _), fun α => by
      rw [Sum.elim_inr, map_mul, ev]
      exact ((p y s).1.mul (S.product_powers s _)).mono h ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ((monomial_degree_bound_smooth_height_number_field_lifts α.2).trans (by omega))) _).trans
        (Nat.le_add_left _ _))⟩)
    (v := Sum.elim c fun α => -Q.coeff α.1) (o := .inl o) ho (by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, q, neg_smul, ← mul_smul_comm, smul_monomial, smul_eq_mul, mul_one,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [Finset.sum_coe_sort Q.support fun α => monomial α (Q.coeff α), support_sum_monomial_coeff, mul_neg, add_neg_cancel])
  refine ⟨_, ⟨(G_composition (w ∘ .inl) o kronecker_delta_index).1, (G_composition _ o kronecker_delta_index).2.le⟩, le_trans ?_ (period_matrix_col1.trans ?_), ?_⟩
  · have : ∀ α : (∑ u, (w ∘ .inl) u • monomial (ν u) (1 : dual_algebraic_closure_Q)).support, ∃ u, ν u = α := fun α => by_contra fun z =>
      mem_support_iff.1 α.2 (by simp [coeff_sum, coeff_monomial, not_exists.1 z])
    choose u hu using this
    exact le_of_eq_of_le (congrArg weighted_sum_sieve_parameters_and_approximation (funext fun α => by rw [← hu α, cf]; rfl)) (sub_2 w (.inl ∘ u))
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have := support_function_set (A := Q) (e := e) (by omega)
    gcongr
  · rw [Fintype.sum_sum_type, add_eq_zero_iff_eq_neg] at period_matrix_col0
    rw [← pl]
    exact (dvd_neg.2 (Finset.dvd_sum fun α _ => by rw [smul_eq_C_mul]; exact (dvd_mul_right _ _).mul_left _)).trans period_matrix_col0.symm.dvd
variable {f : monomial_map_structure 2}
theorem iterate_system (s : cost_structure f H) (m0 : 0 < m) (p : ∀ i, S H m (y i)) (r : ℕ) :
    ∀ i, S H (((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m) (f.primrec_fst_of_tuple^[r] y i) := by
  induction r with
  | zero => rwa [pow_zero, one_mul]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, mul_assoc]
    have : 0 < ((f.d + 1) ^ 3 * (f.d + 2)) ^ r * m := by positivity
    exact fun i => (S.ev (k := 1) s.2.1 (f.hom i).totalDegree_le (fun α _ => (s.2.2.2 i α).trans_eq (by simp)) ih).mono s.2.1
      (Nat.mul_le_mul_left _ (by nlinarith))
theorem wronskian_2x2 (s : cost_structure f H) (p : ∀ i, S H m (y i)) : S H (18 * ((f.d + 1) ^ 3 * (f.d + 2 + f.d * m + 1)) + 5) (eval y f.to_matrix) := by
  have h := s.2.1
  have u : ∀ i j, S H _ (eval y (pderiv j (f.F i))) := fun i j =>
    have d := ((f.hom i).pderiv (i := j)).totalDegree_le.trans (Nat.sub_le _ _)
    S.ev (k := f.d + 2) h d (fun α z => by
      have := (monomial_le_degreeOf j z).trans ((degreeOf_le_totalDegree _ _).trans d)
      rw [coeff_pderiv]
      exact (S.mul (m := 1) ((s.2.2.2 i _).trans_eq (by simp)) ((S.padic_alg_cl_nat_cast h _).add h .one_2)).mono h (by omega)) p
  have t := fun i j k => ((u 0 i).mul (u 1 j)).mul (u 2 k)
  rw [E291425.homogeneous_injective_system.to_matrix, det_fin_three]
  simp only [map_add, map_sub, map_mul, of_apply]
  exact ((((((t 0 1 2).sub_2 h (t 0 2 1)).sub_2 h (t 1 0 2)).add h (t 1 2 0)).add h (t 2 0 1)).sub_2 h (t 2 1 0)).mono h (by omega)
theorem power_pullback_divisibility (s : cost_structure f H) {L r : ℕ} (l : r ≤ L) : ∃ V, irreducible_bounded_degree (T 5 (L + f.d)) V ∧ poly_norm V ≤ (T 32 (L + f.d) : ℕ) * H ∧
    f.to_matrix ∣ (f.pow r).pull V := by
  have J := complex_structure_matrix.is_nonzero_homogeneous_intro f.jacobian_is_homogeneous f.nonzero_charzero
  have d0 := f.d_pos
  obtain ⟨V, a, b, c⟩ := mapped_sub s.2.1 (f.pow r) J.1 (k := 6 * f.d * f.d ^ r) (by
    rw [J.2, f.pow_degree]; exact Nat.mul_le_mul_right _ (by omega)) (congrArg (· * _) (f.pow_degree r)) fun y p =>
      ⟨(wronskian_2x2 s p).mono s.2.1 (Nat.le_add_right _ _), fun i => by
        rw [f.pow_eval_iterate]; exact (iterate_system s (by positivity) p r i).mono s.2.1 (Nat.le_add_left _ _)⟩
  have hr : r ≤ T 0 (L + f.d) := T_lower_bound_via_x 0
  have hd : f.d ≤ T 0 (L + f.d) := T_lower_bound_via_x 0
  refine ⟨V, ⟨a.1, a.2.trans (T_inequality_via_sum_indices 5 0 ?_)⟩,
    b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (T_inequality_via_sum_indices 30 0 ?_)) (zero_le_one.trans s.2.1)), c⟩
  all_goals
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul | apply Le.pow

end hilbert_function_degree_bounds.C.trivial_iteration_bounds
