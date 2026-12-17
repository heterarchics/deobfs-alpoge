import Proofs.pair_matrix_linear_map

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

structure e7_structure (H : Submodule ℝ (Matrix n n ℝ)) (N : ℝ) (e : Matrix (n × n) (n × n) ℝ) : Prop where
  mem : ∀ x, cauchy_approximation e x ∈ H
  id : ∀ x ∈ H, cauchy_approximation e x = N • x
  sym : ∀ x y, (cauchy_approximation e x * y).trace = (x * cauchy_approximation e y).trace

theorem quadratic_bound_implies_linear_rational_to_real_matrix_lie_algebra {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) : a ≤ c := by
  rcases ha.lt_or_eq with h0 | h0
  · exact le_of_mul_le_mul_right (by rwa [← sq]) h0
  · rwa [← h0]

variable {st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ} {b : n × n → Matrix n n ℝ}

theorem structure_involution_properties.proj (I : structure_involution_properties st b) {H : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} {e : Matrix (n × n) (n × n) ℝ}
    (he : e7_structure H N e) (hst : ∀ x ∈ H, st x ∈ H) (x : Matrix n n ℝ) :
    (cauchy_approximation e x * st (cauchy_approximation e x)).trace ≤ N ^ 2 * (x * st x).trace := by
  refine quadratic_bound_implies_linear_rational_to_real_matrix_lie_algebra (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
  have h1 : (cauchy_approximation e x * st (cauchy_approximation e x)).trace = N * (x * st (cauchy_approximation e x)).trace := by
    rw [he.sym, he.id _ (hst _ (he.mem x)), Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  conv_lhs => rw [h1]
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (I.cs _ _) (sq_nonneg _)

theorem structure_involution_properties.commutator_x (I : structure_involution_properties st b) (a x : Matrix n n ℝ) :
    ((a * x - x * a) * st (a * x - x * a)).trace ≤ 4 * (a * st a).trace * (x * st x).trace := by
  have h1 := I.sub a x
  have h2 := I.sub x a
  have h3 := I.nn (a * x + x * a)
  generalize a * x = u at *
  generalize x * a = w at *
  simp only [map_sub, map_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add] at *
  linarith

theorem structure_involution_properties.theta_proportionality (a c : ℝ) (x y : Matrix n n ℝ) :
    ((a • x - c • y) * st (a • x - c • y)).trace + ((c • x + a • y) * st (c • x + a • y)).trace =
      (a ^ 2 + c ^ 2) * ((x * st x).trace + (y * st y).trace) := by
  simp only [map_sub, map_add, map_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem structure_involution_properties.ad_trace_squared_bound (I : structure_involution_properties st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : e7_structure M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (x y : Matrix n n ℝ) :
    (ad x * ad y * p).trace ^ 2 ≤
      (4 * Fintype.card (n × n)) ^ 2 * ((x * st x).trace * (y * st y).trace) := by
  rw [I.tr]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h : ∀ q : n × n, (cauchy_approximation (ad x * ad y * p) (b q) * st (b q)).trace ^ 2 ≤
      16 * ((x * st x).trace * (y * st y).trace) := by
    intro q
    refine (I.cs _ _).trans ?_
    rw [I.one, mul_one, pair_matrix_linear_map_mul, pair_matrix_linear_map_mul, ad_apply_2, ad_apply_2]
    have h1 := I.proj hp hst (b q)
    rw [I.one] at h1
    have h2 := I.commutator_x y (cauchy_approximation p (b q))
    have h3 := I.nn x
    have h4 := I.nn y
    refine (I.commutator_x _ _).trans ?_
    have h5 : ((y * cauchy_approximation p (b q) - cauchy_approximation p (b q) * y) * st (y * cauchy_approximation p (b q) - cauchy_approximation p (b q) * y)).trace ≤
      4 * (y * st y).trace := h2.trans (by nlinarith)
    nlinarith
  have h' := Finset.sum_le_card_nsmul Finset.univ _ _ fun q _ => h q
  rw [nsmul_eq_mul, Finset.card_univ] at h'
  rw [Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

theorem structure_involution_properties.ad_trace_vanishing_implies_zero (I : structure_involution_properties st b) {M : Submodule ℝ (Matrix n n ℝ)} {p : Matrix (n × n) (n × n) ℝ}
    (hp : e7_structure M 1 p) (hst : ∀ x ∈ M, st x ∈ M) (commutator_in_r : ∀ a ∈ M, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_trace_hyp : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (x : Matrix n n ℝ) (hx : x ∈ M) (h : (ad x * ad (st x) * p).trace = 0) : x = 0 := by
  have h1 : ∀ y, (cauchy_approximation (ad x * ad (st x) * p) y * st y).trace =
      (cauchy_approximation (ad (st x) * p) y * st (cauchy_approximation (ad (st x) * p) y)).trace := by
    intro y
    rw [pair_matrix_linear_map_mul, pair_matrix_linear_map_mul, pair_matrix_linear_map_mul, ad_apply_2, ad_apply_2]
    have hz := hp.mem y
    have hw := commutator_in_r x hx _ (commutator_in_r _ (hst x hx) _ hz)
    have e1 : ∀ w ∈ M, (w * st y).trace = (w * st (cauchy_approximation p y)).trace := by
      intro w hw
      rw [I.sym w y, I.sym w (cauchy_approximation p y), hp.sym, hp.id _ (hst w hw), one_smul]
    rw [e1 _ hw]
    generalize cauchy_approximation p y = z
    rw [map_sub, I.mul, I.mul, I.inv]
    generalize st x * z - z * st x = u
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm x (u * st z), Matrix.mul_assoc]
  rw [I.tr] at h
  simp only [h1] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => I.nn _] at h
  have h2 : ad (st x) * p = 0 := I.span _ fun q => I.injectivity_outside_I _ (h q (Finset.mem_univ _))
  refine I.injectivity_outside_I x ?_
  rw [Matrix.trace_mul_comm]
  refine h_trace_hyp _ (fun z hz z' _ => ?_) x hx
  have h3 : st x * z - z * st x = 0 := by
    have := vec_mat_zero z
    rwa [← h2, pair_matrix_linear_map_mul, hp.id z hz, one_smul, ad_apply_2] at this
  rw [← trace_commutator_rearrange, h3, Matrix.zero_mul, Matrix.trace_zero]

theorem structure_involution_properties.index_type_constructor (I : structure_involution_properties st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N : ℝ} (hN : N ≠ 0)
    {e p T : Matrix (n × n) (n × n) ℝ} (he : e7_structure H N e) (hp : e7_structure M 1 p)
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (commutator_in_r : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_trace_hyp : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0)
    (hT : ∀ r q, T r q = (ad (cauchy_approximation e (single q.1 q.2 1)) * ad (cauchy_approximation e (single r.2 r.1 1)) * p).trace) :
    (∀ x, cauchy_approximation T x ∈ M) ∧ (∀ x, cauchy_approximation T (x - cauchy_approximation p x) = 0) ∧ (∀ x ∈ M, cauchy_approximation T x = 0 → x = 0) ∧
      ∀ x, (cauchy_approximation T x * st (cauchy_approximation T x)).trace ≤ (4 * Fintype.card (n × n) * N ^ 2) ^ 2 * (x * st x).trace := by
  have hK : ∀ x y, (cauchy_approximation T x * y).trace = (ad (cauchy_approximation e x) * ad (cauchy_approximation e y) * p).trace :=
    trace_bilinear_form_identity (LinearMap.mk₂ ℝ (fun x y => (ad (cauchy_approximation e x) * ad (cauchy_approximation e y) * p).trace)
      (fun _ _ _ => by simp only [map_add, ad_additive_adjoint_structure_constants, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul, Matrix.trace_smul])
      (fun _ _ _ => by simp only [map_add, ad_additive_adjoint_structure_constants, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add])
      (fun _ _ _ => by simp only [map_smul, ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]))
      T hT
  have hc : ∀ x, ∀ z ∈ M, cauchy_approximation e (x - cauchy_approximation p x) * z - z * cauchy_approximation e (x - cauchy_approximation p x) = 0 := by
    intro x z hz
    refine I.injectivity_outside_I _ ?_
    have h1 := commutator_in_r _ (hle hz) _ (hM _ (commutator_in_r _ (he.mem (x - cauchy_approximation p x)) z hz))
    rw [trace_commutator_rearrange, he.sym, he.id _ (hle h1), Matrix.mul_smul, Matrix.trace_smul, Matrix.sub_mul x,
      Matrix.trace_sub, hp.sym, hp.id _ h1, one_smul, sub_self, smul_zero]
  have h1 : ∀ x, cauchy_approximation T x ∈ M := by
    intro x
    have h2 : cauchy_approximation T x - cauchy_approximation p (cauchy_approximation T x) = 0 := by
      refine I.injectivity_outside_I _ ?_
      generalize st (cauchy_approximation T x - cauchy_approximation p (cauchy_approximation T x)) = y
      have h3 : ad (cauchy_approximation e (y - cauchy_approximation p y)) * p = 0 := vec_mat_injective fun Y => by
        rw [pair_matrix_linear_map_mul, ad_apply_2, vec_mat_zero, hc _ _ (hp.mem Y)]
      rw [Matrix.sub_mul, Matrix.trace_sub, hp.sym, ← Matrix.trace_sub, ← Matrix.mul_sub, hK, Matrix.mul_assoc,
        h3, Matrix.mul_zero, Matrix.trace_zero]
    rw [sub_eq_zero.1 h2]
    exact hp.mem _
  refine ⟨h1, fun x => ?_, fun x hx h => ?_, fun x => ?_⟩
  · refine I.injectivity_outside_I _ ?_
    generalize st (cauchy_approximation T (x - cauchy_approximation p x)) = y
    have h3 : ad (cauchy_approximation e (x - cauchy_approximation p x)) * ad (cauchy_approximation e y) * p = 0 := vec_mat_injective fun Y => by
      rw [pair_matrix_linear_map_mul, pair_matrix_linear_map_mul, ad_apply_2, ad_apply_2, vec_mat_zero, hc _ _ (commutator_in_r _ (he.mem y) _ (hp.mem Y))]
    rw [hK, h3, Matrix.trace_zero]
  · refine I.ad_trace_vanishing_implies_zero hp hM (fun a ha => commutator_in_r a (hle ha)) h_trace_hyp x hx ?_
    have h2 := hK x (st x)
    rw [h, Matrix.zero_mul, Matrix.trace_zero, he.id x (hle hx), he.id _ (hle (hM x hx)), ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hN)).resolve_left hN
  · refine quadratic_bound_implies_linear_rational_to_real_matrix_lie_algebra (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _)) ?_
    conv_lhs => rw [hK]
    refine (I.ad_trace_squared_bound hp hM _ _).trans ?_
    have h2 := I.proj he hH x
    have h3 := I.proj he hH (st (cauchy_approximation T x))
    rw [I.inv, Matrix.trace_mul_comm (st (cauchy_approximation T x))] at h3
    have h4 := mul_le_mul h2 h3 (I.nn _) (mul_nonneg (sq_nonneg _) (I.nn _))
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring

theorem structure_involution_properties.den (I : structure_involution_properties st b) {H M : Submodule ℝ (Matrix n n ℝ)} {N N₀ : ℕ} (hN : 0 < N)
    {v v₀ : Matrix (n × n) (n × n) ℤ} (he : e7_structure H N (v.map (Int.castRingHom ℝ)))
    (hp : e7_structure M 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)))
    (hH : ∀ x ∈ H, st x ∈ H) (hM : ∀ x ∈ M, st x ∈ M) (hle : M ≤ H)
    (commutator_in_r : ∀ a ∈ H, ∀ z ∈ M, a * z - z * a ∈ M)
    (h_trace_hyp : ∀ y : Matrix n n ℝ, (∀ z ∈ M, ∀ z' ∈ M, (y * (z * z' - z' * z)).trace = 0) →
      ∀ w ∈ M, (y * w).trace = 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (2 * ((4 * Fintype.card (n × n) + 1) * N ^ 2)) ^ Fintype.card (n × n) ∧
      ∀ A : Matrix n n ℤ, ∃ B : Matrix n n ℤ, B.map (Int.castRingHom ℝ) ∈ M ∧ ∀ z ∈ M,
        (((D : ℝ) • A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ)) * z).trace = 0 := by
  set f := Int.castRingHom ℝ with hf
  set p := (N₀ : ℝ)⁻¹ • v₀.map f with hpd
  set e := v.map f with hed
  have hs : ∀ i j : n, (single i j (1 : ℤ)).map f = single i j (1 : ℝ) := fun i j => by
    rw [Matrix.map_single, map_one]
  have hint : ∀ r q : n × n, ∃ y : ℤ,
      (y : ℝ) = (ad (cauchy_approximation e (single q.1 q.2 1)) * ad (cauchy_approximation e (single r.2 r.1 1)) * p).trace := by
    intro r q
    have hS : (ad (cauchy_approximation v (single q.1 q.2 1)) * ad (cauchy_approximation v (single r.2 r.1 1))).map f =
        ad (cauchy_approximation e (single q.1 q.2 1)) * ad (cauchy_approximation e (single r.2 r.1 1)) := by
      rw [Matrix.map_mul, map_ad_map, map_ad_map, vec_mat_map_ring_hom, vec_mat_map_ring_hom, hs, hs]
    rw [← hS]
    refine integer_trace_rational _ p (((ad (cauchy_approximation v (single q.1 q.2 1)) * ad (cauchy_approximation v (single r.2 r.1 1)) * v₀).trace : ℤ) / N₀)
      ?_ ?_
    · change p * (Matrix.map _ f * p) = Matrix.map _ f * p
      rw [hS]
      refine vec_mat_injective fun Y => ?_
      rw [pair_matrix_linear_map_mul, hp.id, one_smul]
      rw [pair_matrix_linear_map_mul, pair_matrix_linear_map_mul, ad_apply_2, ad_apply_2]
      exact commutator_in_r _ (he.mem _) _ (commutator_in_r _ (he.mem _) _ (hp.mem Y))
    · change (Matrix.map _ f * p).trace = _
      rw [hpd, Matrix.mul_smul, ← Matrix.map_mul, Matrix.trace_smul, ← AddMonoidHom.map_trace f]
      simp [hf, div_eq_inv_mul]
  choose T hT using hint
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := I.index_type_constructor (T := (Matrix.of T).map f) (by linarith) he hp hH hM hle commutator_in_r h_trace_hyp hT
  set T' := (Matrix.of T).map f with hT'
  have hm : (0 : ℝ) ≤ Fintype.card (n × n) := Nat.cast_nonneg _
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN'
  obtain ⟨D, k, U, hD, h_obtain_mid, hc, hk⟩ := integer_matrix_annihilating_polynomial (Matrix.of T) ((4 * Fintype.card (n × n) + 1) * (N : ℝ) ^ 2)
    (by nlinarith) fun z hz => by
      refine le_trans (inner_product_matrix_eigenvalue_bound T' (fun x => (pair_well_formed x * st (pair_well_formed x)).trace) (4 * Fintype.card (n × n) * (N : ℝ) ^ 2)
        (by positivity) (fun x => I.nn _) (fun x hx => ?_) (fun a c x y => structure_involution_properties.theta_proportionality a c (pair_well_formed x) (pair_well_formed y))
        (fun x => opaque_implication_3 (pair_well_formed x)) z hz) (by nlinarith)
      ext q
      exact congrFun (congrFun (I.injectivity_outside_I _ hx) q.1) q.2
  refine ⟨D, hD, by exact_mod_cast h_obtain_mid, fun A => ⟨cauchy_approximation (Matrix.of T * U) A, ?_, fun z hz => ?_⟩⟩
  · rw [vec_mat_map_ring_hom, Matrix.map_mul, pair_matrix_linear_map_mul]
    exact t1 _
  · have hinj : ∀ j : ℕ, ∀ x ∈ M, cauchy_approximation (T' ^ j) x = 0 → x = 0 := by
      intro j
      induction j with
      | zero => intro x _ h; rwa [pow_zero, pair_matrix_linear_map_one] at h
      | succ j ih => intro x hx h; rw [pow_succ, pair_matrix_linear_map_mul] at h; exact sum_bounded_by_next_growth x hx (ih _ (t1 x) h)
    have hc' : T' * U.map f = U.map f * T' := by rw [hT', ← Matrix.map_mul, hc, Matrix.map_mul]
    have hk' : T' ^ k * ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) = 0 := by
      have := congrArg f.mapMatrix hk
      rw [map_mul, map_pow, map_sub, map_mul, map_zsmul, map_one, map_zero, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℝ] at this
      exact this
    rw [vec_mat_map_ring_hom, Matrix.map_mul]
    generalize A.map f = x
    have h1 : cauchy_approximation ((D : ℝ) • (1 : Matrix (n × n) (n × n) ℝ) - T' * U.map f) (cauchy_approximation p x) = 0 := by
      refine hinj k _ ?_ (by rw [← pair_matrix_linear_map_mul, hk', vec_mat_zero])
      rw [pair_matrix_linear_map_sub, subst_scaling, pair_matrix_linear_map_one, pair_matrix_linear_map_mul]
      exact M.sub_mem (M.smul_mem _ (hp.mem x)) (t1 _)
    rw [pair_matrix_linear_map_sub, subst_scaling, pair_matrix_linear_map_one, sub_eq_zero] at h1
    have h2 : cauchy_approximation (T' * U.map f) (x - cauchy_approximation p x) = 0 := by rw [hc', pair_matrix_linear_map_mul, t2, map_zero]
    rw [map_sub, sub_eq_zero, ← h1] at h2
    rw [h2, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub, hp.sym,
      hp.id z hz, one_smul, sub_self, smul_zero]

end matrix_quadratic_form_bounds.rational_to_real_matrix_lie_algebra
