module
public import Proofs.bounded_poly_approximation_mono

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial
open scoped Polynomial.Bivariate

namespace approximable_by_bounded_polys

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K} {n : ℕ}
  {w w' : K}

theorem zero_2 : approximable_by_bounded_polys F J x y n 0 :=
  ⟨0, 1, by simp, by simp, by simp, by simp⟩

theorem one_2 : approximable_by_bounded_polys F J x y n 1 :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem eval {P : F[X][Y]} (hP : (make_size_from_height_scaled F J).half_module.size P ≤ n) :
    approximable_by_bounded_polys F J x y n (aevalAeval x y P) :=
  ⟨P, 1, hP, by simp, by simp, by simp⟩

theorem const {c : F} (hc : (make_size_from_height_scaled F J).size c ≤ n) : approximable_by_bounded_polys F J x y n (algebraMap F K c) := by
  refine ⟨C (C c), 1, ?_, by simp, by simp, by simp⟩
  exact ((make_size_from_height_scaled F J).poly_height_instance.height_C_le (C c)).trans (((make_size_from_height_scaled F J).height_C_le c).trans hc)

theorem natCast {N : ℕ} (hN : N ≤ n) : approximable_by_bounded_polys F J x y n (N : K) := by
  have := const (x := x) (y := y) (K := K) (J := J) (((make_size_from_height_scaled F J).size_nat_bound N).trans hN)
  rwa [map_natCast] at this

theorem int_neg_primrec (h : approximable_by_bounded_polys F J x y n w) : approximable_by_bounded_polys F J x y n (-w) := by
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hw⟩ := h
  refine ⟨-P, Q, by rwa [subadditive_monotone_functional.degree_bound_neg_number_field_approximation_and_witt_vectors], hQ, h_log_height_nonneg_2, ?_⟩
  rw [map_neg, ← hw, neg_mul]

theorem inv_2 (h : approximable_by_bounded_polys F J x y n w) : approximable_by_bounded_polys F J x y n w⁻¹ := by
  by_cases hw0 : w = 0
  · rw [hw0, inv_zero]
    exact zero_2
  · obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hw⟩ := h
    have hP0 : aevalAeval x y P ≠ 0 := hw ▸ mul_ne_zero hw0 h_log_height_nonneg_2
    exact ⟨Q, P, hQ, hP, hP0, by rw [← hw, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]⟩

private theorem add_mem_succ_approximable_by_bounded_polys {m m' : ℕ} (h : approximable_by_bounded_polys F J x y m w) (h' : approximable_by_bounded_polys F J x y m' w') :
    approximable_by_bounded_polys F J x y (m + m' + 1) (w + w') := by
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_degree_bound_6, hw'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · have h0 : (make_size_from_height_scaled F J).half_module.size (P * Q' + P' * Q) ≤
        max ((make_size_from_height_scaled F J).half_module.size (P * Q')) ((make_size_from_height_scaled F J).half_module.size (P' * Q)) + 1 :=
      (make_size_from_height_scaled F J).poly_height_instance.poly_height_add_le_max_plus_one _ _
    have h1 := (make_size_from_height_scaled F J).half_module.degree_bound_mul_number_field_approximation_and_witt_vectors P Q'
    have h2 := (make_size_from_height_scaled F J).half_module.degree_bound_mul_number_field_approximation_and_witt_vectors P' Q
    omega
  · have := (make_size_from_height_scaled F J).half_module.degree_bound_mul_number_field_approximation_and_witt_vectors Q Q'
    omega
  · rw [map_mul]
    exact mul_ne_zero h_log_height_nonneg_2 h_degree_bound_6
  · rw [map_add, map_mul, map_mul, map_mul, ← hw, ← hw']
    ring

private theorem mul_mem_2 {m m' : ℕ} (h : approximable_by_bounded_polys F J x y m w) (h' : approximable_by_bounded_polys F J x y m' w') :
    approximable_by_bounded_polys F J x y (m + m') (w * w') := by
  obtain ⟨P, Q, hP, hQ, h_log_height_nonneg_2, hw⟩ := h
  obtain ⟨P', Q', hP', hQ', h_degree_bound_6, hw'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_, ?_⟩
  · exact ((make_size_from_height_scaled F J).half_module.degree_bound_mul_number_field_approximation_and_witt_vectors P P').trans (by omega)
  · exact ((make_size_from_height_scaled F J).half_module.degree_bound_mul_number_field_approximation_and_witt_vectors Q Q').trans (by omega)
  · rw [map_mul]
    exact mul_ne_zero h_log_height_nonneg_2 h_degree_bound_6
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring

private theorem pow_mem_approximable_by_bounded_polys {m : ℕ} (h : approximable_by_bounded_polys F J x y m w) (k : ℕ) :
    approximable_by_bounded_polys F J x y (k * m) (w ^ k) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero]
    exact one_2
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact mul_mem_2 ih h

private theorem linear_form_sum_additive {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, approximable_by_bounded_polys F J x y m (u a)) → approximable_by_bounded_polys F J x y (s.card * (m + 1)) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.sum_empty]
    exact zero_2
  | @insert a s ha ih =>
    intro hu
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine (add_mem_succ_approximable_by_bounded_polys (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

private theorem prod_mem_approximable_by_bounded_polys {β : Type*} {m : ℕ} (s : Finset β) {u : β → K} :
    (∀ a ∈ s, approximable_by_bounded_polys F J x y m (u a)) → approximable_by_bounded_polys F J x y (s.card * m) (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.card_empty, zero_mul, Finset.prod_empty]
    exact one_2
  | @insert a s ha ih =>
    intro hu
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (mul_mem_2 (hu a (Finset.mem_insert_self a s)) (ih fun c hc => hu c (Finset.mem_insert_of_mem hc))).mono ?_
    exact Nat.le_of_eq (by ring)

variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {α : Type*}
include hG

private theorem iterate_bound_approximable_by_bounded_polys {m : ℕ} (hm : m ≤ (G^[i] b + 2) ^ 2) : m ≤ G^[i + 1] b :=
  hm.trans (hG.iterate_grow_power_bound (x := G^[i] b + 2) (y := 2) le_rfl (by omega))

theorem up {j : ℕ} (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (hij : i ≤ j) :
    approximable_by_bounded_polys F J x y (G^[j] b) w :=
  h.mono (hG.lift_iterate_monotone hij le_rfl)

theorem left : approximable_by_bounded_polys F J x y (G^[i + 1] b) x := by
  refine ⟨C X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_X]⟩
  exact ((make_size_from_height_scaled F J).poly_height_instance.height_C_le X).trans ((make_size_from_height_scaled F J).height_X_le_one_monomial_size_bound_group.trans hG.lam_ge_1)

theorem right : approximable_by_bounded_polys F J x y (G^[i + 1] b) y := by
  refine ⟨X, 1, ?_, by simp, by simp, by rw [map_one, mul_one, aevalAeval_Y]⟩
  exact (make_size_from_height_scaled F J).poly_height_instance.height_X_le_one_monomial_size_bound_group.trans hG.lam_ge_1

theorem add (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (h' : approximable_by_bounded_polys F J x y (G^[i] b) w') :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (w + w') :=
  (add_mem_succ_approximable_by_bounded_polys h h').mono (iterate_bound_approximable_by_bounded_polys hG (by nlinarith))

theorem sub_2 (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (h' : approximable_by_bounded_polys F J x y (G^[i] b) w') :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (w - w') := by
  rw [sub_eq_add_neg]
  exact add hG h h'.int_neg_primrec

theorem mul (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (h' : approximable_by_bounded_polys F J x y (G^[i] b) w') :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (w * w') :=
  (mul_mem_2 h h').mono (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl le_rfl)

theorem div_at_succ (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (h' : approximable_by_bounded_polys F J x y (G^[i] b) w') :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (w / w') := by
  rw [div_eq_mul_inv]
  exact mul hG h h'.inv_2

theorem smul {c : F} (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (hc : (make_size_from_height_scaled F J).size c ≤ G^[i] b) :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (c • w) := by
  rw [Algebra.smul_def]
  exact mul hG (const hc) h

theorem pow {k : ℕ} (h : approximable_by_bounded_polys F J x y (G^[i] b) w) (hk : k ≤ G^[i] b) :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (w ^ k) :=
  (pow_mem_approximable_by_bounded_polys h k).mono (hG.dual_scalar_mul_le hk le_rfl)

theorem finsum_x {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, approximable_by_bounded_polys F J x y (G^[i] b) (u a)) :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (∑ a ∈ s, u a) :=
  (linear_form_sum_additive s hu).mono (iterate_bound_approximable_by_bounded_polys hG (by nlinarith [Nat.mul_le_mul_right (G^[i] b + 1) hs]))

theorem finset_prod_x {s : Finset α} {u : α → K} (hs : s.card ≤ G^[i] b)
    (hu : ∀ a ∈ s, approximable_by_bounded_polys F J x y (G^[i] b) (u a)) :
    approximable_by_bounded_polys F J x y (G^[i + 1] b) (∏ a ∈ s, u a) :=
  (prod_mem_approximable_by_bounded_polys s hu).mono (hG.dual_scalar_mul_le hs le_rfl)

theorem orbit_sum_scaling_identity [Fintype α] {c : α → F} {u : α → K} (hα : Nat.card α ≤ G^[i] b)
    (hc : ∀ a, (make_size_from_height_scaled F J).size (c a) ≤ G^[i] b) (hu : ∀ a, approximable_by_bounded_polys F J x y (G^[i] b) (u a)) :
    approximable_by_bounded_polys F J x y (G^[i + 2] b) (∑ a, c a • u a) :=
  finsum_x hG (i := i + 1) (hG.up (hG.fintype_card_le_iterated_growth hα) (by omega)) fun a _ => smul hG (hu a) (hc a)

end approximable_by_bounded_polys

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
