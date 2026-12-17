import Proofs.height_growth_bounds_2
import Proofs.root_ratio_coefficient_bounds
set_option autoImplicit false
noncomputable section
namespace good_triples_height.H
open matrix_quadratic_form_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport MvPolynomial
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness)
namespace sqrt_trace_subharmonic
variable {σ κ : Type} {a b : ℕ} {f f' : MvPolynomial σ ℚ}
theorem mk' {P : MvPolynomial σ ℤ} {D c : ℕ} {B : ℝ} (e : map (Int.castRingHom ℚ) P = 2 ^ a * f) (h : linear_recurrence_and_polynomial_bounds.integer_matrix_properties P D B)
    (hD : D ≤ a + c) (hB : 2 ^ c * B ≤ 4 ^ (a + c)) : sqrt_trace_subharmonic (a + c) f :=
  ⟨2 ^ c * P, by rw [map_mul, map_pow, map_ofNat, e]; ring, fun t ρ h1 h2 => by
    rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (h t ρ h1 h2) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hB (pow_le_pow_right₀ h1 hD) (by positivity) (by positivity)⟩
theorem mono (h : sqrt_trace_subharmonic a f) (l : a ≤ b) : sqrt_trace_subharmonic b f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨P, e, h⟩ := h
  exact mk' e h l (by rw [pow_add, mul_comm]; gcongr; norm_num)
theorem mul (h : sqrt_trace_subharmonic a f) (h' : sqrt_trace_subharmonic b f') : sqrt_trace_subharmonic (a + b) (f * f') := by
  obtain ⟨P, e, h⟩ := h
  obtain ⟨P', e', h'⟩ := h'
  refine ⟨P * P', by rw [map_mul, e, e']; ring, fun t ρ h1 h2 => ?_⟩
  rw [map_mul, norm_mul]
  exact (mul_le_mul (h t ρ h1 h2) (h' t ρ h1 h2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem add (h : sqrt_trace_subharmonic a f) (h' : sqrt_trace_subharmonic a f') : sqrt_trace_subharmonic (a + 1) (f + f') := by
  obtain ⟨P, e, h⟩ := h
  obtain ⟨P', e', h'⟩ := h'
  refine mk' (P := P + P') (B := 2 * 4 ^ a) (by rw [map_add, e, e', mul_add]) (fun t ρ h1 h2 => ?_) (Nat.le_succ a)
    (le_of_eq (by ring))
  rw [map_add]
  exact (norm_add_le_of_le (h t ρ h1 h2) (h' t ρ h1 h2)).trans_eq (by ring)
theorem neg_2 (h : sqrt_trace_subharmonic a f) : sqrt_trace_subharmonic a (-f) :=
  let ⟨P, e, h⟩ := h
  ⟨-P, by rw [map_neg, e, mul_neg], fun t ρ h1 h2 => by rw [map_neg, norm_neg]; exact h t ρ h1 h2⟩
theorem sub_2 (h : sqrt_trace_subharmonic a f) (h' : sqrt_trace_subharmonic a f') : sqrt_trace_subharmonic (a + 1) (f - f') := sub_eq_add_neg f f' ▸ h.add h'.neg_2
theorem of_exists_and_bound {P : MvPolynomial σ ℤ} (h : linear_recurrence_and_polynomial_bounds.integer_matrix_properties P a (2 ^ a)) : sqrt_trace_subharmonic a (map (Int.castRingHom ℚ) P) := by
  simpa using mk' (a := 0) (c := a) (f := map (Int.castRingHom ℚ) P) (by simp) h (by simp)
    (le_of_eq (by rw [← mul_pow]; norm_num))
theorem projection_2 (i : σ) : sqrt_trace_subharmonic 1 (X i : MvPolynomial σ ℚ) := by
  simpa using of_exists_and_bound (a := 1) (P := X i) fun t ρ h1 h2 => by
    rw [aeval_X]; linarith [h2 i]
theorem int {n : ℤ} (h : n.natAbs ≤ a) : sqrt_trace_subharmonic a (n : MvPolynomial σ ℚ) := by
  simpa using of_exists_and_bound (σ := σ) (a := a) (P := n) fun t ρ h1 _ => by
    rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact le_trans (by exact_mod_cast h.trans Nat.lt_two_pow_self.le) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
theorem integrable_zero_2 : sqrt_trace_subharmonic a (0 : MvPolynomial σ ℚ) := by simpa using int (σ := σ) (n := 0) (Nat.zero_le a)
theorem unit_factor_two (n : ℕ) : sqrt_trace_subharmonic n (C (2 ^ n)⁻¹ : MvPolynomial σ ℚ) := ⟨1, by
    rw [map_one, ← map_ofNat C 2, ← map_pow, ← map_mul, mul_inv_cancel₀ (by positivity), map_one], fun t ρ h1 _ => by
    rw [map_one, norm_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ h1)⟩
theorem one_2 : sqrt_trace_subharmonic 0 (1 : MvPolynomial σ ℚ) := by simpa using unit_factor_two (σ := σ) 0
theorem prime_span_is_prime (h : sqrt_trace_subharmonic a f) (i : σ) : sqrt_trace_subharmonic (2 * a) (pderiv i f) := by
  obtain ⟨P, e, h⟩ := h
  rw [two_mul]
  refine mk' (P := pderiv i P) ?_ ((linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.two_pow_le_ack_three σ P a _ i).1 h) (Nat.le_add_right a a) (le_of_eq (by
    rw [← mul_assoc, ← mul_pow, pow_add]; norm_num))
  rw [← pderiv_map, e, ← map_ofNat C 2, ← map_pow, pderiv_C_mul]
theorem project_all {τ : Type} (h : sqrt_trace_subharmonic a f) (e : σ → τ) : sqrt_trace_subharmonic a (rename e f) :=
  let ⟨P, x, h⟩ := h
  ⟨rename e P, by rw [map_rename, x, map_mul, map_pow, map_ofNat], fun t ρ h1 h2 => by
    rw [aeval_rename]; exact h _ ρ h1 fun _ => h2 _⟩
theorem height_sum_le_bounded_arithmetic_instances_3 {t : Finset κ} {F : κ → MvPolynomial σ ℚ} (h : ∀ i ∈ t, sqrt_trace_subharmonic a (F i)) : sqrt_trace_subharmonic (a + t.card) (∑ i ∈ t, F i) := by
  induction t using Finset.cons_induction with
  | empty => exact integrable_zero_2
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((h i (Finset.mem_cons_self ..)).mono le_self_add).add (ih fun j x => h j (Finset.mem_cons_of_mem x))
theorem height_prod_le {t : Finset κ} {F : κ → MvPolynomial σ ℚ} (h : ∀ i ∈ t, sqrt_trace_subharmonic a (F i)) : sqrt_trace_subharmonic (a * t.card) (∏ i ∈ t, F i) := by
  induction t using Finset.cons_induction with
  | empty => exact one_2
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, mul_add_one, add_comm]
    exact (h i (Finset.mem_cons_self ..)).mul (ih fun j x => h j (Finset.mem_cons_of_mem x))
theorem pow (h : sqrt_trace_subharmonic a f) (n : ℕ) : sqrt_trace_subharmonic (a * n) (f ^ n) := by
  simpa using height_prod_le (t := Finset.range n) fun _ _ => h
theorem shift_deriv [Fintype σ] {D : σ → MvPolynomial σ ℚ} (h : sqrt_trace_subharmonic a f) (hD : ∀ j, sqrt_trace_subharmonic b (D j)) :
    sqrt_trace_subharmonic (2 * a + b + Fintype.card σ) (mkDerivation ℚ D f) := by
  classical
  have : ∀ f : MvPolynomial σ ℚ, mkDerivation ℚ D f = ∑ j, pderiv j f * D j := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q x y => simp only [map_add, x, y, add_mul, Finset.sum_add_distrib]
    | mul_X p j x =>
      simp [x, mkDerivation_X, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  exact this f ▸ height_sum_le_bounded_arithmetic_instances_3 fun j _ => (h.prime_span_is_prime j).mul (hD j)
end sqrt_trace_subharmonic

theorem level_three_matrix_membership : bounded_degree_algebraic_closure := fun _ _ _ _ _ => ⟨sqrt_trace_subharmonic.mono, sqrt_trace_subharmonic.mul, fun h h' => ⟨h.add h', h.sub_2 h'⟩, fun i => ⟨sqrt_trace_subharmonic.projection_2 i, fun h => h.prime_span_is_prime i⟩,
  fun _ => sqrt_trace_subharmonic.int, by simpa using sqrt_trace_subharmonic.unit_factor_two 1, fun _ e h => h.project_all e, fun _ _ _ h => ⟨sqrt_trace_subharmonic.height_sum_le_bounded_arithmetic_instances_3 h, sqrt_trace_subharmonic.height_prod_le h⟩, fun _ => sqrt_trace_subharmonic.of_exists_and_bound⟩

theorem mv_polynomial_bounded_by_power : absolute_value_polynomial_bound := by
  classical
  rintro σ k _ _ _ v E N x f hN hc ⟨P, e, h⟩ u h2 hx
  obtain ⟨d, c⟩ := linear_recurrence_and_polynomial_bounds.form_preservation_diophantine.poly_q_is σ P N _ h
  have mu_prime_at_base : 0 ≤ E := zero_le_one.trans u.1
  have dg : ∀ μ ∈ P.support, ∑ i, μ i ≤ N := fun μ m => (Finsupp.degree_eq_sum μ).symm.trans_le ((le_totalDegree m).trans d)
  have cs : P.support.card ≤ (N + 1) ^ N := by
    refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : σ => Finset.range (N + 1)) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
      (fun μ m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (dg μ m)))))
      DFunLike.coe_injective.injOn).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range]
    exact Nat.pow_le_pow_right (Nat.succ_pos N) hc
  have inv_fun_decode : ∀ n : ℤ, v n ≤ E ^ n.natAbs := fun n => by
    have := u.height_sum_le_bounded_arithmetic_instances_3 (Finset.range n.natAbs) (fun _ => 1) zero_le_one fun _ _ => v.map_one.le
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using this
  have e' : aeval x f = 2⁻¹ ^ N * aeval x P := by
    rw [← aeval_map_algebraMap ℚ x P, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, e, map_mul, map_pow, map_ofNat,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  have b : v (aeval x P) ≤ E ^ P.support.card * (E ^ 4 ^ N * E ^ N) := by
    rw [aeval_def, eval₂_eq']
    refine u.height_sum_le_bounded_arithmetic_instances_3 _ _ (by positivity) fun μ m => ?_
    rw [map_mul, map_prod]
    refine mul_le_mul ((inv_fun_decode _).trans (pow_le_pow_right₀ u.1 ?_)) ((Finset.prod_le_prod₀ (fun _ _ => v.nonneg _)
      fun i _ => (map_pow v _ _).trans_le (pow_le_pow_left₀ (v.nonneg _) (hx i) _)).trans ?_)
      (Finset.prod_nonneg fun _ _ => v.nonneg _) (by positivity)
    · have := c μ
      rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ u.1 (dg μ m)
  rw [e', map_mul, map_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h2 N) b (v.nonneg _) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  refine pow_le_pow_right₀ u.1 (le_trans ?_ ((Nat.mul_le_mul_right _ (le_trans (by norm_num : 4 ≤ 65536) (hN.iterated_power_tower_bounded_height_finiteness 2))).trans
    (approximation_growth_bounds.sq_le_pow_three (hN.iterated_power_tower_bounded_height_finiteness 2))))
  have a1 : (N + 1) ^ N ≤ iterated_power_tower_bounded_height_finiteness 2 N := (Nat.pow_le_pow_left Nat.lt_two_pow_self N).trans
    ((pow_mul 2 N N).symm.trans_le (Nat.pow_le_pow_right two_pos (approximation_growth_bounds.sq_le_pow_three hN)))
  have a2 : 4 ^ N ≤ (N + 1) ^ N := Nat.pow_le_pow_left (le_trans (by norm_num) (hN.trans (Nat.le_succ N))) N
  have a3 := approximation_growth_bounds.iterate_extensive 2 N
  omega
end good_triples_height.H
