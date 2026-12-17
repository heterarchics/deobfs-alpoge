import Mathlib
import Proofs.matrix_derivation_solution
import Proofs.derivation_explicit_vectors
import Proofs.iterated_matrix_vanishing
import Proofs.iterated_derivation_exponential

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.valuation_approximation_3

open MvPolynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.M elliptic_torsion_conjecture.M.explicit_xi_derivations

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def valuation_bound_by_exp (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem zero_all (k : ℤ) : valuation_bound_by_exp nu k 0 := by simp [valuation_bound_by_exp]

theorem valuation_add_le_valuation_approximation_4 {k : ℤ} {x y : K} (hx : valuation_bound_by_exp nu k x) (hy : valuation_bound_by_exp nu k y) : valuation_bound_by_exp nu k (x + y) :=
  nu.map_le_add hx hy

theorem valuation_neg_valuation_approximation_4 {k : ℤ} {x : K} (hx : valuation_bound_by_exp nu k x) : valuation_bound_by_exp nu k (-x) := by
  unfold valuation_bound_by_exp; rwa [nu.map_neg]

theorem valuation_sub_le_valuation_approximation_4 {k : ℤ} {x y : K} (hx : valuation_bound_by_exp nu k x) (hy : valuation_bound_by_exp nu k y) : valuation_bound_by_exp nu k (x - y) := by
  rw [sub_eq_add_neg]; exact valuation_add_le_valuation_approximation_4 nu hx (valuation_neg_valuation_approximation_4 nu hy)

theorem valuation_mul_valuation_approximation_4 {a b : ℤ} {x y : K} (hx : valuation_bound_by_exp nu a x) (hy : valuation_bound_by_exp nu b y) : valuation_bound_by_exp nu (a + b) (x * y) := by
  unfold valuation_bound_by_exp at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem valuation_mono_valuation_approximation_4 {a b : ℤ} {x : K} (hab : a ≤ b) (hx : valuation_bound_by_exp nu b x) : valuation_bound_by_exp nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem valuation_sum_valuation_approximation_4 {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, valuation_bound_by_exp nu k (f i)) :
    valuation_bound_by_exp nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem valuation_pow_valuation_approximation_4 {a : ℤ} {x : K} (hx : valuation_bound_by_exp nu a x) (n : ℕ) : valuation_bound_by_exp nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [valuation_bound_by_exp]
  | succ n ih =>
    rw [pow_succ]
    have := valuation_mul_valuation_approximation_4 nu ih hx
    convert this using 2; push_cast; ring

theorem one_val_nonneg : valuation_bound_by_exp nu 0 (1 : K) := by simp [valuation_bound_by_exp]

theorem valuation_congr {k : ℤ} {x y : K} (h : x = y) (hy : valuation_bound_by_exp nu k y) : valuation_bound_by_exp nu k x := h ▸ hy

end Val

section set_indicator_representation
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem valuation_rational_valuation_approximation_4 (c : ℚ) : valuation_bound_by_exp nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, valuation_bound_by_exp]
  · unfold valuation_bound_by_exp; rw [hQ c hc]; simp

theorem valuation_aeval_zero {y : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) (p : mv_poly_fin5 ℚ) : valuation_bound_by_exp nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact valuation_rational_valuation_approximation_4 nu hQ a
  | add p q hp hq => rw [map_add]; exact valuation_add_le_valuation_approximation_4 nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using valuation_mul_valuation_approximation_4 nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (mv_poly_fin5 ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem ev_valuation_zero {y : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) {t : K} (ht : valuation_bound_by_exp nu 0 t) (μ : ℕ)
    (u : PowerSeries (mv_poly_fin5 ℚ)) : valuation_bound_by_exp nu 0 (ev y t μ u) := by
  refine valuation_sum_valuation_approximation_4 nu _ _ 0 fun j _ => ?_
  simpa using valuation_mul_valuation_approximation_4 nu (valuation_aeval_zero nu hQ hy _) (by simpa using valuation_pow_valuation_approximation_4 nu ht j)

omit hQ in
theorem ev_add_tree_pullback_submodule (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (mv_poly_fin5 ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem map_evaluation_lemma (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (mv_poly_fin5 ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem ev_C (y : Fin 5 → K) (t : K) (μ : ℕ) (b : mv_poly_fin5 ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem ev_mul_C (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (mv_poly_fin5 ℚ)) (b : mv_poly_fin5 ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem ev_eq_trunc_eval2 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (mv_poly_fin5 ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem polynomial_eval2_valuation_zero {y : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) {t : K} (ht : valuation_bound_by_exp nu 0 t)
    (r : Polynomial (mv_poly_fin5 ℚ)) : valuation_bound_by_exp nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine valuation_sum_valuation_approximation_4 nu _ _ 0 fun j _ => ?_
  simpa using valuation_mul_valuation_approximation_4 nu (valuation_aeval_zero nu hQ hy (r.coeff j)) (by simpa using valuation_pow_valuation_approximation_4 nu ht j)

theorem ev_mul_approximation {y : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) {t : K} (ht : valuation_bound_by_exp nu 1 t) (μ : ℕ)
    (u v : PowerSeries (mv_poly_fin5 ℚ)) :
    valuation_bound_by_exp nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have height_of_finite_family_nonneg : valuation_bound_by_exp nu 0 t := valuation_mono_valuation_approximation_4 nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (mv_poly_fin5 ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [ev_eq_trunc_eval2, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [ev_eq_trunc_eval2, ev_eq_trunc_eval2, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (mv_poly_fin5 ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (mv_poly_fin5 ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := valuation_mul_valuation_approximation_4 nu (valuation_pow_valuation_approximation_4 nu ht (μ + 1)) (polynomial_eval2_valuation_zero nu hQ hy height_of_finite_family_nonneg r)
  refine valuation_mono_valuation_approximation_4 nu (le_of_eq ?_) this
  push_cast; ring

end set_indicator_representation

section is_adic_power_series_pair

theorem phi_is_ring_homomorphism : ∃ Φ : mv_poly_fin5 ℚ →+* PowerSeries (mv_poly_fin5 ℚ), ∀ b, Φ b = taylor_series_of_element b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := elliptic_torsion_conjecture.G.taylor_series_is_ring_homomorphism (mv_poly_fin5 ℚ) (mv_poly_fin5 ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem phi_additive_valuation_approximation_4 (b c : mv_poly_fin5 ℚ) : taylor_series_of_element (b + c) = taylor_series_of_element b + taylor_series_of_element c := by
  obtain ⟨Φ, hΦ⟩ := phi_is_ring_homomorphism; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem phi_multiplicative_valuation_approximation_4 (b c : mv_poly_fin5 ℚ) : taylor_series_of_element (b * c) = taylor_series_of_element b * taylor_series_of_element c := by
  obtain ⟨Φ, hΦ⟩ := phi_is_ring_homomorphism; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem phi_maps_constants (a : ℚ) : taylor_series_of_element (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [taylor_series_of_element]
  | succ j =>
    have h0 : D ℚ (C a : mv_poly_fin5 ℚ) = 0 := by
      rw [show (C a : mv_poly_fin5 ℚ) = algebraMap ℚ (mv_poly_fin5 ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [taylor_series_of_element, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem iterated_derivative_eigenvalue (j : ℕ) : ∃ c : mv_poly_fin5 ℚ, (D ℚ)^[j] (poly_f ℚ) = c * poly_f ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * x1_2 ℚ * (2 * x0_2 ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, determinant_nonvanishing_and_group_action_proof ℚ, smul_eq_mul, smul_eq_mul]
    ring

end is_adic_power_series_pair

section approx_mod_integer
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem ev_phi_approximation_general {y q : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) (hq : ∀ i, valuation_bound_by_exp nu 0 (q i)) {t : K}
    (ht : valuation_bound_by_exp nu 1 t) (μ : ℕ) (hg : ∀ i, valuation_bound_by_exp nu (μ + 1) (ev y t μ (taylor_series_of_element (X i)) - q i)) (b : mv_poly_fin5 ℚ) :
    valuation_bound_by_exp nu (μ + 1) (ev y t μ (taylor_series_of_element b) - aeval q b) := by
  have height_of_finite_family_nonneg : valuation_bound_by_exp nu 0 t := valuation_mono_valuation_approximation_4 nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [phi_maps_constants, ev_C, aeval_C, aeval_C, sub_self]; exact zero_all nu _
  | add p r hp hr =>
    rw [phi_additive_valuation_approximation_4, ev_add_tree_pullback_submodule, map_add, add_sub_add_comm]; exact valuation_add_le_valuation_approximation_4 nu hp hr
  | mul_X p n hp =>
    rw [phi_multiplicative_valuation_approximation_4, map_mul, aeval_X]
    have e : ev y t μ (taylor_series_of_element p * taylor_series_of_element (X n)) - aeval q p * q n =
        (ev y t μ (taylor_series_of_element p * taylor_series_of_element (X n)) - ev y t μ (taylor_series_of_element p) * ev y t μ (taylor_series_of_element (X n))) +
        ev y t μ (taylor_series_of_element p) * (ev y t μ (taylor_series_of_element (X n)) - q n) + q n * (ev y t μ (taylor_series_of_element p) - aeval q p) := by
      ring
    rw [e]
    refine valuation_add_le_valuation_approximation_4 nu (valuation_add_le_valuation_approximation_4 nu (ev_mul_approximation nu hQ hy ht μ _ _) ?_) ?_
    · simpa using valuation_mul_valuation_approximation_4 nu (ev_valuation_zero nu hQ hy height_of_finite_family_nonneg μ (taylor_series_of_element p)) (hg n)
    · simpa using valuation_mul_valuation_approximation_4 nu (hq n) hp

omit hQ in
theorem ev_phi_X0_equals_y0_plus_t (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (taylor_series_of_element (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : mv_poly_fin5 ℚ) = 1 := D_var0_eq_one ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : mv_poly_fin5 ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [taylor_series_of_element, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem ev_phi_approximation_with_constraints {y q : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) (hq : ∀ i, valuation_bound_by_exp nu 0 (q i)) {t : K}
    (ht : valuation_bound_by_exp nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (zero_character_bounded_denominator : q 0 = y 0 + t)
    (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), valuation_bound_by_exp nu (μ + 1) (ev y t μ (taylor_series_of_element (X i)) - q i))
    (b : mv_poly_fin5 ℚ) : valuation_bound_by_exp nu (μ + 1) (ev y t μ (taylor_series_of_element b) - aeval q b) := by
  have height_of_finite_family_nonneg : valuation_bound_by_exp nu 0 t := valuation_mono_valuation_approximation_4 nu (by norm_num) ht
  set e1 := ev y t μ (taylor_series_of_element (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (poly_f ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [poly_f, x0_2, x1_2]
  have f_eval_zero : ev y t μ (taylor_series_of_element (poly_f ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := iterated_derivative_eigenvalue j
    simp [taylor_series_of_element, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, hhy_2]
  have step : ∀ q' : Fin 5 → K, (∀ i, valuation_bound_by_exp nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      valuation_bound_by_exp nu (μ + 1) (e1 - q' 1) → ∀ b : mv_poly_fin5 ℚ, valuation_bound_by_exp nu (μ + 1) (ev y t μ (taylor_series_of_element b) - aeval q' b) := by
    intro q' hq' h0 h_q_bound_2 h1
    refine ev_phi_approximation_general nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [ev_phi_X0_equals_y0_plus_t y t μ hμ, h0, zero_character_bounded_denominator, sub_self]; exact zero_all nu _
    · exact h1
    · show valuation_bound_by_exp nu _ (ev y t μ (taylor_series_of_element (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [h_q_bound_2 2 (by simp)]
    · show valuation_bound_by_exp nu _ (ev y t μ (taylor_series_of_element (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [h_q_bound_2 3 (by simp)]
    · show valuation_bound_by_exp nu _ (ev y t μ (taylor_series_of_element (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [h_q_bound_2 4 (by simp)]
  have h_convex_bound := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using ev_valuation_zero nu hQ hy height_of_finite_family_nonneg μ (taylor_series_of_element (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact zero_all nu _) (poly_f ℚ)
  rw [f_eval_zero, zero_sub, hr0] at h_convex_bound
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at h_convex_bound
  have h1 : valuation_bound_by_exp nu (μ + 1) (e1 - q 1) := by
    have := valuation_neg_valuation_approximation_4 nu (valuation_mul_valuation_approximation_4 nu (hq 1) h_convex_bound)
    rw [zero_add] at this
    refine valuation_congr nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end approx_mod_integer

section is_derivation_subring_filter_adjoin
variable {K : Type} [Field K] [CharZero K]

theorem aeval_D_int_eq_D_rat (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [D_k_Xi_explicit]

theorem aeval_V_int_eq_V_rat (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X]

theorem derivation_action_on_yi (d : Derivation ℚ K K) (y : Fin 5 → K) (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : derivation_evaluation_identity_matrix_derivation_solution d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [D_k_Xi_explicit, V, e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, Fin.sum_univ_three]
  · have h := congrArg d hhy_2
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [D_k_Xi_explicit, V, e_k_Xi_in_terms_of_X, h_k_Xi_in_terms_of_X, k_Xi_in_terms_of_X, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * hhy_2
  · have := hn 0
    simp only [variable_index_map_matrix_derivation_solution, aeval_D_int_eq_D_rat, aeval_V_int_eq_V_rat] at this
    simpa using this
  · have := hn 1
    simp only [variable_index_map_matrix_derivation_solution, aeval_D_int_eq_D_rat, aeval_V_int_eq_V_rat] at this
    simpa using this
  · have := hn 2
    simp only [variable_index_map_matrix_derivation_solution, aeval_D_int_eq_D_rat, aeval_V_int_eq_V_rat] at this
    simpa using this

theorem derivation_action_on_aeval (d : Derivation ℚ K K) (y : Fin 5 → K) (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : derivation_evaluation_identity_matrix_derivation_solution d y n) (b : mv_poly_fin5 ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : mv_poly_fin5 ℚ) = algebraMap ℚ (mv_poly_fin5 ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := derivation_action_on_yi d y hhy_2 n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem derivation_action_on_ev (d : Derivation ℚ K K) (y : Fin 5 → K) (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : derivation_evaluation_identity_matrix_derivation_solution d y n) (t : K) (μ : ℕ) (u : PowerSeries (mv_poly_fin5 ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (apply_derivation_to_power_series (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (apply_derivation_to_power_series (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := mv_poly_fin5 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (apply_derivation_to_power_series (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (apply_derivation_to_power_series (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, derivation_action_on_aeval d y hhy_2 n hn]
    simp only [apply_derivation_to_power_series, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := mv_poly_fin5 ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ := by
    unfold ev
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hs : ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * (((x : K) + 1) * t ^ x) =
        ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * ((x : K) + 1) * t ^ x :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  unfold ev
  rw [map_sum, Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, ← Finset.mul_sum, hB]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rfl

end is_derivation_subring_filter_adjoin

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem coeff_ev_id_expanded (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (mv_poly_fin5 ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, ev_add_tree_pullback_submodule]

omit hQ in
def matrix_ev (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (pairing_with_nu_definition m k)

theorem nat_cast_valuation_zero (n : ℕ) : valuation_bound_by_exp nu 0 (n : K) := by
  have := valuation_rational_valuation_approximation_4 nu hQ n; simpa using this

theorem valuation_zero_valuation_approximation_4_2 {y : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) {t : K} (ht : valuation_bound_by_exp nu 0 t) (μ : ℕ)
    (m k : Fin 3) : valuation_bound_by_exp nu 0 (matrix_ev y t μ m k) := ev_valuation_zero nu hQ hy ht μ _

theorem main_valuation_bound_sum {y q : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) (hq : ∀ i, valuation_bound_by_exp nu 0 (q i))
    (ht : valuation_bound_by_exp nu 1 (q 0 - y 0)) (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      valuation_bound_by_exp nu (μ + 1) (ev y (q 0 - y 0) μ (taylor_series_of_element (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : derivation_evaluation_identity_matrix_derivation_solution d y n) (hn' : derivation_evaluation_identity_matrix_derivation_solution d q n') (hnb : ∀ k, valuation_bound_by_exp nu (-N) (n k))
    (r : Fin 3) :
    valuation_bound_by_exp nu (μ - e - N) (∑ m, ((matrix_ev y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (variable_index_map_matrix_derivation_solution r)))) := by
  set t := q 0 - y 0 with t_def
  have height_of_finite_family_nonneg : valuation_bound_by_exp nu 0 t := valuation_mono_valuation_approximation_4 nu (by norm_num) ht
  have zero_character_bounded_denominator : q 0 = y 0 + t := by rw [t_def]; ring
  set b : mv_poly_fin5 ℚ := X (variable_index_map_matrix_derivation_solution r)
  have hcong := ev_phi_approximation_with_constraints nu hQ hy hq ht μ hμ zero_character_bounded_denominator hhy_2 hrq hg
  have matrix_modular_reduction_p_adic := hd _ _ (hcong b)
  have h_q_in_omega_set : ∀ f, valuation_bound_by_exp nu 0 f → valuation_bound_by_exp nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have valuation_dependent_determinant := valuation_mul_valuation_approximation_4 nu (h_q_in_omega_set _ (hq 0)) (hcong (D ℚ b))
  have place_wise_height_bound : ∀ k, valuation_bound_by_exp nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, pairing_with_nu_definition m k * taylor_series_of_element (V ℚ m b)) -
      ∑ m, matrix_ev y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine valuation_mul_valuation_approximation_4 nu (hnb k) ?_
    rw [coeff_ev_id_expanded, ← Finset.sum_sub_distrib]
    refine valuation_sum_valuation_approximation_4 nu _ _ _ fun m _ => ?_
    have e : ev y t μ (pairing_with_nu_definition m k * taylor_series_of_element (V ℚ m b)) - matrix_ev y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (pairing_with_nu_definition m k * taylor_series_of_element (V ℚ m b)) - ev y t μ (pairing_with_nu_definition m k) * ev y t μ (taylor_series_of_element (V ℚ m b))) +
        matrix_ev y t μ m k * (ev y t μ (taylor_series_of_element (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [matrix_ev, Matrix.of_apply]; ring
    rw [e]
    exact valuation_add_le_valuation_approximation_4 nu (ev_mul_approximation nu hQ hy ht μ _ _) (by simpa using valuation_mul_valuation_approximation_4 nu (valuation_zero_valuation_approximation_4_2 nu hQ hy height_of_finite_family_nonneg μ m k) (hcong _))
  have w_is_integral : valuation_bound_by_exp nu 0 ((μ : K) + 1) := by
    have := nat_cast_valuation_zero nu hQ (μ + 1); push_cast at this; exact this
  have zeta_theta_valuation_subring : valuation_bound_by_exp nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (taylor_series_of_element b)) * t ^ μ)) :=
    valuation_mul_valuation_approximation_4 nu (h_q_in_omega_set _ height_of_finite_family_nonneg) (valuation_mul_valuation_approximation_4 nu (valuation_mul_valuation_approximation_4 nu w_is_integral (valuation_aeval_zero nu hQ hy _)) (valuation_pow_valuation_approximation_4 nu ht μ))
  have fourier_parity := derivation_action_on_ev d y hhy_2 n hn t μ (taylor_series_of_element b)
  have implies_euclidean_plane := derivation_action_on_aeval d q hrq n' hn' b
  obtain ⟨leading_monomial_dom, h_alg_dependence⟩ := corollary b
  rw [leading_monomial_dom, h_alg_dependence] at fourier_parity
  have h_derivation_taylor : ∀ k, apply_derivation_to_power_series (V ℚ k) (taylor_series_of_element b) = ∑ m, pairing_with_nu_definition m k * taylor_series_of_element (V ℚ m b) := fun k => derivation_commutes_with_matrix_action_proof k b
  simp only [h_derivation_taylor] at fourier_parity
  have hdt : d t = d (q 0) - d (y 0) := by rw [t_def, map_sub]
  have key : (∑ m, ((matrix_ev y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (taylor_series_of_element b) - aeval q b) - d (q 0) * (ev y t μ (taylor_series_of_element (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, pairing_with_nu_definition m k * taylor_series_of_element (V ℚ m b)) - ∑ m, matrix_ev y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (taylor_series_of_element b)) * t ^ μ) := by
    rw [map_sub, fourier_parity, implies_euclidean_plane]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine valuation_add_le_valuation_approximation_4 nu (valuation_sub_le_valuation_approximation_4 nu (valuation_sub_le_valuation_approximation_4 nu (valuation_mono_valuation_approximation_4 nu (by omega) matrix_modular_reduction_p_adic) (valuation_mono_valuation_approximation_4 nu (by omega) valuation_dependent_determinant))
    (valuation_sum_valuation_approximation_4 nu _ _ _ fun k _ => valuation_mono_valuation_approximation_4 nu (by omega) (place_wise_height_bound k))) (valuation_mono_valuation_approximation_4 nu (by push_cast; omega) zeta_theta_valuation_subring)

theorem aeval_eq_2 {y : Fin 5 → K} (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (sl3_matrix_instance ℚ i j) = matrix_from_element_and_half (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at hhy_2; exact zero_ne_one hhy_2
  have ha : elliptic_torsion_conjecture.a (y 0) = y 1 := by
    rw [elliptic_torsion_conjecture.a, eq_comm, eq_div_iff h0]; linear_combination hhy_2
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hhy_2 / 2
  fin_cases i <;> fin_cases j <;> simp [sl3_matrix_instance, matrix_from_element_and_half, sl3_matrix_from_parameters, x1_2, discriminant_coeff, x0_2, ha, hc]

omit hQ in
theorem V_pairing_zero (j : Fin 3) (m k : Fin 3) : apply_derivation_to_power_series (V ℚ j) (pairing_with_nu_definition m k) = 0 := by
  ext i
  simp [apply_derivation_to_power_series, pairing_with_nu_definition, Derivation.map_smul, V_iterated_vanishes]

theorem derivative_valuation_bound_valuation_approximation_4 {y q : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) (hq : ∀ i, valuation_bound_by_exp nu 0 (q i))
    (ht : valuation_bound_by_exp nu 1 (q 0 - y 0)) (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      valuation_bound_by_exp nu (μ + 1) (ev y (q 0 - y 0) μ (taylor_series_of_element (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (d f))
    (n : Fin 3 → K) (hn : derivation_evaluation_identity_matrix_derivation_solution d y n) (m k : Fin 3) :
    valuation_bound_by_exp nu (μ - e) (d (matrix_ev y (q 0 - y 0) μ m k) -
      (d (q 0) • (matrix_from_element_and_half (q 0) * matrix_ev y (q 0 - y 0) μ) - d (y 0) • (matrix_ev y (q 0 - y 0) μ * matrix_from_element_and_half (y 0))) m k) := by
  set t := q 0 - y 0 with t_def
  have height_of_finite_family_nonneg : valuation_bound_by_exp nu 0 t := valuation_mono_valuation_approximation_4 nu (by norm_num) ht
  have zero_character_bounded_denominator : q 0 = y 0 + t := by rw [t_def]; ring
  have hcong := ev_phi_approximation_with_constraints nu hQ hy hq ht μ hμ zero_character_bounded_denominator hhy_2 hrq hg
  have h_q_in_omega_set : ∀ f, valuation_bound_by_exp nu 0 f → valuation_bound_by_exp nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := derivation_action_on_ev d y hhy_2 n hn t μ (pairing_with_nu_definition m k)
  have h1f := congrFun (congrFun power_series_derivative_decomposition_proof m) k
  have nat_cast_mul_eq := congrFun (congrFun power_series_derivative_scalar_multiple_proof m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f nat_cast_mul_eq
  have derivative_apply_eq : apply_derivation_to_power_series (D ℚ) (pairing_with_nu_definition m k) = PowerSeries.derivative (R := mv_poly_fin5 ℚ) (pairing_with_nu_definition m k) -
      (pairing_with_nu_definition * (sl3_matrix_instance ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [V_pairing_zero] at hE
  have f_eval_zero : ev y t μ 0 = 0 := by simp [ev]
  rw [derivative_apply_eq, nat_cast_mul_eq] at hE
  simp only [f_eval_zero, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((pairing_with_nu_definition * (sl3_matrix_instance ℚ).map PowerSeries.C) m k) = (matrix_ev y t μ * matrix_from_element_and_half (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add_tree_pullback_submodule, Matrix.map_apply, ev_mul_C, matrix_ev,
      Matrix.of_apply, aeval_eq_2 nu hQ hhy_2]
  have hB : valuation_bound_by_exp nu (μ + 1) (ev y t μ (((sl3_matrix_instance ℚ).map taylor_series_of_element * pairing_with_nu_definition) m k) - (matrix_from_element_and_half (q 0) * matrix_ev y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add_tree_pullback_submodule, Matrix.map_apply]
    have hr : ∀ r : Fin 3, valuation_bound_by_exp nu (μ + 1) (ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m r) * pairing_with_nu_definition r k) -
        matrix_from_element_and_half (q 0) m r * matrix_ev y t μ r k) := by
      intro r
      have e : ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m r) * pairing_with_nu_definition r k) - matrix_from_element_and_half (q 0) m r * matrix_ev y t μ r k =
          (ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m r) * pairing_with_nu_definition r k) - ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m r)) * ev y t μ (pairing_with_nu_definition r k)) +
          matrix_ev y t μ r k * (ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m r)) - aeval q (sl3_matrix_instance ℚ m r)) := by
        rw [aeval_eq_2 nu hQ hrq]; simp only [matrix_ev, Matrix.of_apply]; ring
      rw [e]
      exact valuation_add_le_valuation_approximation_4 nu (ev_mul_approximation nu hQ hy ht μ _ _)
        (by simpa using valuation_mul_valuation_approximation_4 nu (valuation_zero_valuation_approximation_4_2 nu hQ hy height_of_finite_family_nonneg μ r k) (hcong _))
    have e2 : ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m 0) * pairing_with_nu_definition 0 k) + ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m 1) * pairing_with_nu_definition 1 k) +
        ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m 2) * pairing_with_nu_definition 2 k) -
        (matrix_from_element_and_half (q 0) m 0 * matrix_ev y t μ 0 k + matrix_from_element_and_half (q 0) m 1 * matrix_ev y t μ 1 k + matrix_from_element_and_half (q 0) m 2 * matrix_ev y t μ 2 k) =
        (ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m 0) * pairing_with_nu_definition 0 k) - matrix_from_element_and_half (q 0) m 0 * matrix_ev y t μ 0 k) +
        (ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m 1) * pairing_with_nu_definition 1 k) - matrix_from_element_and_half (q 0) m 1 * matrix_ev y t μ 1 k) +
        (ev y t μ (taylor_series_of_element (sl3_matrix_instance ℚ m 2) * pairing_with_nu_definition 2 k) - matrix_from_element_and_half (q 0) m 2 * matrix_ev y t μ 2 k) := by ring
    rw [e2]
    exact valuation_add_le_valuation_approximation_4 nu (valuation_add_le_valuation_approximation_4 nu (hr 0) (hr 1)) (hr 2)
  have w_is_integral : valuation_bound_by_exp nu 0 ((μ : K) + 1) := by
    have := nat_cast_valuation_zero nu hQ (μ + 1); push_cast at this; exact this
  have zeta_theta_valuation_subring : valuation_bound_by_exp nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (pairing_with_nu_definition m k)) * t ^ μ)) :=
    valuation_mul_valuation_approximation_4 nu (h_q_in_omega_set _ height_of_finite_family_nonneg) (valuation_mul_valuation_approximation_4 nu (valuation_mul_valuation_approximation_4 nu w_is_integral (valuation_aeval_zero nu hQ hy _)) (valuation_pow_valuation_approximation_4 nu ht μ))
  have valuation_dependent_determinant := valuation_mul_valuation_approximation_4 nu (h_q_in_omega_set _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [t_def, map_sub]
  have key : d (matrix_ev y t μ m k) - (d (q 0) • (matrix_from_element_and_half (q 0) * matrix_ev y t μ) - d (y 0) • (matrix_ev y t μ * matrix_from_element_and_half (y 0))) m k =
      d (q 0) * (ev y t μ (((sl3_matrix_instance ℚ).map taylor_series_of_element * pairing_with_nu_definition) m k) - (matrix_from_element_and_half (q 0) * matrix_ev y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (pairing_with_nu_definition m k)) * t ^ μ) := by
    have hP : matrix_ev y t μ m k = ev y t μ (pairing_with_nu_definition m k) := rfl
    rw [hP, hE, map_evaluation_lemma, hA, ← nat_cast_mul_eq, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact valuation_sub_le_valuation_approximation_4 nu (valuation_mono_valuation_approximation_4 nu (by omega) valuation_dependent_determinant) (valuation_mono_valuation_approximation_4 nu (by push_cast; omega) zeta_theta_valuation_subring)

omit hQ in
theorem entry_02_expansion {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, matrix_ev y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (pairing_with_nu_definition 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := power_series_coefficients_of_entry_proof
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (pairing_with_nu_definition 0 2)) * t ^ j, ?_, by simp⟩
  simp only [matrix_ev, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (pairing_with_nu_definition 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (pairing_with_nu_definition 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [x1_2]
  ring

end Core

section main_implication_statement_diophantine_complexity_bounds
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem valuation_product_division {k L : ℤ} {a x : K} (h : valuation_bound_by_exp nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    valuation_bound_by_exp nu (k - L) x := by
  unfold valuation_bound_by_exp at *
  rw [nu.map_mul] at h
  cases hx : nu x with
  | top => exact le_top
  | coe b =>
    cases hA : nu a with
    | top => rw [hA] at ha; exact absurd ha (by simp)
    | coe c =>
      rw [hx, hA] at h; rw [hA] at ha
      have h1 : k ≤ c + b := by exact_mod_cast h
      have h2 : c ≤ L := by exact_mod_cast ha
      exact_mod_cast (show k - L ≤ b by omega)

omit [CharZero K] in
def valuation_zero_subring_valuation_approximation_4 : Subring K where
  carrier := {x | valuation_bound_by_exp nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using valuation_mul_valuation_approximation_4 nu ha hb
  one_mem' := one_val_nonneg nu
  add_mem' := fun ha hb => valuation_add_le_valuation_approximation_4 nu ha hb
  zero_mem' := zero_all nu 0
  neg_mem' := fun ha => valuation_neg_valuation_approximation_4 nu ha

omit [CharZero K] in
theorem matrix_det_adjugate_valuation_zero (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, valuation_bound_by_exp nu 0 (M i j)) :
    valuation_bound_by_exp nu 0 M.det ∧ ∀ i j, valuation_bound_by_exp nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (valuation_zero_subring_valuation_approximation_4 nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (valuation_zero_subring_valuation_approximation_4 nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem matrix_det_adjugate_valuation_bound (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, valuation_bound_by_exp nu (-A) (M i j)) :
    valuation_bound_by_exp nu (-(3 * A)) M.det ∧ ∀ i j, valuation_bound_by_exp nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, valuation_bound_by_exp nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := valuation_mul_valuation_approximation_4 nu (show valuation_bound_by_exp nu A (π ^ A) by unfold valuation_bound_by_exp; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := matrix_det_adjugate_valuation_zero nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := valuation_product_division nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := valuation_product_division nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem valuation_zero_valuation_approximation_4_3 {y : Fin 5 → K} (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : valuation_bound_by_exp nu 0 (y 1))
    (i j : Fin 3) : valuation_bound_by_exp nu 0 (matrix_from_element_and_half (y 0) i j) := by
  rw [← aeval_eq_2 nu hQ hhy_2]
  have h2 : valuation_bound_by_exp nu 0 (2 : K) := by simpa using nat_cast_valuation_zero nu hQ 2
  have hh : valuation_bound_by_exp nu 0 (1 / 2 : K) := by simpa using valuation_rational_valuation_approximation_4 nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hhy_2 / 2
  have hh' : valuation_bound_by_exp nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [sl3_matrix_instance, sl3_matrix_from_parameters, x1_2, discriminant_coeff, x0_2, hc] <;> (first | exact zero_all nu 0 | exact hy1 | exact valuation_neg_valuation_approximation_4 nu hh' | exact valuation_neg_valuation_approximation_4 nu (one_val_nonneg nu) | simpa using valuation_mul_valuation_approximation_4 nu h2 hy1)

include hQ in
theorem derivation_matrix_valuation_transfer {sum_lo_sq_times : Type} [Field sum_lo_sq_times] [Algebra sum_lo_sq_times K] (generator_difference : Derivation sum_lo_sq_times K K)
    {y q : Fin 5 → K} (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : valuation_bound_by_exp nu 0 (y 1)) (integral_valued_implies_bounded_denominator : valuation_bound_by_exp nu 0 (q 1)) (hy0 : valuation_bound_by_exp nu 0 (y 0)) (zero_character_bounded_denominator : valuation_bound_by_exp nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, valuation_bound_by_exp nu 0 (P i j)) (e A kappa_abs_sum μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (generator_difference f))
    (hP : ∀ m k, valuation_bound_by_exp nu μ' (generator_difference (P m k) - (generator_difference (q 0) • (matrix_from_element_and_half (q 0) * P) - generator_difference (y 0) • (P * matrix_from_element_and_half (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, valuation_bound_by_exp nu (-A) (m i)) (hmm : ∀ i, valuation_bound_by_exp nu kappa_abs_sum (m' i - (P.mulVec m) i))
    (hK : kappa_abs_sum ≤ μ' - A) :
    (∀ i, valuation_bound_by_exp nu (kappa_abs_sum - e) (modified_derivative_sequence generator_difference (q 0) m' i - (P.mulVec (modified_derivative_sequence generator_difference (y 0) m)) i)) ∧
      (∀ i, valuation_bound_by_exp nu (-(A + e)) (modified_derivative_sequence generator_difference (y 0) m i)) := by
  have h_q_in_omega_set : ∀ f, valuation_bound_by_exp nu 0 f → valuation_bound_by_exp nu (-e) (generator_difference f) := fun f hf => by simpa using hd 0 f hf
  have hB := valuation_zero_valuation_approximation_4_3 nu hQ hhy_2 hy1
  have hB' := valuation_zero_valuation_approximation_4_3 nu hQ hrq integral_valued_implies_bounded_denominator
  constructor
  · intro i
    have key : modified_derivative_sequence generator_difference (q 0) m' i - (P.mulVec (modified_derivative_sequence generator_difference (y 0) m)) i =
        generator_difference (m' i - (P.mulVec m) i) - generator_difference (q 0) * ∑ r, matrix_from_element_and_half (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (generator_difference (P i r) - (generator_difference (q 0) • (matrix_from_element_and_half (q 0) * P) - generator_difference (y 0) • (P * matrix_from_element_and_half (y 0))) i r) * m r := by
      simp only [modified_derivative_sequence, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine valuation_add_le_valuation_approximation_4 nu (valuation_sub_le_valuation_approximation_4 nu (hd _ _ (hmm i)) ?_) (valuation_sum_valuation_approximation_4 nu _ _ _ fun r _ => ?_)
    · have := valuation_mul_valuation_approximation_4 nu (h_q_in_omega_set _ zero_character_bounded_denominator) (valuation_sum_valuation_approximation_4 nu Finset.univ _ (0 + kappa_abs_sum) fun r _ => valuation_mul_valuation_approximation_4 nu (hB' i r) (hmm r))
      exact valuation_mono_valuation_approximation_4 nu (by omega) this
    · exact valuation_mono_valuation_approximation_4 nu (by omega) (valuation_mul_valuation_approximation_4 nu (hP i r) (hm r))
  · intro i
    simp only [modified_derivative_sequence]
    refine valuation_sub_le_valuation_approximation_4 nu (valuation_mono_valuation_approximation_4 nu (by omega) (hd (-A) _ (hm i))) ?_
    have := valuation_mul_valuation_approximation_4 nu (h_q_in_omega_set _ hy0) (valuation_sum_valuation_approximation_4 nu Finset.univ _ (0 + -A) fun r _ => valuation_mul_valuation_approximation_4 nu (hB i r) (hm r))
    exact valuation_mono_valuation_approximation_4 nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (valuation_congr nu (by simp [Matrix.mulVec, dotProduct]) this)

end main_implication_statement_diophantine_complexity_bounds

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem valuation_square_bound_valuation_approximation_4 {k : ℤ} {T : ℕ} {t w : K} (h : valuation_bound_by_exp nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ valuation_bound_by_exp nu 1 w) : k ≤ 2 * T := by
  unfold valuation_bound_by_exp at *
  rw [nu.map_mul, nu.map_pow] at h
  cases hwv : nu w with
  | top => exact absurd (hwv ▸ le_top) hw
  | coe c =>
    cases htv : nu t with
    | top => rw [htv] at ht; exact absurd ht (by simp)
    | coe τ =>
      rw [hwv, htv] at h; rw [htv] at ht; rw [hwv] at hw
      have h1 : k ≤ 2 * τ + c := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h
        have h' : k ≤ 2 • τ + c := by exact_mod_cast h
        simpa using h'
      have h2 : τ ≤ T := by exact_mod_cast ht
      have h3 : c < 1 := by
        by_contra hc; push_neg at hc; exact hw (by exact_mod_cast hc)
      omega

include hQ in
theorem main_contradiction_false {sum_lo_sq_times : Type} [Field sum_lo_sq_times] [Algebra sum_lo_sq_times K] (generator_difference : Derivation sum_lo_sq_times K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, valuation_bound_by_exp nu 0 (y i)) (hq : ∀ i, valuation_bound_by_exp nu 0 (q i))
    (ht : valuation_bound_by_exp nu 1 (q 0 - y 0)) (hhy_2 : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      valuation_bound_by_exp nu (μ + 1) (ev y (q 0 - y 0) μ (taylor_series_of_element (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑generator_difference) (e N L T n_nat w_last_nat : ℕ)
    (hd : ∀ (k : ℤ) (f : K), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (d f))
    (val_bound_shift : ∀ (k : ℤ) (f : K), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (dl f))
    (n n' coordinate_cell : Fin 3 → K) (hn : derivation_evaluation_identity_matrix_derivation_solution d y n) (hn' : derivation_evaluation_identity_matrix_derivation_solution d q n') (hnl : derivation_evaluation_identity_matrix_derivation_solution dl y coordinate_cell)
    (hnb : ∀ k, valuation_bound_by_exp nu (-N) (n k)) (hL : nu (aeval q (poly_g ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (h_scalar_det_zero : (three_row_matrix_from_sequence generator_difference (y 0) n).det ≠ 0) (h_nu_det_bounded : nu (three_row_matrix_from_sequence generator_difference (y 0) n).det ≤ (n_nat : WithTop ℤ))
    (h_ih_result_5 : ∀ r, ((three_row_matrix_from_sequence generator_difference (y 0) n).det • modified_derivative_sequence generator_difference (q 0) (modified_derivative_sequence generator_difference (q 0) (modified_derivative_sequence generator_difference (q 0) n')) -
        (three_row_matrix_from_sequence generator_difference (q 0) n').mulVec ((three_row_matrix_from_sequence generator_difference (y 0) n).adjugate.mulVec
          (modified_derivative_sequence generator_difference (y 0) (modified_derivative_sequence generator_difference (y 0) (modified_derivative_sequence generator_difference (y 0) n))))) r ≠ 0 →
        nu (((three_row_matrix_from_sequence generator_difference (y 0) n).det • modified_derivative_sequence generator_difference (q 0) (modified_derivative_sequence generator_difference (q 0) (modified_derivative_sequence generator_difference (q 0) n')) -
        (three_row_matrix_from_sequence generator_difference (q 0) n').mulVec ((three_row_matrix_from_sequence generator_difference (y 0) n).adjugate.mulVec
          (modified_derivative_sequence generator_difference (y 0) (modified_derivative_sequence generator_difference (y 0) (modified_derivative_sequence generator_difference (y 0) n))))) r) ≤ (w_last_nat : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map generator_difference = generator_difference (q 0) • (matrix_from_element_and_half (q 0) * Ψ) - generator_difference (y 0) • (Ψ * matrix_from_element_and_half (y 0)) → Ψ 0 2 = 0)
    (h_det_norm_lower_bound : 2 * T + n_nat + w_last_nat + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with t_def
  have height_of_finite_family_nonneg : valuation_bound_by_exp nu 0 t := valuation_mono_valuation_approximation_4 nu (by norm_num) ht
  set P := matrix_ev y t μ with h_p_def_3
  have hP0 : ∀ i j, valuation_bound_by_exp nu 0 (P i j) := valuation_zero_valuation_approximation_4_2 nu hQ hy height_of_finite_family_nonneg μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (variable_index_map_matrix_derivation_solution r))) with h_span_2
  have h_w_nonneg : ∀ i j, valuation_bound_by_exp nu 0 (W i j) := fun i j => valuation_aeval_zero nu hQ hq _
  have h_det_eq_2 : W.det = 24 * aeval q (poly_g ℚ) := by
    have h_int_structure : W = (aeval q).toRingHom.mapMatrix (derivation_matrix_on_polynomials ℚ) := by ext i j; rfl
    rw [h_int_structure, ← RingHom.map_det, equivariant_matrix_construction_matrix_derivation_solution ℚ]; simp
  have det_bound : nu W.det ≤ (L : WithTop ℤ) := by
    rw [h_det_eq_2, nu.map_mul]
    have h_sq_le_pow4 : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [h_sq_le_pow4, zero_add]; exact hL
  have h1 := main_valuation_bound_sum nu hQ hy hq ht hhy_2 hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, valuation_bound_by_exp nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have fatou_component : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : valuation_bound_by_exp nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [fatou_component]
      exact valuation_sum_valuation_approximation_4 nu _ _ _ fun r _ =>
        valuation_mono_valuation_approximation_4 nu (by omega) (valuation_mul_valuation_approximation_4 nu (h1 r) ((matrix_det_adjugate_valuation_zero nu W h_w_nonneg).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := valuation_neg_valuation_approximation_4 nu (valuation_product_division nu hs det_bound)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, valuation_bound_by_exp nu ((μ : ℤ) - e)
      (generator_difference (P m k) - (generator_difference (q 0) • (matrix_from_element_and_half (q 0) * P) - generator_difference (y 0) • (P * matrix_from_element_and_half (y 0))) m k) := by
    intro m k
    have := derivative_valuation_bound_valuation_approximation_4 nu hQ hy hq ht hhy_2 hrq μ (by omega) hg dl e (by omega) val_bound_shift coordinate_cell hnl m k
    rw [hdl] at this; exact this
  have val_bound_shift_2 : ∀ (k : ℤ) (f : K), valuation_bound_by_exp nu k f → valuation_bound_by_exp nu (k - e) (generator_difference f) := by rw [← hdl]; exact val_bound_shift
  have hy1 := hy 1; have integral_valued_implies_bounded_denominator := hq 1; have hy0 := hy 0; have zero_character_bounded_denominator := hq 0
  obtain ⟨c1, box_power⟩ := derivation_matrix_valuation_transfer nu hQ generator_difference hhy_2 hrq hy1 integral_valued_implies_bounded_denominator hy0 zero_character_bounded_denominator P hP0 e N _ _ (by omega) val_bound_shift_2 hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, box_scalar_multiple⟩ := derivation_matrix_valuation_transfer nu hQ generator_difference hhy_2 hrq hy1 integral_valued_implies_bounded_denominator hy0 zero_character_bounded_denominator P hP0 e (N + e) _ _ (by omega) val_bound_shift_2 hP
    _ _ box_power c1 (by omega)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, card_le_two_pow_threshold⟩ := derivation_matrix_valuation_transfer nu hQ generator_difference hhy_2 hrq hy1 integral_valued_implies_bounded_denominator hy0 zero_character_bounded_denominator P hP0 e (N + e + e) _ _ (by omega)
    val_bound_shift_2 hP _ _ box_scalar_multiple c2 (by omega)
  set dimension_parameters := three_row_matrix_from_sequence generator_difference (y 0) n
  set three_row_matrix := three_row_matrix_from_sequence generator_difference (q 0) n'
  set v := modified_derivative_sequence generator_difference (y 0) (modified_derivative_sequence generator_difference (y 0) (modified_derivative_sequence generator_difference (y 0) n))
  set v' := modified_derivative_sequence generator_difference (q 0) (modified_derivative_sequence generator_difference (q 0) (modified_derivative_sequence generator_difference (q 0) n'))
  set E := three_row_matrix - P * dimension_parameters with hE
  have hPN : ∀ i j, (P * dimension_parameters) i j = (P.mulVec (![n, modified_derivative_sequence generator_difference (y 0) n, modified_derivative_sequence generator_difference (y 0) (modified_derivative_sequence generator_difference (y 0) n)] j)) i := by
    intro i j; simp [dimension_parameters, three_row_matrix_from_sequence, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have h_valuation_bound_8 : ∀ i j, valuation_bound_by_exp nu (-(A2 : ℕ)) (dimension_parameters i j) := by
    intro i j
    fin_cases j
    · simpa [dimension_parameters, three_row_matrix_from_sequence] using valuation_mono_valuation_approximation_4 nu (by push_cast; omega) (hnb i)
    · simpa [dimension_parameters, three_row_matrix_from_sequence] using valuation_mono_valuation_approximation_4 nu (by push_cast; omega) (box_power i)
    · simpa [dimension_parameters, three_row_matrix_from_sequence] using valuation_mono_valuation_approximation_4 nu (by push_cast; omega) (box_scalar_multiple i)
  have energy_eq : ∀ i j, valuation_bound_by_exp nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [three_row_matrix, three_row_matrix_from_sequence] using valuation_mono_valuation_approximation_4 nu (by omega) (hK0 i)
    · simpa [three_row_matrix, three_row_matrix_from_sequence] using valuation_mono_valuation_approximation_4 nu (by omega) (c1 i)
    · simpa [three_row_matrix, three_row_matrix_from_sequence] using valuation_mono_valuation_approximation_4 nu (by omega) (c2 i)
  obtain ⟨h_det_factorization, adjugate_valuation_bound_2⟩ := matrix_det_adjugate_valuation_bound nu π hπ A2 dimension_parameters h_valuation_bound_8
  have h_det_adjugate_eq : dimension_parameters.det • v' - three_row_matrix.mulVec (dimension_parameters.adjugate.mulVec v) =
      dimension_parameters.det • (v' - P.mulVec v) - E.mulVec (dimension_parameters.adjugate.mulVec v) := by
    have hN' : three_row_matrix = E + P * dimension_parameters := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v dimension_parameters, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have h_adj_mul_vec : dimension_parameters.det • v' = three_row_matrix.mulVec (dimension_parameters.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra kernel_nonzero
    have const_fn_bound : valuation_bound_by_exp nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((dimension_parameters.det • v' - three_row_matrix.mulVec (dimension_parameters.adjugate.mulVec v)) r) := by
      rw [h_det_adjugate_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine valuation_sub_le_valuation_approximation_4 nu ?_ ?_
      · exact valuation_mono_valuation_approximation_4 nu (by push_cast; omega) (valuation_mul_valuation_approximation_4 nu h_det_factorization (matrix_divisibility_implies_subspace_preservation r))
      · simp only [Matrix.mulVec, dotProduct]
        refine valuation_sum_valuation_approximation_4 nu _ _ _ fun j _ => ?_
        refine valuation_mono_valuation_approximation_4 nu (by push_cast; omega) (valuation_mul_valuation_approximation_4 nu (energy_eq r j) (valuation_sum_valuation_approximation_4 nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => valuation_mul_valuation_approximation_4 nu (adjugate_valuation_bound_2 j s) (card_le_two_pow_threshold s)))
    have hle := h_ih_result_5 r kernel_nonzero
    have := le_trans const_fn_bound hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ w_last_nat := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have entropy_bound_2 := final_result sum_lo_sq_times K generator_difference (y 0) (q 0) n n' h_scalar_det_zero h_adj_mul_vec
  have hz := hM2 _ entropy_bound_2
  have hU : IsUnit dimension_parameters.det := isUnit_iff_ne_zero.mpr h_scalar_det_zero
  have hPs : three_row_matrix * dimension_parameters⁻¹ = E * dimension_parameters⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have det_adjugate_identity : dimension_parameters.det * (E * dimension_parameters⁻¹) 0 2 = (E * dimension_parameters.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ h_scalar_det_zero, one_mul]
  have hdP : valuation_bound_by_exp nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (dimension_parameters.det * P 0 2) := by
    have e1 : dimension_parameters.det * P 0 2 = -(E * dimension_parameters.adjugate) 0 2 := by
      rw [← det_adjugate_identity]; linear_combination dimension_parameters.det * hz
    rw [e1]
    refine valuation_neg_valuation_approximation_4 nu ?_
    simp only [Matrix.mul_apply]
    exact valuation_sum_valuation_approximation_4 nu _ _ _ fun r _ => by
      exact_mod_cast valuation_mul_valuation_approximation_4 nu (energy_eq 0 r) (adjugate_valuation_bound_2 r 2)
  have h_val_div := valuation_product_division nu hdP h_nu_det_bounded
  obtain ⟨s, hs, h_sigma_over_sqrt_m⟩ := entry_02_expansion (y := y) t μ hμ
  have hs0 : valuation_bound_by_exp nu 0 s := by
    rw [h_sigma_over_sqrt_m]; exact valuation_sum_valuation_approximation_4 nu _ _ _ fun j _ => by
      simpa using valuation_mul_valuation_approximation_4 nu (valuation_aeval_zero nu hQ hy _) (by simpa using valuation_pow_valuation_approximation_4 nu height_of_finite_family_nonneg j)
  have hw : ¬ valuation_bound_by_exp nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : valuation_bound_by_exp nu 1 (y 1 ^ 2) := by
      have := valuation_sub_le_valuation_approximation_4 nu h (show valuation_bound_by_exp nu 1 (t * s) by simpa using valuation_mul_valuation_approximation_4 nu ht hs0)
      simpa using this
    have hc : valuation_bound_by_exp nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : valuation_bound_by_exp nu 0 (2 : K) := by simpa using nat_cast_valuation_zero nu hQ 2
      simpa using valuation_mul_valuation_approximation_4 nu (valuation_mul_valuation_approximation_4 nu h2' hy0) (valuation_sub_le_valuation_approximation_4 nu hy0 (one_val_nonneg nu))
    have := valuation_mul_valuation_approximation_4 nu h2 (valuation_pow_valuation_approximation_4 nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * hhy_2
    rw [h1] at this
    unfold valuation_bound_by_exp at this; rw [nu.map_one] at this
    have eval_sum_result : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp eval_sum_result) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at h_val_div
  have := valuation_square_bound_valuation_approximation_4 nu h_val_div hT hw
  push_cast [A2] at this
  omega

end Final

end

end elliptic_torsion_conjecture.M.valuation_approximation_3
