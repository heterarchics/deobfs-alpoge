import Proofs.bivariate_poly_evaluation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.bivariate_polynomial_evaluation
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x z : L}

theorem valuation_mul_lt_one_bivariate_polynomial_evaluation (P : place_type_measure_minkowski_constructions K L) {a b : L} (ha : P.1 a < 1) (hb : P.1 b ≤ 1) : P.1 (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem deriv_lifted_function_on_tile (P : place_type_measure_minkowski_constructions K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    (H H' : K[X][Y]) :
    P.1 (aevalAeval x z (derivative_monomial_map (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H) < 1 ∧
      P.1 (aevalAeval x z (derivative (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H') < 1 := by
  have hx := valuation_element_bound P ha
  have hz := valuation_element_bound P hb
  constructor
  · convert P.1.map_add_lt (valuation_mul_lt_one_bivariate_polynomial_evaluation P ha (tensor_val_log_bound P hx hz (formalDerivative2 H))) (valuation_mul_lt_one_bivariate_polynomial_evaluation P hb (tensor_val_log_bound P hx hz (formalDerivative2 H'))) using 2
    simp only [eq_formalDerivative2, formalDerivative2_add, formalDerivative2_mul, formalDerivative2_sub, formalDerivative2_C, formalDerivative2_Y]
    simp
    ring
  · convert P.1.map_add_lt (valuation_mul_lt_one_bivariate_polynomial_evaluation P ha (tensor_val_log_bound P hx hz (derivative H)))
      (valuation_mul_lt_one_bivariate_polynomial_evaluation P hb (tensor_val_log_bound P hx hz (derivative H'))) using 2
    simp
    ring

theorem derivation_linear_combination_val (a b : K) (H H' : K[X][Y]) : aevalAeval x z (C (X - C a) * H + (Y - C (C b)) * H') =
    (x - algebraMap K L a) * aevalAeval x z H + (z - algebraMap K L b) * aevalAeval x z H' := by
  simp

theorem ideal_membership_from_valuation_bounds (P : place_type_measure_minkowski_constructions K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    {p : K[X][Y]} (hp : P.1 (aevalAeval x z p) < 1) : ∃ H H' : K[X][Y], p = C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨c, H, H', rfl⟩ := truncated_binomial_matrix a b p
  have hx := valuation_element_bound P ha
  have hz := valuation_element_bound P hb
  have : c = 0 := by
    refine valuation_ball_uniqueness P ?_ (by simpa using hp)
    convert P.1.map_add_lt (valuation_mul_lt_one_bivariate_polynomial_evaluation P ha (tensor_val_log_bound P hx hz H)) (valuation_mul_lt_one_bivariate_polynomial_evaluation P hb (tensor_val_log_bound P hx hz H')) using 2
    simp
    ring
  exact ⟨H, H', by simp [this]⟩

theorem valuation_unit_iff_close_elements (P : place_type_measure_minkowski_constructions K L) {a b : L} (h : P.1 (a - b) < 1) : P.1 a = 1 ↔ P.1 b = 1 :=
  ⟨fun e => (P.1.map_eq_of_sub_lt (((P.1.map_sub_swap _ _).trans_lt h).trans_eq e.symm)).trans e,
    fun e => (P.1.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e⟩

def regular_span_submodule (A : Subring L) (P : place_type_measure_minkowski_constructions K L) : Subring L where
  carrier := {y | ∃ s ∈ A, P.1 s = 1 ∧ s * y ∈ A}
  mul_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert mul_mem m m' using 1; ring⟩
  add_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert add_mem (mul_mem ht m) (mul_mem hs m') using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨s, hs, e, m⟩ => ⟨s, hs, e, by simpa using m⟩

theorem base_subring_in_localization {A : Subring L} {P : place_type_measure_minkowski_constructions K L} {y : L} (h : y ∈ A) : y ∈ regular_span_submodule A P := ⟨1, one_mem _, by simp, by simpa⟩

theorem localization_unit_closure {A : Subring L} {P : place_type_measure_minkowski_constructions K L} {y : L} (h : y ∈ regular_span_submodule A P) (e : P.1 y = 1) : y⁻¹ ∈ regular_span_submodule A P := by
  obtain ⟨s, hs, e', m⟩ := h
  have : y ≠ 0 := fun z => by simp [z] at e
  exact ⟨_, m, by simp [e, e'], by rwa [mul_inv_cancel_right₀ this]⟩

theorem division_in_ring (P : place_type_measure_minkowski_constructions K L) (O : Subring L) (le : ∀ a ∈ O, P.1 a ≤ 1) (inv : ∀ a ∈ O, P.1 a = 1 → a⁻¹ ∈ O) {s : L}
    (s0 : s ≠ 0) (hs : P.1 s < 1) (gen : ∀ a ∈ O, P.1 a < 1 → a / s ∈ O) (n : ℕ) :
    ∀ p ∈ O, ∀ q ∈ O, q ≠ 0 → P.to_fin_conversion q ≤ n → P.1 (p / q) ≤ 1 → p / q ∈ O := by
  induction n with
  | zero =>
    intro p hp q hq q0 o _
    rw [div_eq_mul_inv]
    exact mul_mem hp (inv q hq ((le q hq).eq_of_not_lt fun c => ((P.valuation_of_over_prime_positive q0).2 c).not_ge (by simpa using o)))
  | succ n ih =>
    intro p hp q hq q0 o h
    rcases (le q hq).eq_or_lt with e | l
    · rw [div_eq_mul_inv]; exact mul_mem hp (inv q hq e)
    have lp : P.1 p < 1 := by
      have := valuation_mul_lt_one_bivariate_polynomial_evaluation P l h
      rwa [mul_div_cancel₀ _ q0] at this
    have e := P.height_one_valuation_mul (div_ne_zero q0 s0) s0
    rw [div_mul_cancel₀ _ s0] at e
    have := (P.valuation_of_over_prime_positive s0).2 hs
    rw [← div_div_div_cancel_right₀ s0] at h ⊢
    exact ih _ (gen p hp lp) _ (gen q hq l) (div_ne_zero q0 s0) (by omega) h

variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem transcendental_valuation_localization_membership (P : place_type_measure_minkowski_constructions K L) (A : Subring L) (le : ∀ a ∈ A, P.1 a ≤ 1) (hc : ∀ a, algebraMap K L a ∈ A)
    (hx : x ∈ A) (hz : z ∈ A) (tr : Transcendental K x) {G : K[X][Y]} (hG : aevalAeval x z G = 0)
    (smul_2 : P.1 (aevalAeval x z (derivative_monomial_map G)) = 1 ∨ P.1 (aevalAeval x z (derivative G)) = 1)
    (poly : ∀ a ∈ A, ∃ w ∈ A, P.1 w = 1 ∧ ∃ p : K[X][Y], w * a = aevalAeval x z p) {p q : L} (hp : p ∈ A) (hq : q ∈ A)
    (h : P.1 (p / q) ≤ 1) : p / q ∈ regular_span_submodule A P := by
  rcases eq_or_ne q 0 with rfl | q0
  · simp
  have ha := P.valuation_sub_algebra_map_lt_one (le x hx)
  have hb := P.valuation_sub_algebra_map_lt_one (le z hz)
  have mem : ∀ H : K[X][Y], aevalAeval x z H ∈ regular_span_submodule A P := fun H =>
    base_subring_in_localization (val_poly_in_subring (R := ⊤) (fun a _ => hc a) hx hz fun _ _ => trivial)
  have h_prime_order : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendental_iff_not_in_range.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  obtain ⟨s, s0, hs, m, m'⟩ : ∃ s ≠ 0, P.1 s < 1 ∧ (x - algebraMap K L (P.ev x)) / s ∈ regular_span_submodule A P ∧
      (z - algebraMap K L (P.ev z)) / s ∈ regular_span_submodule A P := by
    obtain ⟨H, H', rfl⟩ := ideal_membership_from_valuation_bounds P ha hb (p := G) (by simp [hG])
    obtain ⟨d, d'⟩ := deriv_lifted_function_on_tile P ha hb H H'
    rw [valuation_unit_iff_close_elements P d, valuation_unit_iff_close_elements P d'] at smul_2
    rw [derivation_linear_combination_val] at hG
    rcases smul_2 with e | e
    · have n : aevalAeval x z H ≠ 0 := fun c => by rw [c] at e; simp at e
      have h_intro_64 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => by
        rw [c, zero_mul, add_zero] at hG; exact mul_ne_zero h_prime_order n hG
      refine ⟨_, h_intro_64, hb, ?_, by rw [div_self h_intro_64]; exact one_mem _⟩
      convert neg_mem (mul_mem (mem H') (localization_unit_closure (mem H) e)) using 1
      field_simp
      linear_combination hG
    · have n : aevalAeval x z H' ≠ 0 := fun c => by rw [c] at e; simp at e
      refine ⟨_, h_prime_order, ha, by rw [div_self h_prime_order]; exact one_mem _, ?_⟩
      convert neg_mem (mul_mem (mem H) (localization_unit_closure (mem H') e)) using 1
      field_simp
      linear_combination hG
  refine division_in_ring P _ ?_ (fun a => localization_unit_closure) s0 hs ?_ (P.to_fin_conversion q).toNat _ (base_subring_in_localization hp) _ (base_subring_in_localization hq) q0
    (Int.self_le_toNat _) h
  · rintro a ⟨t, -, e, ht⟩
    simpa [e] using le _ ht
  · rintro a ⟨t, ht, e, hypotheses_imply_all_satisfying⟩ l
    obtain ⟨w, hw, e', r, hr⟩ := poly _ hypotheses_imply_all_satisfying
    obtain ⟨H, H', rfl⟩ := ideal_membership_from_valuation_bounds P ha hb (p := r) (by rw [← hr]; simpa [e, e'] using l)
    rw [derivation_linear_combination_val] at hr
    have t0 : t ≠ 0 := fun c => by simp [c] at e
    have kronecker_delta_index : w ≠ 0 := fun c => by simp [c] at e'
    convert mul_mem (mul_mem (add_mem (mul_mem m (mem H)) (mul_mem m' (mem H'))) (localization_unit_closure (base_subring_in_localization hw) e'))
      (localization_unit_closure (base_subring_in_localization ht) e) using 1
    field_simp
    linear_combination hr

theorem valuation_irreducible_poly_contradiction (P : place_type_measure_minkowski_constructions K L) (hx : P.1 x ≤ 1) (hz : P.1 z ≤ 1) (tr : Transcendental K x) {G : K[X][Y]}
    (hG : ∀ p, aevalAeval x z p = 0 ↔ G ∣ p) (poly : ∀ y, P.1 y ≤ 1 → ∃ p q : K[X][Y],
      P.1 (aevalAeval x z q) = 1 ∧ aevalAeval x z q * y = aevalAeval x z p)
    (h : P.1 (aevalAeval x z (derivative_monomial_map G)) < 1) (h' : P.1 (aevalAeval x z (derivative G)) < 1) : False := by
  have ha := P.valuation_sub_algebra_map_lt_one hx
  have hb := P.valuation_sub_algebra_map_lt_one hz
  have h_prime_order : x - algebraMap K L (P.ev x) ≠ 0 := fun e => transcendental_iff_not_in_range.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  have product_triple_construction := (hG G).2 dvd_rfl
  have key : ∀ H H' : K[X][Y], (x - algebraMap K L (P.ev x)) * aevalAeval x z H +
      (z - algebraMap K L (P.ev z)) * aevalAeval x z H' = 0 →
      P.1 (aevalAeval x z H) ≠ 1 ∧ P.1 (aevalAeval x z H') ≠ 1 := fun H H' e => by
    rw [← derivation_linear_combination_val, hG] at e
    obtain ⟨T, e⟩ := e
    obtain ⟨d, d'⟩ := deriv_lifted_function_on_tile P ha hb H H'
    rw [Ne, Ne, ← valuation_unit_iff_close_elements P d, ← valuation_unit_iff_close_elements P d', e, eq_formalDerivative2, formalDerivative2_mul, derivative_mul]
    simp only [map_add (aevalAeval x z), map_mul (aevalAeval x z), product_triple_construction, zero_mul, add_zero]
    exact ⟨(valuation_mul_lt_one_bivariate_polynomial_evaluation P h (tensor_val_log_bound P hx hz T)).ne, (valuation_mul_lt_one_bivariate_polynomial_evaluation P h' (tensor_val_log_bound P hx hz T)).ne⟩
  rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (x - algebraMap K L (P.ev x))) with l | l
  · obtain ⟨p, q, e, r⟩ := poly (-(z - algebraMap K L (P.ev z)) / (x - algebraMap K L (P.ev x)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key p q (by rw [← r]; field_simp; ring)).2 e
  · have h_intro_64 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => h_prime_order (by simpa [c] using l)
    obtain ⟨p, q, e, r⟩ := poly (-(x - algebraMap K L (P.ev x)) / (z - algebraMap K L (P.ev z)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key q p (by rw [← r]; field_simp; ring)).1 e

end bounded_height_framework.filter_structure_shift_lift_convexity.bivariate_polynomial_evaluation
