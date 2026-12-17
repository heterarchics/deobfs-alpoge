module
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.valuation_derivation_transcendence
open scoped WithZero

variable {E K : Type} [Field E] [Field K] [Algebra E K]

private theorem with_zero_lt_one_le_exp_neg_one_finite_place_norm_identities {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le'
  rw [← WithZero.exp_log h0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem valuation_le_one_is_exp_neg_nat {a : ℤᵐ⁰} (h0 : a ≠ 0) (h : a ≤ 1) : ∃ n : ℕ, a = WithZero.exp (-(n : ℤ)) := by
  have : WithZero.log a ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  refine ⟨(-WithZero.log a).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

private theorem valuation_gt_one_is_exp_pos_nat {a : ℤᵐ⁰} (h : 1 < a) : ∃ n : ℕ, 0 < n ∧ a = WithZero.exp (n : ℤ) := by
  have h0 : a ≠ 0 := (lt_trans zero_lt_one h).ne'
  have : 0 < WithZero.log a := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h0, WithZero.exp_zero]
    exact h
  exact ⟨(WithZero.log a).toNat, by omega, by rw [Int.toNat_of_nonneg this.le, WithZero.exp_log h0]⟩

private theorem valuation_product_eq_one_implies_eq_one {a b : ℤᵐ⁰} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  refine le_antisymm hb (not_lt.mp fun hlt => ?_)
  have : a * b < 1 := lt_of_le_of_lt (mul_le_of_le_one_left' ha) hlt
  exact (ne_of_lt this) h

private theorem valuation_trivial_on_field (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {e : E}
    (he : e ≠ 0) : v (algebraMap E K e) = 1 := by
  refine le_antisymm (hE e) ?_
  have h := hE e⁻¹
  rw [map_inv₀, map_inv₀] at h
  exact (inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr he))).mp h

private theorem valuation_aeval_bounded (v : Valuation K ℤᵐ⁰) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1) {x : K}
    (hx : v x ≤ 1) (p : Polynomial E) : v (Polynomial.aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (hE a) (pow_le_one' hx n)

private theorem log_derivative_product_rule_transcendence_degree_height_bounds (δ : Derivation E K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    δ (x * y) / (x * y) = δ x / x + δ y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem derivation_log_power_rule_nat (δ : Derivation E K K) {π : K} (hπ : π ≠ 0) (n : ℕ) :
    δ (π ^ n) / π ^ n = n * (δ π / π) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, log_derivative_product_rule_transcendence_degree_height_bounds δ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring

theorem existence_of_bounded_derivation [CharZero E] (v : Valuation K ℤᵐ⁰)
    {π : K} (hπ : v π = WithZero.exp (-1 : ℤ)) (hE : ∀ e : E, v (algebraMap E K e) ≤ 1)
    (hres : ∀ x, v x ≤ 1 → ∃ f : Polynomial E, f ≠ 0 ∧ v (Polynomial.aeval x f) < 1) {D : Derivation E K K}
    {c : K} (hD : D ≠ 0) (hc : c ≠ 0) (hdc_2 : ∀ x, v x ≤ 1 → v (c * D x) ≤ 1) :
    ∃ δ : Derivation E K K, (∀ x, v x ≤ 1 → v (δ x) ≤ 1) ∧ (∀ x, v x ≤ 1 → x ≠ 0 → v (δ x / x) ≤ 1) ∧
      ∀ s, 1 < v s → 1 < v (δ s) := by
  classical
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have h_val_div_bound : v π ≤ 1 := by rw [hπ]; exact WithZero.exp_le_one_iff.mpr (by norm_num)
  have h_val_lt_one_11 : v π < 1 := by rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  obtain ⟨y, hy⟩ : ∃ y, D y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext h)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (map_zero D)
  obtain ⟨x₁, hx₁, v_le_one⟩ : ∃ x, v x ≤ 1 ∧ D x ≠ 0 := by
    by_cases hy1 : v y ≤ 1
    · exact ⟨y, hy1, hy⟩
    · refine ⟨y⁻¹, ?_, ?_⟩
      · rw [map_inv₀]
        exact (inv_le_one₀ (v.pos_iff.mpr hy0)).mpr (le_of_lt (not_le.mp hy1))
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        simp [hy0, hy]
  have hc0 : v c ≠ 0 := (map_ne_zero v).mpr hc
  obtain ⟨J, ⟨x₀, hx₀, h_greatest_exists, hJ₀⟩, left_kernel_of_one_minus_eps⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ x, v x ≤ 1 ∧ D x ≠ 0 ∧ WithZero.log (v (D x)) = n)
    ⟨-WithZero.log (v c), by
      rintro _ ⟨x, hx, rep_zero_witness, rfl⟩
      have h := hdc_2 x hx
      rw [map_mul, ← WithZero.exp_log hc0, ← WithZero.exp_log ((map_ne_zero v).mpr rep_zero_witness), ← WithZero.exp_add,
        WithZero.exp_le_one_iff] at h
      omega⟩
    ⟨_, x₁, hx₁, v_le_one, rfl⟩
  have v_pi_pow_eq : v (π ^ J) = WithZero.exp (-J) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    simp
  set pa : Derivation E K K := (π ^ J) • D with h_pa_def
  have hpa : ∀ x, pa x = π ^ J * D x := fun x => rfl
  have hP1 : ∀ x, v x ≤ 1 → v (pa x) ≤ 1 := by
    intro x hx
    rw [hpa, map_mul]
    by_cases rep_zero_witness : D x = 0
    · rw [rep_zero_witness, map_zero, mul_zero]
      exact zero_le'
    rw [v_pi_pow_eq, ← WithZero.exp_log ((map_ne_zero v).mpr rep_zero_witness), ← WithZero.exp_add, WithZero.exp_le_one_iff]
    have := left_kernel_of_one_minus_eps _ ⟨x, hx, rep_zero_witness, rfl⟩
    omega
  have hP2 : v (pa x₀) = 1 := by
    rw [hpa, map_mul, v_pi_pow_eq, ← WithZero.exp_log ((map_ne_zero v).mpr h_greatest_exists), ← WithZero.exp_add, hJ₀]
    simp
  have hex : ∃ d, ∃ f : Polynomial E, f ≠ 0 ∧ f.natDegree = d ∧ v (Polynomial.aeval x₀ f) < 1 := by
    obtain ⟨f, hf, hfv⟩ := hres x₀ hx₀
    exact ⟨_, f, hf, rfl, hfv⟩
  obtain ⟨f, rational_in_zmultiples_implies_zero, hfd, hfv⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ g : Polynomial E, g ≠ 0 → g.natDegree < f.natDegree → 1 ≤ v (Polynomial.aeval x₀ g) := by
    intro g hg hlt
    rw [hfd] at hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨g, hg, rfl, not_le.mp h⟩
  have total_coeff_degree : f.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hfv rational_in_zmultiples_implies_zero
    rw [Polynomial.aeval_C, valuation_trivial_on_field v hE (fun h' => rational_in_zmultiples_implies_zero (by simp [h']))] at hfv
    exact lt_irrefl _ hfv
  have hf' : Polynomial.derivative f ≠ 0 := fun h => total_coeff_degree (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  have h_deriv_eval : v (Polynomial.aeval x₀ (Polynomial.derivative f)) = 1 :=
    le_antisymm (valuation_aeval_bounded v hE hx₀ _) (exists_orthogonal_nilpotent_element _ hf' (Polynomial.natDegree_derivative_lt total_coeff_degree))
  set z := Polynomial.aeval x₀ f / π with z_def_2
  have hz : Polynomial.aeval x₀ f = π * z := by rw [z_def_2, mul_div_cancel₀ _ pi_ne_zero_2]
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : v z ≤ 1 := by
    rw [z_def_2, map_div₀, hπ, div_le_one₀ WithZero.exp_pos]
    exact with_zero_lt_one_le_exp_neg_one_finite_place_norm_identities hfv
  have v_eval_eq_one : v (pa (π * z)) = 1 := by
    rw [← hz, Derivation.map_aeval, smul_eq_mul, map_mul, h_deriv_eval, hP2, mul_one]
  have h_j_bound_5 : v (π * pa z) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hP1 z evaluation_degree_bound_weighted_homogeneity_evaluation_integral)) h_val_lt_one_11
  have h_det_norm_lower_bound : v (z * pa π) = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at v_eval_eq_one
    by_contra kernel_nonzero
    have hlt : v (z * pa π) < 1 :=
      lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' evaluation_degree_bound_weighted_homogeneity_evaluation_integral (hP1 π h_val_div_bound)) kernel_nonzero
    have := (v.map_add _ _).trans_lt (max_lt h_j_bound_5 hlt)
    rw [v_eval_eq_one] at this
    exact lt_irrefl _ this
  have v_pa_eq_one : v (pa π) = 1 := by
    rw [map_mul] at h_det_norm_lower_bound
    exact valuation_product_eq_one_implies_eq_one evaluation_degree_bound_weighted_homogeneity_evaluation_integral (hP1 π h_val_div_bound) h_det_norm_lower_bound
  set δ : Derivation E K K := π • pa with h_delta_def
  have hδ : ∀ x, δ x = π * pa x := fun x => rfl
  have h_q_plus_one_bound : ∀ x, v x ≤ 1 → v (δ x) ≤ WithZero.exp (-1 : ℤ) := by
    intro x hx
    rw [hδ, map_mul, hπ]
    exact mul_le_of_le_one_right' (hP1 x hx)
  have h_poly_ineq_2 : WithZero.exp (-1 : ℤ) ≤ 1 := WithZero.exp_le_one_iff.mpr (by norm_num)
  have h_exp_neg_one_lt : WithZero.exp (-1 : ℤ) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h_cont_on_comp : v (δ π / π) = 1 := by
    rw [hδ, mul_div_cancel_left₀ _ pi_ne_zero_2, v_pa_eq_one]
  have v_pi_pow_eq_2 : ∀ n : ℕ, v (π ^ n) = WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [map_pow, hπ, ← WithZero.exp_nsmul]
    simp
  have logHeight_nat_bound : ∀ n : ℕ, v (n : K) ≤ 1 := fun n => by
    rw [← map_natCast (algebraMap E K)]
    exact hE _
  refine ⟨δ, fun x hx => (h_q_plus_one_bound x hx).trans h_poly_ineq_2, fun x hx hx0 => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := valuation_le_one_is_exp_neg_nat ((map_ne_zero v).mpr hx0) hx
    set w := x / π ^ n with h_w_def
    have hw0 : w ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ pi_ne_zero_2)
    have hwv : v w = 1 := by
      rw [h_w_def, map_div₀, hn, v_pi_pow_eq_2, div_self WithZero.exp_ne_zero]
    have hxw : x = π ^ n * w := by rw [h_w_def, mul_div_cancel₀ _ (pow_ne_zero _ pi_ne_zero_2)]
    rw [hxw, log_derivative_product_rule_transcendence_degree_height_bounds δ (pow_ne_zero _ pi_ne_zero_2) hw0, derivation_log_power_rule_nat δ pi_ne_zero_2]
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, h_cont_on_comp, mul_one]
      exact logHeight_nat_bound n
    · rw [map_div₀, hwv, div_one]
      exact (h_q_plus_one_bound w (le_of_eq hwv)).trans h_poly_ineq_2
  · obtain ⟨n, quadratic_form_real_part_nonnegativity, hn⟩ := valuation_gt_one_is_exp_pos_nat hs
    have hs0 : s ≠ 0 := (map_ne_zero v).mp (lt_trans zero_lt_one hs).ne'
    set w := s * π ^ n with h_w_def
    have hw0 : w ≠ 0 := mul_ne_zero hs0 (pow_ne_zero _ pi_ne_zero_2)
    have hwv : v w = 1 := by
      rw [h_w_def, map_mul, hn, v_pi_pow_eq_2, ← WithZero.exp_add]
      simp
    have hL : δ s / s = δ w / w - n * (δ π / π) := by
      rw [h_w_def, log_derivative_product_rule_transcendence_degree_height_bounds δ hs0 (pow_ne_zero _ pi_ne_zero_2), derivation_log_power_rule_nat δ pi_ne_zero_2]
      ring
    have norm_sq_le_bound : v ((n : K) * (δ π / π)) = 1 := by
      rw [map_mul, h_cont_on_comp, mul_one, ← map_natCast (algebraMap E K)]
      exact valuation_trivial_on_field v hE (Nat.cast_ne_zero.mpr quadratic_form_real_part_nonnegativity.ne')
    have w_small_g_eq_one : v (δ w / w) < 1 := by
      rw [map_div₀, hwv, div_one]
      exact lt_of_le_of_lt (h_q_plus_one_bound w (le_of_eq hwv)) h_exp_neg_one_lt
    have h_decomposition : v (δ s / s) = 1 := by
      rw [hL, Valuation.map_sub_eq_of_lt_right _ (norm_sq_le_bound ▸ w_small_g_eq_one), norm_sq_le_bound]
    have : δ s = δ s / s * s := by rw [div_mul_cancel₀ _ hs0]
    rw [this, map_mul, h_decomposition, one_mul]
    exact hs

end valuation_height_bounds_3.derivation_height_main.valuation_derivation_transcendence
