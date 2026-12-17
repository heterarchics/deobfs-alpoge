import Mathlib
import Proofs.monomial_span_vanishing
import Proofs.monomial_cardinality
import Proofs.smooth_approx_monomial
import Proofs.taylor_remainder_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.H.weighted_monomial_sum_bound

open MvPolynomial Finset Metric

noncomputable section





def weighted_monomial_sum_weighted_monomial_sum_bound (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) : MvPolynomial (Fin 8) ℂ :=
  ∑ β ∈ B, monomial (Finsupp.equivFunOnFinite.symm β) (w β : ℂ)

theorem weighted_monomial_sum_coeff (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (β : Fin 8 → ℕ)
    (hβ : β ∈ B) : (weighted_monomial_sum_weighted_monomial_sum_bound B w).coeff (Finsupp.equivFunOnFinite.symm β) = (w β : ℂ) := by
  unfold weighted_monomial_sum_weighted_monomial_sum_bound
  rw [coeff_sum, Finset.sum_eq_single β]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hβ h

theorem weighted_monomial_sum_nonzero (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (h : ∃ β ∈ B, w β ≠ 0) :
    weighted_monomial_sum_weighted_monomial_sum_bound B w ≠ 0 := by
  obtain ⟨β, hβ, hw⟩ := h
  intro h0
  have := weighted_monomial_sum_coeff B w β hβ
  rw [h0] at this
  exact hw (by simpa using this.symm)

theorem weighted_monomial_sum_homogeneous (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    (weighted_monomial_sum_weighted_monomial_sum_bound (supported_antidiagonal_tuple J D) w).IsHomogeneous D := by
  unfold weighted_monomial_sum_weighted_monomial_sum_bound
  apply IsHomogeneous.sum
  intro β hβ
  apply isHomogeneous_monomial
  simp only [supported_antidiagonal_tuple, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [Finsupp.degree_eq_sum]
  simpa using hβ.1

theorem weighted_monomial_sum_supported (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    weighted_monomial_sum_weighted_monomial_sum_bound (supported_antidiagonal_tuple J D) w ∈ supported ℂ (J : Set (Fin 8)) := by
  unfold weighted_monomial_sum_weighted_monomial_sum_bound
  refine Subalgebra.sum_mem _ fun β hβ => ?_
  simp only [supported_antidiagonal_tuple, Finset.mem_filter] at hβ
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (X_mem_supported.2 ?_) _
  by_contra left_kernel_of_one_minus_eps
  rw [Finsupp.mem_support_iff] at hj
  exact hj (by simpa using hβ.2 j left_kernel_of_one_minus_eps)

theorem weighted_monomial_sum_eval (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (y : Fin 8 → ℤ) :
    eval (fun j => (y j : ℂ)) (weighted_monomial_sum_weighted_monomial_sum_bound B w) = ((∑ β ∈ B, w β * ∏ j, y j ^ β j : ℤ) : ℂ) := by
  unfold weighted_monomial_sum_weighted_monomial_sum_bound
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i; simp

theorem threshold_n_at_least_one (ε : ℝ) (hε : 0 < ε) : 1 ≤ threshold_n_monomial_span_quadratic_relation ε := by
  unfold threshold_n_monomial_span_quadratic_relation
  exact Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)

theorem degree_bound_plus_one_identity (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) :
    degree_bound_monomial_span_quadratic_relation δ' ε + 1 = 2 ^ 26 * δ' ^ 8 * threshold_n_monomial_span_quadratic_relation ε := by
  unfold degree_bound_monomial_span_quadratic_relation
  have h1 := threshold_n_at_least_one ε hε
  have : 0 < 2 ^ 26 * δ' ^ 8 * threshold_n_monomial_span_quadratic_relation ε :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) (by omega)
  omega

theorem count_scaled (witness_exists_5 : cardinality_bound_monomial_span_quadratic_relation_3) (h1b : cardinality_lower_bound_monomial_span_quadratic_relation) (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) (z : ℕ)
    (hz3 : 3 ≤ z) (z_upper_bound : z ≤ 8) (J : Finset (Fin 8)) (left_kernel_of_one_minus_eps : J.card = z) :
    8 * (threshold_n_monomial_span_quadratic_relation ε * (degree_bound_monomial_span_quadratic_relation δ' ε + 1)) * (GoodValuationFamily (z - 2) δ' (scaled_degree_bound_monomial_span_quadratic_relation δ' ε)).card ≤
      (supported_antidiagonal_tuple J (scaled_degree_bound_monomial_span_quadratic_relation δ' ε)).card := by
  have he := degree_bound_plus_one_identity δ' ε hδ hε
  have hB := h1b J (degree_bound_monomial_span_quadratic_relation δ' ε) (by rw [← Finset.card_pos, left_kernel_of_one_minus_eps]; omega)
  have hG := witness_exists_5 (z - 2) δ' (scaled_degree_bound_monomial_span_quadratic_relation δ' ε) (by omega) (by omega) hδ
  have hD : scaled_degree_bound_monomial_span_quadratic_relation δ' ε + 1 ≤ 8 * (degree_bound_monomial_span_quadratic_relation δ' ε + 1) := by unfold scaled_degree_bound_monomial_span_quadratic_relation; omega
  rw [left_kernel_of_one_minus_eps] at hB
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
  have hk : k ≤ 5 := by omega
  rw [show k + 3 - 2 - 1 = k by omega] at hG
  rw [show k + 3 - 1 = k + 2 by omega] at hB
  have z_sub_x_ne_zero : 8 ^ k ≤ 8 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  set E := degree_bound_monomial_span_quadratic_relation δ' ε
  set h := threshold_n_monomial_span_quadratic_relation ε
  calc 8 * (h * (E + 1)) * (GoodValuationFamily (k + 3 - 2) δ' (scaled_degree_bound_monomial_span_quadratic_relation δ' ε)).card
      ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (scaled_degree_bound_monomial_span_quadratic_relation δ' ε + 1) ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (8 * (E + 1)) ^ k) := by gcongr
    _ = 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ k * (E + 1) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ 5 * (E + 1) ^ (k + 1) := by gcongr
    _ = (E + 1) * (E + 1) ^ (k + 1) := by rw [he]; ring
    _ = (E + 1) ^ (k + 2) := by ring
    _ ≤ _ := by unfold scaled_degree_bound_monomial_span_quadratic_relation; exact hB





theorem integer_weight_existence {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (c_bound_3 : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ c_bound_3) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * c_bound_3)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * c_bound_3)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v index_degree => ⌊(X : ℝ) * part index_degree.2 (S v index_degree.1)⌋
  have x_le_shift : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * c_bound_3 := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * c_bound_3 := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * c_bound_3 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * c_bound_3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro index_degree
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((valuation_bound_estimate_discriminant_solution_decomposition index_degree.2 (S v index_degree.1)).trans (hS v index_degree.1)))
    have hc1 : (X : ℝ) * (B.card * X * c_bound_3) ≤ ⌈(X : ℝ) * (B.card * X * c_bound_3)⌉₊ := Nat.le_ceil _
    have h_log_height_nonneg_4 : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part index_degree.2 (S v index_degree.1))
      have h3 : (X : ℝ) * (-(B.card * X * c_bound_3)) ≤ X * part index_degree.2 (S v index_degree.1) :=
        mul_le_mul_of_nonneg_left hp.1 h_log_height_nonneg_4
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part index_degree.2 (S v index_degree.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part index_degree.2 (S v index_degree.1) ≤ X * (B.card * X * c_bound_3) :=
        mul_le_mul_of_nonneg_left hp.2 h_log_height_nonneg_4
      have h5 : (⌊(X : ℝ) * part index_degree.2 (S v index_degree.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part index_degree.2 (S v index_degree.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, kernel_nonzero, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp kernel_nonzero
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have h_log_height_nonneg_4 : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos h_log_height_nonneg_4] at this
      rw [lt_div_iff₀ h_log_height_nonneg_4]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem index_type_constructor {ι : Type} (B Γ : Finset ι) (n : ℕ) (w : ι → ℤ) (lp x_var_high evaluation_map_x : ι → ℂ)
    (φv : ι → ι → ℂ) (a : ι → ι → ℕ → ℂ) (τ R : ℂ) (e e_radius Y X c_bound_3 ε0 : ℝ)
    (he : ∀ β ∈ B, ‖evaluation_map_x β - ∑ γ ∈ Γ, φv β γ * x_var_high γ‖ ≤ e)
    (hρ : ∀ β ∈ B, ∀ γ ∈ Γ, ‖φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l‖ ≤ e_radius)
    (hY : ∀ γ ∈ Γ, ‖x_var_high γ‖ ≤ Y) (hw : ∀ β ∈ B, |(w β : ℝ)| ≤ X) (ring_equiv_mul_div_identity : ∀ β ∈ B, ‖lp β‖ ≤ c_bound_3)
    (hτ : ‖τ / R‖ ≤ 1) (hR : R ≠ 0) (hΛ : 0 ≤ c_bound_3) (log_height_nonneg_5 : 0 ≤ Y)
    (hL : ∀ γ ∈ Γ, ∀ l ∈ range n, ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖ ≤ ε0) :
    ‖∑ β ∈ B, (w β : ℂ) * lp β * evaluation_map_x β‖ ≤
      Γ.card * n * (Y * ε0) + B.card * (X * c_bound_3 * (e + Γ.card * (e_radius * Y))) := by
  set Q : ℂ := ∑ γ ∈ Γ, ∑ l ∈ range n,
    x_var_high γ * (τ / R) ^ l * ∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l) with q_zero_eq
  have hQ : ‖Q‖ ≤ Γ.card * n * (Y * ε0) := by
    calc ‖Q‖ ≤ ∑ γ ∈ Γ, ∑ l ∈ range n, Y * ε0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 := hY γ hγ
          have h2 := hL γ hγ l hl
          have h3 : ‖τ / R‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
          have h4 : 0 ≤ ε0 := (norm_nonneg _).trans h2
          calc ‖x_var_high γ‖ * ‖τ / R‖ ^ l * ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖
              ≤ Y * 1 * ε0 := by gcongr
            _ = Y * ε0 := by ring
      _ = Γ.card * n * (Y * ε0) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hQ' : Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ∑ γ ∈ Γ, (∑ l ∈ range n, a β γ l * τ ^ l) * x_var_high γ := by
    have hG : ∀ β γ l, x_var_high γ * (τ / R) ^ l * ((w β : ℂ) * (lp β * a β γ l * R ^ l)) =
        (w β : ℂ) * lp β * (a β γ l * τ ^ l * x_var_high γ) := by
      intro β γ l
      rw [div_pow]
      have : R ^ l ≠ 0 := pow_ne_zero _ hR
      field_simp
    calc Q = ∑ γ ∈ Γ, ∑ l ∈ range n, ∑ β ∈ B, (w β : ℂ) * lp β * (a β γ l * τ ^ l * x_var_high γ) := by
          rw [q_zero_eq]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => hG β γ l
      _ = ∑ γ ∈ Γ, ∑ β ∈ B, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * x_var_high γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ β ∈ B, ∑ γ ∈ Γ, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * x_var_high γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : ∑ β ∈ B, (w β : ℂ) * lp β * evaluation_map_x β - Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ((evaluation_map_x β - ∑ γ ∈ Γ, φv β γ * x_var_high γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * x_var_high γ) := by
    rw [hQ', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have log_height_bound_2 : ∀ β ∈ B, ‖(w β : ℂ) * lp β *
      ((evaluation_map_x β - ∑ γ ∈ Γ, φv β γ * x_var_high γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * x_var_high γ)‖ ≤
        X * c_bound_3 * (e + Γ.card * (e_radius * Y)) := by
    intro β hβ
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have h2 : ‖∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * x_var_high γ‖ ≤
        Γ.card * (e_radius * Y) := by
      have z_sub_x_ne_zero : ∑ γ ∈ Γ, ‖(φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * x_var_high γ‖ ≤
          ∑ sum_over_gamma ∈ Γ, e_radius * Y := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul (hρ β hβ γ hγ) (hY γ hγ) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ β hβ γ hγ))
      rw [Finset.sum_const, nsmul_eq_mul] at z_sub_x_ne_zero
      exact (norm_sum_le _ _).trans z_sub_x_ne_zero
    have h3 := norm_add_le (evaluation_map_x β - ∑ γ ∈ Γ, φv β γ * x_var_high γ)
      (∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * x_var_high γ)
    have h4 : ‖(evaluation_map_x β - ∑ γ ∈ Γ, φv β γ * x_var_high γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * x_var_high γ‖ ≤
          e + Γ.card * (e_radius * Y) := h3.trans (add_le_add (he β hβ) h2)
    have h5 := hw β hβ
    have reduction_coordinate_height_dichotomy := ring_equiv_mul_div_identity β hβ
    have h_log_height_nonneg_4 : 0 ≤ X := (abs_nonneg _).trans h5
    have h7 : |(w β : ℝ)| * ‖lp β‖ ≤ X * c_bound_3 :=
      mul_le_mul h5 reduction_coordinate_height_dichotomy (norm_nonneg _) h_log_height_nonneg_4
    exact mul_le_mul h7 h4 (norm_nonneg _) (mul_nonneg h_log_height_nonneg_4 hΛ)
  have hP : ‖∑ β ∈ B, (w β : ℂ) * lp β * evaluation_map_x β - Q‖ ≤
      B.card * (X * c_bound_3 * (e + Γ.card * (e_radius * Y))) := by
    rw [hdiff]
    have h_sub_ne_zero := Finset.sum_le_sum log_height_bound_2
    rw [Finset.sum_const, nsmul_eq_mul] at h_sub_ne_zero
    exact (norm_sum_le _ _).trans h_sub_ne_zero
  calc ‖∑ β ∈ B, (w β : ℂ) * lp β * evaluation_map_x β‖
      = ‖Q + (∑ β ∈ B, (w β : ℂ) * lp β * evaluation_map_x β - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖∑ β ∈ B, (w β : ℂ) * lp β * evaluation_map_x β - Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hQ hP



theorem exponential_inequality_weighted_monomial_sum_bound (X le_power_sum_bound e : ℕ) (c_bound_3 : ℝ) (hΛ : 0 ≤ c_bound_3) (hX1 : 1 ≤ X)
    (hX : 2 * (le_power_sum_bound : ℝ) * c_bound_3 + 6 ≤ X) (hB : 4 * e ≤ le_power_sum_bound) (hB1 : 1 ≤ le_power_sum_bound) :
    (2 * (⌈(X : ℝ) * (le_power_sum_bound * X * c_bound_3)⌉₊ + 1) + 1) ^ e < (X + 1) ^ le_power_sum_bound := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have x_le_shift : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (le_power_sum_bound * X * c_bound_3)⌉₊ : ℝ) < (X : ℝ) * (le_power_sum_bound * X * c_bound_3) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X :     ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ)     + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀    (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * le_power_sum_bound * c_bound_3 + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X :     ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^     2 := one_le_pow₀ x_le_shift
    have hlt : ((2 * (⌈(X : ℝ) * (le_power_sum_bound * X * c_bound_3)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (le_power_sum_bound * X * c_bound_3)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (le_power_sum_bound * X * c_bound_3)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt'    (by omega)
      _ = (X + 1) ^ (4 * e) := by     rw [← pow_mul]
      _ ≤ (X + 1) ^ le_power_sum_bound := Nat.pow_le_pow_right (by omega) hB

theorem mono_sum_elim_mul (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (is_homogeneous_5 : ∀ j, 1 ≤ lam j) (u : ℂ)
    (β : Fin 8 → ℕ) : monomial_product_monomial_span_quadratic_relation (x u) β = (∏ j, ((lam j : ℝ) : ℂ) ^ β j) * normalized_product_monomial_span_quadratic_relation x lam u β := by
  unfold monomial_product_monomial_span_quadratic_relation normalized_product_monomial_span_quadratic_relation
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ((lam j : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [is_homogeneous_5 j]
  rw [← mul_pow, mul_div_cancel₀ _ this]

theorem lambda_product_bound (lam : Fin 8 → ℝ) (Λ : ℝ) (is_homogeneous_5 : ∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) (D : ℕ)
    (β : Fin 8 → ℕ) (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) :
    ‖∏ j, ((lam j : ℝ) : ℂ) ^ β j‖ ≤ Λ ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [norm_prod, ← hβ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(is_homogeneous_5 j).1])]
  exact pow_le_pow_left₀ (by linarith [(is_homogeneous_5 j).1]) (is_homogeneous_5 j).2 _

theorem remainder_monomial_bound (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (is_homogeneous_5 : ∀ j, 1 ≤ lam j) (u : ℂ) (T : ℝ)
    (hx : ∀ j, |(x u j : ℝ)| ≤ T) (D : ℕ) (γ : Fin 8 → ℕ)
    (hγ : γ ∈ Finset.Nat.antidiagonalTuple 8 D) : ‖normalized_product_monomial_span_quadratic_relation x lam u γ‖ ≤ T ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hγ
  unfold normalized_product_monomial_span_quadratic_relation
  rw [norm_prod, ← hγ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg (by linarith [is_homogeneous_5 j] : (0 : ℝ) ≤ lam j)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by linarith [is_homogeneous_5 j])) ?_ _
  exact (div_le_self (abs_nonneg _) (is_homogeneous_5 j)).trans (hx j)

theorem final_inequality (periodicity_data_structure ratio_polynomial_range_property rank_bound_inequality η c_bound_3 g b nn A mm : ℝ) (hT : 0 < periodicity_data_structure) (hY : rank_bound_inequality * (2 / ratio_polynomial_range_property) = 2 / periodicity_data_structure)
    (morphism_evaluation_at_points : ratio_polynomial_range_property * (rank_bound_inequality * η) = 1 / periodicity_data_structure) (hg : g ≤ A) (hb : b ≤ A) (hg0 : 0 ≤ g)
    (quadratic_form_real_part_nonnegativity : 0 ≤ nn) (hΛ : 0 ≤ c_bound_3) (hm : 0 ≤ mm) (h_poly_coeff_nonneg : 0 ≤ A)
    (hC : 2 * nn * A + A * c_bound_3 * (1 + 4 * mm) + 2 * A * A * c_bound_3 + 2 * A * c_bound_3 + 6 < periodicity_data_structure) :
    g * nn * (rank_bound_inequality * (2 / ratio_polynomial_range_property)) + b * (ratio_polynomial_range_property * c_bound_3 * ((1 + 4 * mm) * η * rank_bound_inequality + g * (2 * η * rank_bound_inequality))) < 1 := by
  have h0 : g * nn * (rank_bound_inequality * (2 / ratio_polynomial_range_property)) + b * (ratio_polynomial_range_property * c_bound_3 * ((1 + 4 * mm) * η * rank_bound_inequality + g * (2 * η * rank_bound_inequality))) =
      g * nn * (2 / periodicity_data_structure) + b * (c_bound_3 * ((1 + 4 * mm) + 2 * g) * (ratio_polynomial_range_property * (rank_bound_inequality * η))) := by
    rw [hY]; ring
  rw [h0, morphism_evaluation_at_points]
  have h1 : g * nn * (2 / periodicity_data_structure) + b * (c_bound_3 * ((1 + 4 * mm) + 2 * g) * (1 / periodicity_data_structure)) =
      (2 * g * nn + b * c_bound_3 * (1 + 4 * mm) + 2 * b * g * c_bound_3) / periodicity_data_structure := by
    field_simp; ring
  rw [h1, div_lt_one hT]
  have h2 : 2 * g * nn ≤ 2 * A * nn := by gcongr
  have h3 : b * c_bound_3 * (1 + 4 * mm) ≤ A * c_bound_3 * (1 + 4 * mm) := by gcongr
  have h4 : 2 * b * g * c_bound_3 ≤ 2 * A * A * c_bound_3 := by gcongr
  have h5 : 0 ≤ 2 * A * c_bound_3 := by positivity
  nlinarith


theorem h_weighted_monomial_sum_bound : height_bounds_and_monotonicity := by
  intro δ' m ε hδ hε
  obtain ⟨Λ, schwarz_approx, hΛ, h_lambda_prop, H⟩ := smooth_approximation_existence_holds_schwarz_lemma_height_resultants δ' m hδ
  set D := scaled_degree_bound_monomial_span_quadratic_relation δ' ε with hd_def
  set n := threshold_n_monomial_span_quadratic_relation ε * (degree_bound_monomial_span_quadratic_relation δ' ε + 1) with h_degree_eq_7
  set A : ℕ := (Finset.Nat.antidiagonalTuple 8 D).card with ha_def_2
  set C0 : ℝ := 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D + 2 * A * Λ ^ D + 6
    with valuation_compat_3
  have h_pow_nonneg_7 : 0 ≤ Λ ^ D := pow_nonneg (by linarith) _
  refine ⟨schwarz_approx / 2, by positivity, ⌈C0⌉₊ + 1, ?_⟩
  intro z x T U c t ch hz3 z_upper_bound hm valuation_subring_integral h_prod_ne_zero hrel nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_analyticity_3 : C0 < (T : ℝ) := by
    have h1 := Nat.le_ceil C0
    have h2 : ((⌈C0⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast valuation_subring_integral
    push_cast at h2; linarith
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_nonneg_expr_3 : (0 : ℝ) ≤ 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D := by
    positivity
  have zeta_derivation : 6 ≤ C0 := by
    have : (0 : ℝ) ≤ 2 * A * Λ ^ D := by positivity
    rw [valuation_compat_3]; linarith
  have analytic_approx_2 : (1 : ℝ) ≤ T := by linarith
  have t_s1_not_in : 1 ≤ T := by exact_mod_cast analytic_approx_2
  set R : ℝ := schwarz_approx / 2 with r_def
  have hR : 0 < R := by positivity
  have hrp : (T : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx_2 (by linarith)
  have h_rpow_nonneg : 0 ≤ (T : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  set η : ℝ := (T : ℝ) ^ (-(2 * (D : ℝ) + 2)) with eta_def_2
  have hη : η = 1 / (T : ℝ) ^ (2 * D + 2) := by
    rw [eta_def_2, Real.rpow_neg (by linarith), one_div]
    congr 1
    rw [show (2 * (D : ℝ) + 2) = ((2 * D + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h_t_pos_2 : (0 : ℝ) < T := by linarith
  have h_cc_nonzero : 0 ≤ η := by rw [hη]; positivity
  have h_size_bound_6 : R * (T : ℝ) ^ (-ε) ≤ R := by
    have := mul_le_mul_of_nonneg_left hrp hR.le
    rwa [mul_one] at this
  have h_nonneg_product_12 : 0 ≤ R * (T : ℝ) ^ (-ε) := mul_nonneg hR.le h_rpow_nonneg
  obtain ⟨lam, is_homogeneous_5, h_application⟩ := H z x T U c (schwarz_approx / 2 * (T : ℝ) ^ (-ε) / 2) η t ch hz3 z_upper_bound hm h_prod_ne_zero hrel
    nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (by rw [← r_def]; linarith)
  have sigmoid_lt_one_x : ∀ j, 1 ≤ lam j := fun j => (is_homogeneous_5 j).1
  intro J left_kernel_of_one_minus_eps
  have j_eq_inv_mul : J.card = z := by omega
  set B := supported_antidiagonal_tuple J D with b_def
  set Γ := GoodValuationFamily (z - 2) δ' D with h_gamma_def
  have bound_witness : B ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have gamma_subset_antidiag : Γ ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hBA : (B.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card bound_witness
  have h_card_le_a : (Γ.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card gamma_subset_antidiag
  set n' := (2 * D + 2) * T with hn'
  have h_exists_phi : ∀ β : Fin 8 → ℕ, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      β ∈ Finset.Nat.antidiagonalTuple 8 D →
        (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 schwarz_approx)) ∧
        (∀ w ∈ ball (0 : ℂ) schwarz_approx, ∑ γ ∈ Γ, ‖φ γ w‖ ≤ 1) ∧
        ∀ u ∈ U, ‖normalized_product_monomial_span_quadratic_relation x lam u β - ∑ γ ∈ Γ, φ γ (t u) * normalized_product_monomial_span_quadratic_relation x lam u γ‖ ≤
          ((1 / 2 : ℝ) ^ n' + 4 * m * η) * (T : ℝ) ^ D := by
    intro β
    by_cases hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D
    · obtain ⟨φ, h⟩ := h_application D n' β hβ
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hβ⟩
  choose φ hφ using h_exists_phi
  have h_deg : ∀ β ∈ B, ∀ γ ∈ Γ, ∀ l : ℕ, ‖abc_analytic_foundation.complex_adjoint_map l (φ β γ) 0‖ * R ^ l ≤ 1 := by
    intro β hβ γ hγ l
    obtain ⟨hd, hs, -⟩ := hφ β (bound_witness hβ)
    refine abc_analytic_foundation.A.taylor_coefficient_bound_alias (φ β γ) 0 R 1 hR ?_ ?_ l
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hR.ne']
      exact (hd γ).mono (closedBall_subset_ball (by rw [r_def]; linarith))
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) schwarz_approx :=
        closedBall_subset_ball (by rw [r_def]; linarith) hw
      exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
  set lp : (Fin 8 → ℕ) → ℂ := fun β => ∏ j, ((lam j : ℝ) : ℂ) ^ β j with eq_lp_def
  set cc : ↥Γ × Fin n → (Fin 8 → ℕ) → ℂ := fun k β =>
    lp β * abc_analytic_foundation.complex_adjoint_map (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ) with h_cc_def
  have hcc : ∀ k, ∀ β ∈ B, ‖cc k β‖ ≤ Λ ^ D := by
    intro k β hβ
    rw [h_cc_def]
    show ‖lp β * abc_analytic_foundation.complex_adjoint_map (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ)‖ ≤ Λ ^ D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 := lambda_product_bound lam Λ is_homogeneous_5 D β (bound_witness hβ)
    have h2 := h_deg β hβ k.1 k.1.2 k.2
    calc ‖lp β‖ * ‖abc_analytic_foundation.complex_adjoint_map (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)
        = ‖lp β‖ * (‖abc_analytic_foundation.complex_adjoint_map (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)) := by ring
      _ ≤ Λ ^ D * 1 := mul_le_mul h1 h2 (by positivity) h_pow_nonneg_7
      _ = Λ ^ D := mul_one _
  have h_factorization_13 := count_scaled cardinality_bound_monomial_span_quadratic_relation_2 cardinality_lower_bound_main δ' ε hδ hε z hz3 z_upper_bound J j_eq_inv_mul
  have hB1 : 1 ≤ B.card := by
    have := nonempty_monomial_span_quadratic_relation J (by rw [← Finset.card_pos, j_eq_inv_mul]; omega) (degree_bound_monomial_span_quadratic_relation δ' ε)
    exact Finset.card_pos.mpr this
  set X : ℕ := T ^ (D + 1) with h_ratio_quantity_eq
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have x_le_shift : (X : ℝ) = (T : ℝ) ^ (D + 1) := by rw [h_ratio_quantity_eq]; push_cast; rfl
  have h_norm_le_t : (T : ℝ) ≤ X := by rw [x_le_shift]; exact le_self_pow₀ analytic_approx_2 (by omega)
  have hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λ ^ D)⌉₊ + 1) + 1) ^
      (2 * Fintype.card (↥Γ × Fin n)) < (X + 1) ^ B.card := by
    refine exponential_inequality_weighted_monomial_sum_bound X B.card _ (Λ ^ D) h_pow_nonneg_7 hX1 ?_ ?_ hB1
    · have : 2 * (B.card : ℝ) * Λ ^ D ≤ 2 * A * Λ ^ D := by gcongr
      have h_23 := h_analyticity_3
      rw [valuation_compat_3] at h_23
      linarith
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      calc 4 * (2 * (Γ.card * n)) = 8 * n * Γ.card := by ring
        _ ≤ B.card := h_factorization_13
  obtain ⟨w, hw0, as_ideal_in_x, h_witness_28⟩ := integer_weight_existence B cc (Λ ^ D) hcc X hX1 hcard
  refine ⟨weighted_monomial_sum_weighted_monomial_sum_bound B w, weighted_monomial_sum_nonzero B w hw0, weighted_monomial_sum_homogeneous J D w, weighted_monomial_sum_supported J D w, ?_⟩
  intro u hu
  rw [weighted_monomial_sum_eval]
  set P : ℤ := ∑ β ∈ B, w β * ∏ j, x u j ^ β j with h_p_def_4
  have hPc : (P : ℂ) = ∑ β ∈ B, (w β : ℂ) * lp β * normalized_product_monomial_span_quadratic_relation x lam u β := by
    rw [h_p_def_4]; push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc, ← mono_sum_elim_mul x lam sigmoid_lt_one_x u β]
    rfl
  have htu : ‖t u‖ ≤ R * (T : ℝ) ^ (-ε) / 2 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1 u hu
  have log_bound_7 : ‖t u‖ / R ≤ (T : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hR, mul_comm]; linarith
  have h_house_sum_bound : 2 * (D : ℝ) + 2 ≤ ε * n := by
    have h1 : (16 : ℝ) / ε ≤ threshold_n_monomial_span_quadratic_relation ε := Nat.le_ceil _
    have h2 : (16 : ℝ) ≤ ε * threshold_n_monomial_span_quadratic_relation ε := by rw [div_le_iff₀ hε] at h1; linarith
    rw [h_degree_eq_7, hd_def]
    unfold scaled_degree_bound_monomial_span_quadratic_relation
    push_cast
    have h3 : (0 : ℝ) ≤ degree_bound_monomial_span_quadratic_relation δ' ε := Nat.cast_nonneg _
    have h4 : 16 * ((degree_bound_monomial_span_quadratic_relation δ' ε : ℝ) + 1) ≤ ε * threshold_n_monomial_span_quadratic_relation ε * ((degree_bound_monomial_span_quadratic_relation δ' ε : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * ((threshold_n_monomial_span_quadratic_relation ε : ℝ) * ((degree_bound_monomial_span_quadratic_relation δ' ε : ℝ) + 1)) = ε * threshold_n_monomial_span_quadratic_relation ε * ((degree_bound_monomial_span_quadratic_relation δ' ε : ℝ) + 1) := by ring
    rw [h5]; linarith
  have hrn : (‖t u‖ / R) ^ n ≤ η := by
    calc (‖t u‖ / R) ^ n ≤ ((T : ℝ) ^ (-ε)) ^ n :=
          pow_le_pow_left₀ (by positivity) log_bound_7 _
      _ = (T : ℝ) ^ (-ε * n) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ ≤ η := by
          rw [eta_def_2]
          exact Real.rpow_le_rpow_of_exponent_le analytic_approx_2 (by linarith)
  have half_r_s_eq : (1 / 2 : ℝ) ^ n' ≤ η := by
    rw [hη, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : T ^ (2 * D + 2) ≤ 2 ^ n' := by
      rw [hn', pow_mul']
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    exact_mod_cast h1
  have log_bound := index_type_constructor B Γ n w lp (fun γ => normalized_product_monomial_span_quadratic_relation x lam u γ) (fun β => normalized_product_monomial_span_quadratic_relation x lam u β)
    (fun β γ => φ β γ (t u)) (fun β γ l => abc_analytic_foundation.complex_adjoint_map l (φ β γ) 0) (t u) (R : ℂ)
    ((1 + 4 * m) * η * (T : ℝ) ^ D) (2 * η) ((T : ℝ) ^ D) X (Λ ^ D) (2 / X)
    (fun β hβ => ((hφ β (bound_witness hβ)).2.2 u hu).trans (by
      have : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
      have one_minus_s_sq : (1 + 4 * (m : ℝ)) * η = η + 4 * m * η := by ring
      rw [one_minus_s_sq]
      exact mul_le_mul_of_nonneg_right (by linarith) this))
    (fun β hβ γ hγ => by
      obtain ⟨hd, hs, -⟩ := hφ β (bound_witness hβ)
      have hdc : DiffContOnCl ℂ (φ β γ) (ball 0 R) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hR.ne']
        exact (hd γ).mono (closedBall_subset_ball (by rw [r_def]; linarith))
      have hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ β γ w‖ ≤ 1 := by
        intro w hw
        have hw' : w ∈ ball (0 : ℂ) schwarz_approx :=
          closedBall_subset_ball (by rw [r_def]; linarith) hw
        exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
      have height_of_pair_u_one : ‖t u - 0‖ ≤ R / 2 := by rw [sub_zero]; linarith
      have h := abc_analytic_foundation.A.taylor_remainder_bound_alias (φ β γ) 0 R 1 hR hdc hb n (t u) height_of_pair_u_one
      simp only [sub_zero] at h
      calc _ ≤ 2 * 1 * (‖t u‖ / R) ^ n := h
        _ ≤ 2 * η := by linarith)
    (fun γ hγ => remainder_monomial_bound x lam sigmoid_lt_one_x u T (h_prod_ne_zero u hu) D γ (gamma_subset_antidiag hγ))
    (fun β _ => by
      have := as_ideal_in_x β
      have h2 : |(w β : ℝ)| ≤ ((X : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2)
    (fun β hβ => lambda_product_bound lam Λ is_homogeneous_5 D β (bound_witness hβ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    (by rw [Complex.ofReal_ne_zero]; exact hR.ne') h_pow_nonneg_7 (by positivity)
    (fun γ hγ l hl => by
      have := h_witness_28 (⟨γ, hγ⟩, ⟨l, Finset.mem_range.mp hl⟩)
      simpa [h_cc_def] using this)
  have hP1 : ‖(P : ℂ)‖ < 1 := by
    rw [hPc]
    refine lt_of_le_of_lt log_bound ?_
    have hY : (T : ℝ) ^ D * (2 / X) = 2 / T := by
      rw [x_le_shift, pow_succ]; field_simp
    have morphism_evaluation_at_points : (X : ℝ) * ((T : ℝ) ^ D * η) = 1 / T := by
      rw [x_le_shift, hη]; field_simp; ring
    rw [valuation_compat_3] at h_analyticity_3
    exact final_inequality T X ((T : ℝ) ^ D) η (Λ ^ D) Γ.card B.card n A m h_t_pos_2 hY morphism_evaluation_at_points h_card_le_a hBA
      (Nat.cast_nonneg _) quadratic_form_real_part_nonnegativity h_pow_nonneg_7 hm0 h_poly_coeff_nonneg h_analyticity_3
  have hP0 : P = 0 := by
    rw [Complex.norm_intCast] at hP1
    have : |P| < 1 := by exact_mod_cast hP1
    exact Int.abs_lt_one_iff.mp this
  rw [hP0, Int.cast_zero]

end

end abc_analytic_foundation.H.weighted_monomial_sum_bound

namespace abc_analytic_foundation.H

theorem H_monomial_span_quadratic_relation : abc_analytic_foundation.H.height_bounds_and_monotonicity := weighted_monomial_sum_bound.h_weighted_monomial_sum_bound

end abc_analytic_foundation.H
