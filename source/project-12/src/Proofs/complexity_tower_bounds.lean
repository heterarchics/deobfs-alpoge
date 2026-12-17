module

public import Proofs.tower_bound_wronskian
public import Proofs.height_polynomial_root_bound
public import Proofs.integer_coeff_height
public import Proofs.bounded_poly_coefficients
public import Proofs.northcott_height_bound
import Proofs.height_one_norm_bound
import Proofs.sum_log_norms_bound
import Proofs.height_bound_lattice

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def degree_bound_e_H (e H : ℕ) : ℕ := e * (tower_bound_valuation_height_bounds_5_2 e H + 1)

def height_bound_e_H (e H : ℕ) : ℕ := 2 * (((tower_bound_valuation_height_bounds_5_2 e H + 1) * (2 * H) ^ tower_bound_valuation_height_bounds_5_2 e H) ^ e) ^ 2

def variable_count_bound_valuation_height_bounds_5 (e H n : ℕ) : ℕ := (n + 1) * (degree_bound_e_H e H + 1)

def total_complexity_bound (e H _n : ℕ) : ℕ :=
  (e + 2) * height_bound_fn (degree_bound_e_H e H) (height_bound_e_H e H) + height_bound_e_H e H * (H * height_bound_function_valuation_height_bounds_5 e H) ^ e + 1

private theorem primrec_pow_valuation_height_bounds_5_3 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_binary_op_one : Primrec₂ degree_bound_e_H :=
  (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp (tower_bound_primrec_valuation_height_bounds_5_2.comp Primrec.fst Primrec.snd)) :)

private theorem primrec_binary_op_two : Primrec₂ height_bound_e_H := by
  have hS : Primrec fun p : ℕ × ℕ => tower_bound_valuation_height_bounds_5_2 p.1 p.2 := tower_bound_primrec_valuation_height_bounds_5_2.comp Primrec.fst Primrec.snd
  have hb : Primrec fun p : ℕ × ℕ => (tower_bound_valuation_height_bounds_5_2 p.1 p.2 + 1) * (2 * p.2) ^ tower_bound_valuation_height_bounds_5_2 p.1 p.2 :=
    Primrec.nat_mul.comp (Primrec.succ.comp hS)
      (primrec_pow_valuation_height_bounds_5_3.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) hS)
  exact Primrec.nat_mul.comp (Primrec.const 2)
    (primrec_pow_valuation_height_bounds_5_3.comp (primrec_pow_valuation_height_bounds_5_3.comp hb Primrec.fst) (Primrec.const 2))

theorem primrec_triple_valuation_height_bounds_5_2 : Primrec (fun t : ℕ × ℕ × ℕ => variable_count_bound_valuation_height_bounds_5 t.1 t.2.1 t.2.2) := by
  have hD : Primrec fun t : ℕ × ℕ × ℕ => degree_bound_e_H t.1 t.2.1 :=
    primrec_binary_op_one.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.succ.comp hD)

theorem primrec_triple_valuation_height_bounds_5_3 : Primrec (fun t : ℕ × ℕ × ℕ => total_complexity_bound t.1 t.2.1 t.2.2) := by
  have hH : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 := Primrec.fst.comp Primrec.snd
  have hK : Primrec fun t : ℕ × ℕ × ℕ => height_bound_e_H t.1 t.2.1 := primrec_binary_op_two.comp Primrec.fst hH
  have hC : Primrec fun t : ℕ × ℕ × ℕ => height_bound_fn (degree_bound_e_H t.1 t.2.1) (height_bound_e_H t.1 t.2.1) :=
    height_bound_fn_primrec.comp (primrec_binary_op_one.comp Primrec.fst hH) hK
  have hQ : Primrec fun t : ℕ × ℕ × ℕ => t.2.1 * height_bound_function_valuation_height_bounds_5 t.1 t.2.1 :=
    Primrec.nat_mul.comp hH (height_bound_primrec_valuation_height_bounds_5_2.comp Primrec.fst hH)
  exact Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)) hC)
    (Primrec.nat_mul.comp hK (primrec_pow_valuation_height_bounds_5_3.comp hQ Primrec.fst)))

private theorem height_poly_nonneg {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ defect_sum f x := by
  unfold defect_sum
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

private theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private theorem one_bounded_height : poly_cleared_bounded (1 : ℚ[X]) 0 1 := by
  refine ⟨1, one_pos, le_rfl, by simp, fun i => ⟨if i = 0 then 1 else 0, ?_, ?_⟩⟩
  · split_ifs <;> simp
  · split_ifs with h <;> simp [h, Polynomial.coeff_one]

private theorem poly_cleared_bounded.mul' {P Q : ℚ[X]} {e e' H H' : ℕ} (hP : poly_cleared_bounded P e H) (hQ : poly_cleared_bounded Q e' H') :
    poly_cleared_bounded (P * Q) (e + e') ((e + 1) * H * H') := by
  obtain ⟨m, hm, h_log_height_bound_7, hz⟩ := hP
  obtain ⟨m', hm', h_m_exists, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', ?_, ?_⟩
  · calc m * m' ≤ H * H' := Nat.mul_le_mul h_log_height_bound_7 h_m_exists
      _ ≤ (e + 1) * H * H' := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos e)
  · convert hz.mul hz' using 1
    rw [Nat.cast_mul, map_mul]
    ring

private theorem poly_cleared_bounded.pow' {P : ℚ[X]} {e H : ℕ} (hP : poly_cleared_bounded P e H) (k : ℕ) :
    poly_cleared_bounded (P ^ k) (e * k) (((e + 1) * H) ^ k) := by
  obtain ⟨m, hm, h_log_height_bound_7, hz⟩ := hP
  refine ⟨m ^ k, pow_pos hm k,
    Nat.pow_le_pow_left (h_log_height_bound_7.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))) k, ?_⟩
  convert hz.pow k using 1
  rw [Nat.cast_pow, map_pow, mul_pow]

private theorem poly_cleared_bounded.sub' {P Q : ℚ[X]} {e H H' : ℕ} (hP : poly_cleared_bounded P e H) (hQ : poly_cleared_bounded Q e H') :
    poly_cleared_bounded (P - Q) e (2 * H * H') := by
  obtain ⟨m, hm, h_log_height_bound_7, hz⟩ := hP
  obtain ⟨m', hm', h_m_exists, hz'⟩ := hQ
  refine ⟨m * m', Nat.mul_pos hm hm', by nlinarith, ?_⟩
  have h := (hz.bounded_int_scalar_mul (m' : ℤ)).sub_2 (hz'.bounded_int_scalar_mul (m : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  convert h.mono (e' := e) (H' := 2 * H * H') le_rfl (by nlinarith) using 1
  simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
  ring

private theorem poly_cleared_bounded.height_poly_finset_prod {s : Finset ℚ} {P : ℚ → ℚ[X]} {D K : ℕ} (h : ∀ i ∈ s, poly_cleared_bounded (P i) D K) :
    poly_cleared_bounded (∏ i ∈ s, P i) (s.card * D) (((D + 1) * K) ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_bounded_height
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self j s)).mul' (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (le_of_eq (by ring)) (le_of_eq (by ring))

private theorem diophantine_ineq_shift {r e m ε δ h c₀ c₁ K T B : ℝ} (he : e + m = r + 1) (hδ : δ * (r + 1) = ε)
    (h_delta_nonneg : 0 < δ) (hε : 0 < ε) (hh : 0 ≤ h) (hc₀ : 0 ≤ c₀)
    (log_bound : r * h - c₀ ≤ (1 + δ) * (T + e * h + c₁ + K + B)) :
    (m - 1 - ε) * h ≤ T + B + c₀ + c₁ + K := by
  have fiber_product_construction : (1 + δ) * ((m - 1 - ε) * h) + (δ + δ * ε) * h = r * h - (1 + δ) * (e * h) := by
    have coroot_commutes_with_other_e : e = r + 1 - m := by linarith
    subst coroot_commutes_with_other_e
    rw [← hδ]
    ring
  have hpos : 0 ≤ (δ + δ * ε) * h := by positivity
  have key : (1 + δ) * ((m - 1 - ε) * h) ≤ (1 + δ) * (T + B + c₀ + c₁ + K) := by
    nlinarith [mul_nonneg h_delta_nonneg.le hc₀]
  exact le_of_mul_le_mul_left key (by linarith)

theorem height_split_poly_bound {c : ℚ} {l : Finset ℚ} {e H : ℕ} (hc : c ≠ 0) (hle : l.card ≤ e)
    (hs : ∀ i ∈ l, poly_cleared_bounded (X - Polynomial.C i) 1 H)
    (hcs : poly_cleared_bounded (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) e H) (n : ℕ)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : height_bound_property_valuation_height_bounds_5_3 F (1 / ((variable_count_bound_valuation_height_bounds_5 e H n : ℝ) + 1)) B) :
    vojta_inequality_for_field F (Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i)) (1 / ((n : ℝ) + 1)) (B + total_complexity_bound e H n) := by
  set f := Polynomial.C c * ∏ i ∈ l, (X - Polynomial.C i) with h_def_f
  have total_coeff_degree : f.natDegree = l.card := by
    rw [h_def_f, natDegree_C_mul hc, natDegree_finsetProd_X_sub_C_eq_card]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_epsilon_def
  have hε : 0 < ε := by positivity
  have h_delta_nonneg : (0 : ℝ) ≤ 1 / ((variable_count_bound_valuation_height_bounds_5 e H n : ℝ) + 1) := by positivity
  have h_log_two_nonneg : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Dg := degree_bound_e_H e H with h_valuation_bound_7
  set S := tower_bound_valuation_height_bounds_5_2 e H with hS
  set unit_approximation_set := ((S + 1) * (2 * H) ^ S) ^ e with hKA
  set analytic_stratification_jets := height_bound_fn Dg (height_bound_e_H e H) with cramer_rule_det
  set Q := height_bound_function_valuation_height_bounds_5 e H with hQ
  have hK2 : height_bound_e_H e H = 2 * unit_approximation_set * unit_approximation_set := by rw [hKA, hS]; unfold height_bound_e_H; ring
  have hsC : (total_complexity_bound e H n : ℝ) = ((e : ℝ) + 2) * analytic_stratification_jets + (height_bound_e_H e H : ℝ) * ((H : ℝ) * Q) ^ e + 1 := by
    unfold total_complexity_bound
    push_cast
    ring
  have h_max_nonneg : (0 : ℝ) ≤ analytic_stratification_jets := Nat.cast_nonneg _
  rcases Nat.lt_or_ge l.card 2 with hn2 | hn2
  · intro x _
    have hB' := bounded_height_implies_bound_on_B F _ B h_delta_nonneg hB
    have hm : (l.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hn2
    have h1 : ((l.card : ℝ) - 1 - ε) * ht x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (height_nonneg_height_reduction_main_theorem x)
    have h2 : (0 : ℝ) ≤ ((e : ℝ) + 2) * analytic_stratification_jets + (height_bound_e_H e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
    rw [total_coeff_degree, hsC]
    linarith [height_poly_nonneg f x]
  · have one_le_h : 1 ≤ H := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
      obtain ⟨m, hm, h_log_height_bound_7, -⟩ := hs i hi
      omega
    have he1 : 1 ≤ e := by omega
    have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at total_coeff_degree; omega
    obtain ⟨a, d, hdisj, h_sign_order_bounds, kernel_nonzero_3, finrank_bound, exp_nilpotent_intertiner⟩ := product_polynomial_degree_cancellation hn2 hle hs
    have h_one_le_unit : 1 ≤ unit_approximation_set := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hfac : ∀ k : ℚ → ℕ, (∀ i ∈ l, k i ≤ S) →
        poly_cleared_bounded (∏ i ∈ l, (X - Polynomial.C i) ^ k i) Dg unit_approximation_set := by
      intro k hk
      have H_product_rule := poly_cleared_bounded.height_poly_finset_prod (s := l) (D := S) (K := (2 * H) ^ S) fun i hi =>
        ((hs i hi).pow' (k i)).mono (by rw [one_mul]; exact hk i hi)
          (by rw [show (1 + 1) * H = 2 * H by ring]; exact Nat.pow_le_pow_right (by omega) (hk i hi))
      refine H_product_rule.mono ?_ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by positivity)) hle)
      calc l.card * S ≤ e * S := Nat.mul_le_mul_right _ hle
        _ ≤ Dg := by rw [h_valuation_bound_7]; unfold degree_bound_e_H; rw [← hS]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    set A := ∏ i ∈ l, (X - Polynomial.C i) ^ a i with hA
    set D := ∏ i ∈ l, (X - Polynomial.C i) ^ d i with hD
    set E := A - D with hE
    have h_poly_coeff_nonneg := hfac a fun i hi => by have := exp_nilpotent_intertiner i hi; omega
    have hD0 := hfac d fun i hi => by have := exp_nilpotent_intertiner i hi; omega
    have h_trans : poly_cleared_bounded E Dg (height_bound_e_H e H) := by rw [hK2]; exact h_poly_coeff_nonneg.sub' hD0
    have h_val_equiv : unit_approximation_set ≤ height_bound_e_H e H := by rw [hK2]; nlinarith
    have hAs := h_poly_coeff_nonneg.mono le_rfl h_val_equiv
    have hDs := hD0.mono le_rfl h_val_equiv
    have h_identity_fixes_period : poly_cleared_bounded (1 : ℚ[X]) Dg (height_bound_e_H e H) := one_bounded_height.mono (Nat.zero_le _) (by omega)
    have h_eventually_bound : A.natDegree ≤ Dg := by
      obtain ⟨m, hm, -, hz⟩ := h_poly_coeff_nonneg
      have := hz.1
      rwa [natDegree_C_mul (Nat.cast_ne_zero.mpr hm.ne')] at this
    have hcop : IsCoprime A D := by
      refine IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        rcases hdisj i hi with h0 | h0
        · rw [h0, pow_zero]
          exact isCoprime_one_left
        · rw [h0, pow_zero]
          exact isCoprime_one_right
      · exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
    have h_e4_nonzero : E ≠ 0 := sub_ne_zero.mpr kernel_nonzero_3
    obtain ⟨NE, h_ne_bound, h_bounded_valuation, cone_hypothesis⟩ := h_trans.poly_cleared_bounded_valuation
    let g : ℚ → ℚ[X] := fun i => Polynomial.C c * ∏ j ∈ l.erase i, (X - Polynomial.C j)
    have hfg : ∀ i ∈ l, f = (X - Polynomial.C i) * g i := by
      intro i hi
      have := Finset.mul_prod_erase l (fun j => X - Polynomial.C j) hi
      rw [h_def_f, ← this]
      ring
    have hgs : ∀ i ∈ l, poly_cleared_bounded (g i) e Q := fun i hi =>
      quotient_height_bound_valuation_height_bounds_5 rational_in_zmultiples_implies_zero ((hs i hi).mono he1 le_rfl) hcs (hfg i hi).symm
    choose! h_bracket_n_x h_poly_bounded h_val_bound_19 hNX using fun i (hi : i ∈ l) => (hs i hi).poly_cleared_bounded_valuation
    choose! C_valuation_submodule_constructions_5 h_valuation_submodule h_poly_cleared_valuation h_param_bound_4 using fun i (hi : i ∈ l) => (hgs i hi).poly_cleared_bounded_valuation
    set n₀ : ℕ := NE * ∏ i ∈ l, (h_bracket_n_x i * C_valuation_submodule_constructions_5 i) with n_zero_def
    have hn₀ : n₀ ≠ 0 := mul_ne_zero h_ne_bound.ne'
      (Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (h_poly_bounded i hi).ne' (h_valuation_submodule i hi).ne')
    have h_n0_bound : n₀ ≤ height_bound_e_H e H * (H * Q) ^ e := by
      have h_quotient_eq : 1 ≤ H * Q := by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < l.card)
        exact (Nat.mul_le_mul (h_poly_bounded i hi) (h_valuation_submodule i hi)).trans (Nat.mul_le_mul (h_val_bound_19 i hi) (h_poly_cleared_valuation i hi))
      refine Nat.mul_le_mul h_bounded_valuation ((Finset.prod_le_pow_card _ _ _ fun i hi =>
        Nat.mul_le_mul (h_val_bound_19 i hi) (h_poly_cleared_valuation i hi)).trans (Nat.pow_le_pow_right h_quotient_eq hle))
    have exponential_inverse_for_level_two : (2 : ℝ) ≤ l.card := by exact_mod_cast hn2
    have hle' : (l.card : ℝ) ≤ e := by exact_mod_cast hle
    have heR : (E.natDegree : ℝ) + l.card = A.natDegree + 1 := by exact_mod_cast finrank_bound
    have hR1 : (0 : ℝ) < A.natDegree + 1 := by positivity
    have h_power_ineq_2 : height_bound_property_valuation_height_bounds_5_3 F (ε / (A.natDegree + 1)) B := by
      refine number_field_bound_mono_delta h_delta_nonneg ?_ hB
      rw [h_epsilon_def, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hR : (A.natDegree : ℝ) ≤ Dg := by exact_mod_cast h_eventually_bound
      have h_pow : (variable_count_bound_valuation_height_bounds_5 e H n : ℝ) = ((n : ℝ) + 1) * ((Dg : ℝ) + 1) := by
        unfold variable_count_bound_valuation_height_bounds_5
        push_cast
        ring
      rw [h_pow]
      nlinarith [mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    have log_le_log_height : Real.log n₀ ≤ height_bound_e_H e H * (H * Q) ^ e := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n₀)
      have h2 : (n₀ : ℝ) ≤ ((height_bound_e_H e H * (H * Q) ^ e : ℕ) : ℝ) := by exact_mod_cast h_n0_bound
      push_cast at h2
      linarith
    have hCe : ((l.card : ℝ) - 1) * analytic_stratification_jets ≤ e * analytic_stratification_jets := mul_le_mul_of_nonneg_right (by linarith) h_max_nonneg
    have h_factor_e_plus_two : (e : ℝ) * analytic_stratification_jets + 2 * analytic_stratification_jets = ((e : ℝ) + 2) * analytic_stratification_jets := by ring
    intro x hfx
    rw [total_coeff_degree, hsC]
    have hh := height_nonneg_height_reduction_main_theorem x
    have hT := height_poly_nonneg f x
    have h_witt_vector_def : 0 ≤ ε * ht x := mul_nonneg hε.le hh
    by_cases h_poly_comb_prop : aeval x E = 0
    ·
      have hxH := height_bound_from_polynomial_root h_e4_nonzero h_trans F x h_poly_comb_prop
      have hB' := bounded_height_implies_bound_on_B F _ B (div_nonneg hε.le hR1.le) h_power_ineq_2
      have h1 : ((l.card : ℝ) - 1) * ht x ≤ ((l.card : ℝ) - 1) * analytic_stratification_jets :=
        mul_le_mul_of_nonneg_left hxH (by linarith)
      have h3 : (0 : ℝ) ≤ (height_bound_e_H e H : ℝ) * ((H : ℝ) * Q) ^ e := by positivity
      have h_psi_bound : ((l.card : ℝ) - 1 - ε) * ht x = ((l.card : ℝ) - 1) * ht x - ε * ht x := by ring
      rw [h_psi_bound]
      linarith
    ·
      have h_linear_map_2 : ∀ i ∈ l, aeval x f = aeval x (X - Polynomial.C i) * aeval x (g i) := by
        intro i hi
        rw [← map_mul, ← hfg i hi]
      have eval_zero_eq : ∀ i ∈ l, aeval x (X - Polynomial.C i) ≠ 0 := fun i hi =>
        left_ne_zero_of_mul (h_linear_map_2 i hi ▸ hfx)
      have hAx : aeval x A ≠ 0 := by
        rw [hA, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (eval_zero_eq i hi)
      have rep_zero_witness : aeval x D ≠ 0 := by
        rw [hD, map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i hi => by rw [map_pow]; exact pow_ne_zero _ (eval_zero_eq i hi)
      set y := aeval x A / aeval x D with hy
      have hy0 : y ≠ 0 := div_ne_zero hAx rep_zero_witness
      have hy1 : y ≠ 1 := by
        intro h
        apply h_poly_comb_prop
        rw [hE, map_sub, sub_eq_zero]
        exact (div_eq_one_iff_eq rep_zero_witness).mp h
      have hsub : ∀ v : HeightOneSpectrum (𝓞 F),
          (v.valuation F y ≠ 1 ∨ v.valuation F (y - 1) ≠ 1) →
            (1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) ∨
              (v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal) := by
        intro v boolean_component_weight
        by_contra hcon
        simp only [not_or, not_lt] at hcon
        obtain ⟨⟨hx1, hf1⟩, fourier_parity, hn1⟩ := hcon
        have hdvd : ∀ k : ℕ, k ∣ n₀ → (k : 𝓞 F) ∉ v.asIdeal := by
          rintro k ⟨m, hm⟩ hk
          apply hn1
          rw [hm, Nat.cast_mul]
          exact Ideal.mul_mem_right _ _ hk
        have house_one_le_one_house_function_and_theta_polynomials : ∀ i ∈ l, v.valuation F (aeval x (X - Polynomial.C i)) = 1 := by
          intro i hi
          have hdi : h_bracket_n_x i * C_valuation_submodule_constructions_5 i ∣ n₀ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
          have hle := hNX i hi F x v (hdvd _ (dvd_of_mul_right_dvd hdi)) hx1
          have h_valuation_bound_3 := h_param_bound_4 i hi F x v (hdvd _ (dvd_of_mul_left_dvd hdi)) hx1
          refine le_antisymm hle (hf1.trans ?_)
          rw [h_linear_map_2 i hi, map_mul]
          exact mul_le_of_le_one_right' h_valuation_bound_3
        have h_exists_poly : v.valuation F (aeval x A) = 1 := by
          rw [hA, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, house_one_le_one_house_function_and_theta_polynomials i hi, one_pow]
        have h_denominator_one : v.valuation F (aeval x D) = 1 := by
          rw [hD, map_prod, map_prod]
          exact Finset.prod_eq_one fun i hi => by rw [map_pow, map_pow, house_one_le_one_house_function_and_theta_polynomials i hi, one_pow]
        have h_theta_transformations : v.valuation F (aeval x E) = 1 :=
          le_antisymm (cone_hypothesis F x v (hdvd _ (dvd_mul_right _ _)) hx1) fourier_parity
        have hvy : v.valuation F y = 1 := by rw [hy, map_div₀, h_exists_poly, h_denominator_one, div_one]
        have h_val_gt_one : v.valuation F (y - 1) = 1 := by
          rw [hy, div_sub_one rep_zero_witness, ← map_sub, ← hE, map_div₀, h_theta_transformations, h_denominator_one, div_one]
        rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
        · exact boolean_component_weight hvy
        · exact boolean_component_weight h_val_gt_one
      have nonlattice_tuple_shift : {v : HeightOneSpectrum (𝓞 F) |
          1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1}.Finite :=
        (finite_valuations_gt_one x).union (finite_valuations_lt_one hfx)
      have h_minkowski_growth : {v : HeightOneSpectrum (𝓞 F) |
          v.valuation F (aeval x E) < 1 ∨ (n₀ : 𝓞 F) ∈ v.asIdeal}.Finite :=
        (finite_valuations_lt_one h_poly_comb_prop).union (finite_primes_containing_element_valuation_height_bounds_5 hn₀)
      have mixed_sub := sum_log_norm_subadditive_valuation_height_bounds_5 nonlattice_tuple_shift h_minkowski_growth hsub
      have second_order_expansion_identity_derivation_extension := sum_log_norm_subadditive_valuation_height_bounds_5 (finite_valuations_lt_one h_poly_comb_prop)
        (finite_primes_containing_element_valuation_height_bounds_5 hn₀) (fun v h => h)
      have h_find_spec := sum_log_norms_le_log_n_main F n₀ hn₀
      have h_normalized_height : normalized_varying_places_height y ≤ defect_sum f x + finite_height_of_element (aeval x E) + Real.log n₀ := by
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        have := div_le_div_of_nonneg_right (mixed_sub.trans (add_le_add le_rfl second_order_expansion_identity_derivation_extension)) hd
        unfold normalized_varying_places_height defect_sum finite_height_of_element
        simp only [add_div] at this
        linarith
      have hypothesis_15 := height_one_finite_height_bound F (aeval x E) h_poly_comb_prop
      have span_eps_eq_span_h := ht_ratio_main_bound isCoprime_one_right h_trans h_identity_fixes_period F x
      rw [map_one, div_one, natDegree_one, Nat.max_zero] at span_eps_eq_span_h
      have hyh := ht_ratio_main_bound hcop hAs hDs F x
      rw [← h_sign_order_bounds, max_self] at hyh
      have coprime_implies_result := h_power_ineq_2 y hy0 hy1
      have log_bound : (A.natDegree : ℝ) * ht x - analytic_stratification_jets ≤ (1 + ε / (A.natDegree + 1)) *
          (defect_sum f x + (E.natDegree : ℝ) * ht x + analytic_stratification_jets + Real.log n₀ + B) := by
        have h1 := (abs_le.mp hyh).1
        have h2 := (abs_le.mp span_eps_eq_span_h).2
        calc (A.natDegree : ℝ) * ht x - analytic_stratification_jets ≤ ht y := by linarith
          _ ≤ (1 + ε / (A.natDegree + 1)) * (normalized_varying_places_height y + B)   := coprime_implies_result
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)    (by positivity)
      have := diophantine_ineq_shift heR (div_mul_cancel₀ ε hR1.ne') (by positivity) hε hh h_max_nonneg log_bound
      have heC : (0 : ℝ) ≤ (e : ℝ) * analytic_stratification_jets := by positivity
      linarith

end valuation_height_bounds_4
