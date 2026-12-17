import Mathlib
import Proofs.ten_var_poly_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.additive_valuation_integer

section section_hyp_4

variable {K : Type} [Field K]

noncomputable def add_valuation_to_int (v : AddValuation K (WithTop ℤ)) (x : K) : ℤ := (v x).untopD 0

theorem add_valuation_to_int_coe (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    v x = (add_valuation_to_int v x : WithTop ℤ) := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hx)
  rw [add_valuation_to_int, ← hn, WithTop.untopD_coe]

theorem add_valuation_to_int_mul (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    add_valuation_to_int v (x * y) = add_valuation_to_int v x + add_valuation_to_int v y := by
  have h := v.map_mul x y
  rw [add_valuation_to_int_coe v hx, add_valuation_to_int_coe v hy, add_valuation_to_int_coe v (mul_ne_zero hx hy)] at h
  exact_mod_cast h

theorem add_valuation_to_int_one (v : AddValuation K (WithTop ℤ)) : add_valuation_to_int v 1 = 0 := by
  have h := add_valuation_to_int_coe v one_ne_zero
  rw [AddValuation.map_one] at h
  exact_mod_cast h.symm

theorem add_valuation_to_int_inv (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) :
    add_valuation_to_int v x⁻¹ = - add_valuation_to_int v x := by
  have h := add_valuation_to_int_mul v hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, add_valuation_to_int_one] at h
  omega

theorem add_valuation_to_int_pow (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    add_valuation_to_int v (x ^ n) = n * add_valuation_to_int v x := by
  induction n with
  | zero => simp [add_valuation_to_int_one]
  | succ n ih =>
    rw [pow_succ, add_valuation_to_int_mul v (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem add_valuation_to_int_div (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    add_valuation_to_int v (x / y) = add_valuation_to_int v x - add_valuation_to_int v y := by
  rw [div_eq_mul_inv, add_valuation_to_int_mul v hx (inv_ne_zero hy), add_valuation_to_int_inv v hy]
  ring

theorem add_valuation_to_int_add_lt (v : AddValuation K (WithTop ℤ)) {x y : K} (hx : x ≠ 0) (h : v x < v y) :
    x + y ≠ 0 ∧ add_valuation_to_int v (x + y) = add_valuation_to_int v x := by
  have e := AddValuation.map_add_eq_of_lt_left v h
  have hxy : x + y ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff v).mpr hx e.symm
  refine ⟨hxy, ?_⟩
  rw [add_valuation_to_int_coe v hxy, add_valuation_to_int_coe v hx] at e
  exact_mod_cast e

theorem add_valuation_to_int_unit_valuation (v : AddValuation K (WithTop ℤ)) {π : K} (h : v π = 1) :
    π ≠ 0 ∧ add_valuation_to_int v π = 1 := by
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [AddValuation.map_zero] at h
    exact WithTop.top_ne_coe h
  refine ⟨hπ, ?_⟩
  have e := add_valuation_to_int_coe v hπ
  rw [h] at e
  exact_mod_cast e.symm

theorem add_valuation_uniqueness (v1 v2 : AddValuation K (WithTop ℤ)) (h_valuation_lt_one h_pi_prop : K) (h1 : v1 h_valuation_lt_one = 1)
    (h2 : v2 h_pi_prop = 1) (H : ∀ a : K, 0 ≤ v2 a → 0 ≤ v1 a) : v1 = v2 := by
  obtain ⟨h_level_bound, e1⟩ := add_valuation_to_int_unit_valuation v1 h1
  obtain ⟨h_sum_eq_8, e2⟩ := add_valuation_to_int_unit_valuation v2 h2
  have H' : ∀ a : K, a ≠ 0 → 0 ≤ add_valuation_to_int v2 a → 0 ≤ add_valuation_to_int v1 a := by
    intro a ha h
    have := H a (by rw [add_valuation_to_int_coe v2 ha]; exact_mod_cast h)
    rw [add_valuation_to_int_coe v1 ha] at this
    exact_mod_cast this
  have P : ∀ a : K, a ≠ 0 → 0 < add_valuation_to_int v1 a → 0 < add_valuation_to_int v2 a := by
    intro a ha h
    by_contra hc
    push Not at hc
    have := H' a⁻¹ (inv_ne_zero ha) (by rw [add_valuation_to_int_inv v2 ha]; omega)
    rw [add_valuation_to_int_inv v1 ha] at this
    omega
  have Z : ∀ y : K, y ≠ 0 → add_valuation_to_int v2 y = 0 → add_valuation_to_int v1 y = 0 := by
    intro y hy h
    have a1 := H' y hy (by omega)
    have a2 := H' y⁻¹ (inv_ne_zero hy) (by rw [add_valuation_to_int_inv v2 hy]; omega)
    rw [add_valuation_to_int_inv v1 hy] at a2
    omega
  have hπi : h_pi_prop⁻¹ ≠ 0 := inv_ne_zero h_sum_eq_8
  have hr : 0 < add_valuation_to_int v2 h_valuation_lt_one := P h_valuation_lt_one h_level_bound (by omega)
  have hs : 1 ≤ add_valuation_to_int v1 h_pi_prop := by
    have h0 : 0 ≤ add_valuation_to_int v1 h_pi_prop := H' h_pi_prop h_sum_eq_8 (by omega)
    by_contra hc
    have hz : add_valuation_to_int v1 h_pi_prop = 0 := by omega
    have hx0 : h_valuation_lt_one * h_pi_prop⁻¹ ^ ((add_valuation_to_int v2 h_valuation_lt_one).toNat + 1) ≠ 0 := mul_ne_zero h_level_bound (pow_ne_zero _ hπi)
    have hpos : 0 < add_valuation_to_int v1 (h_valuation_lt_one * h_pi_prop⁻¹ ^ ((add_valuation_to_int v2 h_valuation_lt_one).toNat + 1)) := by
      rw [add_valuation_to_int_mul v1 h_level_bound (pow_ne_zero _ hπi), add_valuation_to_int_pow v1 hπi, add_valuation_to_int_inv v1 h_sum_eq_8, e1, hz]
      simp
    have h3 := P _ hx0 hpos
    rw [add_valuation_to_int_mul v2 h_level_bound (pow_ne_zero _ hπi), add_valuation_to_int_pow v2 hπi, add_valuation_to_int_inv v2 h_sum_eq_8, e2] at h3
    have h4 : ((add_valuation_to_int v2 h_valuation_lt_one).toNat : ℤ) = add_valuation_to_int v2 h_valuation_lt_one := Int.toNat_of_nonneg hr.le
    push_cast at h3
    omega
  have key : ∀ x : K, x ≠ 0 → add_valuation_to_int v1 x = add_valuation_to_int v2 x * add_valuation_to_int v1 h_pi_prop := by
    intro x hx
    rcases le_or_gt 0 (add_valuation_to_int v2 x) with hk | hk
    · have hy : x * h_pi_prop⁻¹ ^ (add_valuation_to_int v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ hπi)
      have h4 : ((add_valuation_to_int v2 x).toNat : ℤ) = add_valuation_to_int v2 x := Int.toNat_of_nonneg hk
      have := Z _ hy (by rw [add_valuation_to_int_mul v2 hx (pow_ne_zero _ hπi), add_valuation_to_int_pow v2 hπi, add_valuation_to_int_inv v2 h_sum_eq_8, e2, h4]; ring)
      rw [add_valuation_to_int_mul v1 hx (pow_ne_zero _ hπi), add_valuation_to_int_pow v1 hπi, add_valuation_to_int_inv v1 h_sum_eq_8, h4] at this
      linarith
    · have hy : x * h_pi_prop ^ (-add_valuation_to_int v2 x).toNat ≠ 0 := mul_ne_zero hx (pow_ne_zero _ h_sum_eq_8)
      have h4 : ((-add_valuation_to_int v2 x).toNat : ℤ) = -add_valuation_to_int v2 x := Int.toNat_of_nonneg (by omega)
      have := Z _ hy (by rw [add_valuation_to_int_mul v2 hx (pow_ne_zero _ h_sum_eq_8), add_valuation_to_int_pow v2 h_sum_eq_8, e2, h4]; ring)
      rw [add_valuation_to_int_mul v1 hx (pow_ne_zero _ h_sum_eq_8), add_valuation_to_int_pow v1 h_sum_eq_8, h4] at this
      linarith
  have hs1 : add_valuation_to_int v1 h_pi_prop = 1 := by
    have := key h_valuation_lt_one h_level_bound
    rw [e1] at this
    nlinarith
  refine AddValuation.ext fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [add_valuation_to_int_coe v1 hx, add_valuation_to_int_coe v2 hx, key x hx, hs1, mul_one]

theorem homogeneous_poly_delta (v1 v2 : AddValuation K (WithTop ℤ)) (h_valuation_lt_one h_pi_prop : K) (h1 : v1 h_valuation_lt_one = 1)
    (h2 : v2 h_pi_prop = 1) (kernel_nonzero : v1 ≠ v2) : ∃ x : K, x ≠ 0 ∧ add_valuation_to_int v1 x < 0 ∧ 0 < add_valuation_to_int v2 x := by
  have A : ∃ a : K, 0 ≤ v2 a ∧ v1 a < 0 := by
    by_contra hc
    push Not at hc
    exact kernel_nonzero (add_valuation_uniqueness v1 v2 h_valuation_lt_one h_pi_prop h1 h2 hc)
  have B : ∃ b : K, 0 ≤ v1 b ∧ v2 b < 0 := by
    by_contra hc
    push Not at hc
    exact kernel_nonzero (add_valuation_uniqueness v2 v1 h_pi_prop h_valuation_lt_one h2 h1 hc).symm
  obtain ⟨a, main_implication_one_holds_number_theoretic_transfer, imaginary_part_inequality⟩ := A
  obtain ⟨b, hb1, hb2⟩ := B
  have ha0 : a ≠ 0 := by rintro rfl; simp at imaginary_part_inequality
  have corollary_Q : b ≠ 0 := by rintro rfl; simp at hb2
  rw [add_valuation_to_int_coe v2 ha0] at main_implication_one_holds_number_theoretic_transfer
  rw [add_valuation_to_int_coe v1 ha0] at imaginary_part_inequality
  rw [add_valuation_to_int_coe v1 corollary_Q] at hb1
  rw [add_valuation_to_int_coe v2 corollary_Q] at hb2
  norm_cast at main_implication_one_holds_number_theoretic_transfer imaginary_part_inequality hb1 hb2
  refine ⟨a / b, div_ne_zero ha0 corollary_Q, ?_, ?_⟩ <;> rw [add_valuation_to_int_div _ ha0 corollary_Q] <;> omega

theorem field_large_sieve_bound_2 {ι : Type} [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ))
    (pi : ι → K) (hpi : ∀ j, nu j (pi j) = 1) (hinj : Function.Injective nu) (j : ι) :
    ∀ S : Finset ι, j ∉ S → ∃ x : K, x ≠ 0 ∧ add_valuation_to_int (nu j) x < 0 ∧ ∀ i ∈ S, 0 < add_valuation_to_int (nu i) x := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨hp, e⟩ := add_valuation_to_int_unit_valuation (nu j) (hpi j)
    refine ⟨(pi j)⁻¹, inv_ne_zero hp, ?_, by simp⟩
    rw [add_valuation_to_int_inv _ hp, e]
    norm_num
  | insert k S h_local_property ih =>
    intro hj
    have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha0, haj, haS⟩ := ih (fun h => hj (Finset.mem_insert_of_mem h))
    obtain ⟨b, corollary_Q, hbj, h_dim_bound⟩ :=
      homogeneous_poly_delta (nu j) (nu k) (pi j) (pi k) (hpi j) (hpi k) (fun h => hjk (hinj h))
    set n : ℕ := (∑ i ∈ S, |add_valuation_to_int (nu i) b|).toNat + 1 with hn
    have hnb : ∀ i ∈ S, -add_valuation_to_int (nu i) b < n := by
      intro i hi
      have h1 : |add_valuation_to_int (nu i) b| ≤ ∑ i ∈ S, |add_valuation_to_int (nu i) b| :=
        Finset.single_le_sum (f := fun i => |add_valuation_to_int (nu i) b|) (fun i _ => abs_nonneg _) hi
      have h2 : (∑ i ∈ S, |add_valuation_to_int (nu i) b|) ≤ ((∑ i ∈ S, |add_valuation_to_int (nu i) b|).toNat : ℤ) :=
        Int.self_le_toNat _
      have h3 := neg_abs_le (add_valuation_to_int (nu i) b)
      rw [hn]
      push_cast
      linarith
    have hn1 : (1 : ℤ) ≤ n := by rw [hn]; push_cast; omega
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
    by_cases hka : 0 ≤ add_valuation_to_int (nu k) a
    · refine ⟨a ^ n * b, mul_ne_zero han corollary_Q, ?_, ?_⟩
      · rw [add_valuation_to_int_mul _ han corollary_Q, add_valuation_to_int_pow _ ha0]
        nlinarith
      · intro i hi
        rw [add_valuation_to_int_mul _ han corollary_Q, add_valuation_to_int_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · nlinarith
        · have := haS i hi
          have := hnb i hi
          nlinarith
    · push Not at hka
      have tower_one_lower_bound : ∀ i, add_valuation_to_int (nu i) a < 0 → a ^ n + 1 ≠ 0 ∧ add_valuation_to_int (nu i) (a ^ n + 1) = n * add_valuation_to_int (nu i) a := by
        intro i hi
        have hlt : nu i (a ^ n) < nu i 1 := by
          rw [AddValuation.map_one, add_valuation_to_int_coe _ han, add_valuation_to_int_pow _ ha0]
          exact_mod_cast (by nlinarith : (n : ℤ) * add_valuation_to_int (nu i) a < 0)
        obtain ⟨h1, h2⟩ := add_valuation_to_int_add_lt (nu i) han hlt
        exact ⟨h1, by rw [h2, add_valuation_to_int_pow _ ha0]⟩
      have small : ∀ i ∈ S, add_valuation_to_int (nu i) (a ^ n + 1) = 0 := by
        intro i hi
        have hlt : nu i 1 < nu i (a ^ n) := by
          rw [AddValuation.map_one, add_valuation_to_int_coe _ han, add_valuation_to_int_pow _ ha0]
          have := haS i hi
          exact_mod_cast (by nlinarith : (0 : ℤ) < n * add_valuation_to_int (nu i) a)
        obtain ⟨_, h2⟩ := add_valuation_to_int_add_lt (nu i) one_ne_zero hlt
        rw [add_comm, h2, add_valuation_to_int_one]
      obtain ⟨moller_character_formula, hdj⟩ := tower_one_lower_bound j haj
      have hdk := (tower_one_lower_bound k hka).2
      refine ⟨a ^ n * b / (a ^ n + 1), div_ne_zero (mul_ne_zero han corollary_Q) moller_character_formula, ?_, ?_⟩
      · rw [add_valuation_to_int_div _ (mul_ne_zero han corollary_Q) moller_character_formula, add_valuation_to_int_mul _ han corollary_Q, add_valuation_to_int_pow _ ha0, hdj]
        linarith
      · intro i hi
        rw [add_valuation_to_int_div _ (mul_ne_zero han corollary_Q) moller_character_formula, add_valuation_to_int_mul _ han corollary_Q, add_valuation_to_int_pow _ ha0]
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [hdk]; linarith
        · rw [small i hi]
          have := haS i hi
          have := hnb i hi
          nlinarith

end section_hyp_4

end elliptic_torsion_conjecture.X.additive_valuation_integer

namespace elliptic_torsion_conjecture.X.additive_valuation_integer

section Poly

open Polynomial

variable {entropy_bound_function K : Type} [Field entropy_bound_function] [Field K] [Algebra entropy_bound_function K]

theorem valuation_nonneg_on_polynomial_eval_additive_valuation_integer (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : entropy_bound_function, c ≠ 0 → v (algebraMap entropy_bound_function K c) = 0) (hs : 0 ≤ v σ) (p : entropy_bound_function[X]) :
    0 ≤ v (aeval σ p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) (v.map_add _ _)
  | monomial n a =>
    rw [aeval_monomial, AddValuation.map_mul, AddValuation.map_pow]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [h0 a ha, zero_add]; exact nsmul_nonneg hs n

theorem valuation_zero_on_coprime_eval (σ : K) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : entropy_bound_function, c ≠ 0 → v (algebraMap entropy_bound_function K c) = 0) (hs : 0 ≤ v σ) {q f : entropy_bound_function[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (hf : ¬ q ∣ f) : v (aeval σ f) = 0 := by
  obtain ⟨u, w, huw⟩ := (hq.coprime_iff_not_dvd).mpr hf
  have e := congrArg (aeval σ) huw
  rw [map_add, map_mul, map_mul, map_one] at e
  refine le_antisymm ?_ (valuation_nonneg_on_polynomial_eval_additive_valuation_integer σ v h0 hs f)
  by_contra hlt
  push Not at hlt
  have h1 : 0 < v (aeval σ u * aeval σ q) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hqv (le_add_of_nonneg_left (valuation_nonneg_on_polynomial_eval_additive_valuation_integer σ v h0 hs u))
  have h2 : 0 < v (aeval σ w * aeval σ f) := by
    rw [v.map_mul]
    exact lt_of_lt_of_le hlt (le_add_of_nonneg_left (valuation_nonneg_on_polynomial_eval_additive_valuation_integer σ v h0 hs w))
  have h3 := v.map_lt_add h1 h2
  rw [e, v.map_one] at h3
  exact lt_irrefl _ h3

theorem transcendental_aeval_nonzero_additive_valuation_integer {σ : K} (pred_trace : Transcendental entropy_bound_function σ) {p : entropy_bound_function[X]} (hp : p ≠ 0) :
    aeval σ p ≠ 0 := fun h => hp (transcendental_iff.mp pred_trace p h)

theorem valuation_power_formula_additive_valuation_integer (σ : K) (pred_trace : Transcendental entropy_bound_function σ) (v : AddValuation K (WithTop ℤ))
    (h0 : ∀ c : entropy_bound_function, c ≠ 0 → v (algebraMap entropy_bound_function K c) = 0) (hs : 0 ≤ v σ) {q : entropy_bound_function[X]}
    (hq : Irreducible q) (hqv : 0 < v (aeval σ q)) (n : ℕ) {f1 : entropy_bound_function[X]} (hf1 : f1 ≠ 0)
    (hnd : ¬ q ∣ f1) : add_valuation_to_int v (aeval σ (q ^ n * f1)) = n * add_valuation_to_int v (aeval σ q) := by
  have zero_character_bounded_denominator := transcendental_aeval_nonzero_additive_valuation_integer pred_trace hq.ne_zero
  have rational_in_zmultiples_implies_zero := transcendental_aeval_nonzero_additive_valuation_integer pred_trace hf1
  rw [map_mul, map_pow, add_valuation_to_int_mul v (pow_ne_zero _ zero_character_bounded_denominator) rational_in_zmultiples_implies_zero, add_valuation_to_int_pow v zero_character_bounded_denominator]
  have h := valuation_zero_on_coprime_eval σ v h0 hs hq hqv hnd
  rw [add_valuation_to_int_coe v rational_in_zmultiples_implies_zero] at h
  have h' : add_valuation_to_int v (aeval σ f1) = 0 := by exact_mod_cast h
  rw [h', add_zero]

theorem positive_valuation_implies_positive_additive (v : AddValuation K (WithTop ℤ)) {x : K} (hx : x ≠ 0) (h : 0 < v x) :
    0 < add_valuation_to_int v x := by
  rw [add_valuation_to_int_coe v hx] at h
  exact_mod_cast h

theorem valuation_nonneg_transfer (σ : K) (pred_trace : Transcendental entropy_bound_function σ) (v1 v2 : AddValuation K (WithTop ℤ))
    (height_zero_one_bound_2 : ∀ c : entropy_bound_function, c ≠ 0 → v1 (algebraMap entropy_bound_function K c) = 0) (hs1 : 0 ≤ v1 σ)
    (h_height_bound_25 : ∀ c : entropy_bound_function, c ≠ 0 → v2 (algebraMap entropy_bound_function K c) = 0) (pfaffian_as_determinant_of_submatrix : 0 ≤ v2 σ) {q : entropy_bound_function[X]}
    (hq : Irreducible q) (integral_valued_implies_bounded_denominator : 0 < v1 (aeval σ q)) (norm_inv_two_rat_le_one : 0 < v2 (aeval σ q)) {c : K}
    (hc : c ∈ IntermediateField.adjoin entropy_bound_function {σ}) (h : 0 ≤ v1 c) : 0 ≤ v2 c := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := entropy_bound_function) c).mp hc
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  obtain ⟨a, r1, hra, rfl⟩ := WfDvdMonoid.max_power_factor hr hq
  obtain ⟨b, s1, quadratic_form_bound_by_rank, rfl⟩ := WfDvdMonoid.max_power_factor hs hq
  have hr1 : r1 ≠ 0 := by rintro rfl; exact hra (dvd_zero _)
  have h_s1_ne_zero : s1 ≠ 0 := by rintro rfl; exact quadratic_form_bound_by_rank (dvd_zero _)
  have hR := transcendental_aeval_nonzero_additive_valuation_integer pred_trace hr
  have hS := transcendental_aeval_nonzero_additive_valuation_integer pred_trace hs
  have zero_character_bounded_denominator := transcendental_aeval_nonzero_additive_valuation_integer pred_trace hq.ne_zero
  have e1 := positive_valuation_implies_positive_additive v1 zero_character_bounded_denominator integral_valued_implies_bounded_denominator
  have e2 := positive_valuation_implies_positive_additive v2 zero_character_bounded_denominator norm_inv_two_rat_le_one
  rw [add_valuation_to_int_coe v1 (div_ne_zero hR hS), add_valuation_to_int_div v1 hR hS,
    valuation_power_formula_additive_valuation_integer σ pred_trace v1 height_zero_one_bound_2 hs1 hq integral_valued_implies_bounded_denominator a hr1 hra,
    valuation_power_formula_additive_valuation_integer σ pred_trace v1 height_zero_one_bound_2 hs1 hq integral_valued_implies_bounded_denominator b h_s1_ne_zero quadratic_form_bound_by_rank] at h
  rw [add_valuation_to_int_coe v2 (div_ne_zero hR hS), add_valuation_to_int_div v2 hR hS,
    valuation_power_formula_additive_valuation_integer σ pred_trace v2 h_height_bound_25 pfaffian_as_determinant_of_submatrix hq norm_inv_two_rat_le_one a hr1 hra,
    valuation_power_formula_additive_valuation_integer σ pred_trace v2 h_height_bound_25 pfaffian_as_determinant_of_submatrix hq norm_inv_two_rat_le_one b h_s1_ne_zero quadratic_form_bound_by_rank]
  have h' : (0 : ℤ) ≤ a * add_valuation_to_int v1 (aeval σ q) - b * add_valuation_to_int v1 (aeval σ q) := by exact_mod_cast h
  have hab : (b : ℤ) ≤ a := by
    by_contra hc
    push Not at hc
    nlinarith
  have : (0 : ℤ) ≤ a * add_valuation_to_int v2 (aeval σ q) - b * add_valuation_to_int v2 (aeval σ q) := by nlinarith
  exact_mod_cast this

end Poly

end elliptic_torsion_conjecture.X.additive_valuation_integer

namespace elliptic_torsion_conjecture.X.additive_valuation_integer

section Count

open Polynomial

variable {entropy_bound_function K : Type} [Field entropy_bound_function] [Field K] [Algebra entropy_bound_function K]

theorem valuation_zero_on_product (σ : K) (v : AddValuation K (WithTop ℤ)) (s : Multiset entropy_bound_function[X])
    (h : ∀ q ∈ s, v (aeval σ q) = 0) : v (aeval σ s.prod) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, map_mul, v.map_mul, h a (Multiset.mem_cons_self _ _),
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)), add_zero]

theorem card_bound_by_finrank (σ : K) (pred_trace : Transcendental entropy_bound_function σ)
    [FiniteDimensional (IntermediateField.adjoin entropy_bound_function {σ}) K]
    {ι : Type} [Fintype ι] [DecidableEq ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K)
    (hP : ∀ j, elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := entropy_bound_function) σ (nu j) (pi j)) (hinj : Function.Injective nu)
    {q : entropy_bound_function[X]} (hq : Irreducible q) (G : Finset ι) (hG : ∀ j ∈ G, 0 < nu j (aeval σ q)) :
    G.card ≤ Module.finrank (IntermediateField.adjoin entropy_bound_function {σ}) K := by
  classical
  set L := IntermediateField.adjoin entropy_bound_function {σ} with hL
  have hx : ∀ j, ∃ x : K, x ≠ 0 ∧ add_valuation_to_int (nu j) x < 0 ∧
      ∀ i ∈ Finset.univ.erase j, 0 < add_valuation_to_int (nu i) x :=
    fun j => field_large_sieve_bound_2 nu pi (fun j => (hP j).2.2) hinj j _ (Finset.notMem_erase j _)
  choose x hx0 hxj hxi using hx
  have li : LinearIndependent L (fun j : G => x j.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    set T := Finset.univ.filter (fun i : G => g i ≠ 0) with hT
    obtain ⟨ring_int_embedding, h_min_valuation, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image T (fun i => add_valuation_to_int (nu j.1) (g i : K))
      ⟨j, by simp [hT, hj]⟩
    have ring_emb_ne_zero : g ring_int_embedding ≠ 0 := (Finset.mem_filter.mp h_min_valuation).2
    have g_ne_zero_2 : (g ring_int_embedding : K) ≠ 0 := by simpa using ring_emb_ne_zero
    have h_deg : ∀ i : G, 0 ≤ nu ring_int_embedding.1 ((g i : K) / (g ring_int_embedding : K)) := by
      intro i
      by_cases hgi : g i = 0
      · simp [hgi]
      have h_g_ne_zero : (g i : K) ≠ 0 := by simpa using hgi
      have hmi := exists_orthogonal_nilpotent_element i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩)
      have h1 : 0 ≤ nu j.1 ((g i : K) / (g ring_int_embedding : K)) := by
        rw [add_valuation_to_int_coe _ (div_ne_zero h_g_ne_zero g_ne_zero_2), add_valuation_to_int_div _ h_g_ne_zero g_ne_zero_2]
        exact_mod_cast sub_nonneg.mpr hmi
      exact valuation_nonneg_transfer σ pred_trace (nu j.1) (nu ring_int_embedding.1) (hP j.1).1 (hP j.1).2.1 (hP ring_int_embedding.1).1
        (hP ring_int_embedding.1).2.1 hq (hG j.1 j.2) (hG ring_int_embedding.1 ring_int_embedding.2) (L.div_mem (g i).2 (g ring_int_embedding).2) h1
    have sum_abs_nonneg : ∑ i : G, (g i : K) * x i.1 = 0 := by
      simpa [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
    have hsum : ∑ i : G, ((g i : K) / (g ring_int_embedding : K)) * x i.1 = 0 := by
      calc ∑ i : G, ((g i : K) / (g ring_int_embedding : K)) * x i.1
          = (g ring_int_embedding : K)⁻¹ * ∑ i : G, (g i : K) * x i.1 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [div_eq_mul_inv]
            ring
        _ = 0 := by rw [sum_abs_nonneg, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ring_int_embedding), div_self g_ne_zero_2, one_mul] at hsum
    have hneg : nu ring_int_embedding.1 (x ring_int_embedding.1) < 0 := by
      rw [add_valuation_to_int_coe _ (hx0 ring_int_embedding.1)]
      exact_mod_cast hxj ring_int_embedding.1
    have hlt : nu ring_int_embedding.1 (x ring_int_embedding.1) <
        nu ring_int_embedding.1 (∑ i ∈ Finset.univ.erase ring_int_embedding, ((g i : K) / (g ring_int_embedding : K)) * x i.1) := by
      apply AddValuation.map_lt_sum _ ((AddValuation.ne_top_iff _).mpr (hx0 ring_int_embedding.1))
      intro i hi
      have hij : i.1 ≠ ring_int_embedding.1 := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
      rw [AddValuation.map_mul]
      have hpos : 0 < nu ring_int_embedding.1 (x i.1) := by
        rw [add_valuation_to_int_coe _ (hx0 i.1)]
        exact_mod_cast hxi i.1 ring_int_embedding.1 (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      calc nu ring_int_embedding.1 (x ring_int_embedding.1) < 0 := hneg
        _ < nu ring_int_embedding.1 (x i.1) := hpos
        _ ≤ _ := le_add_of_nonneg_left (h_deg i)
    have e := AddValuation.map_add_eq_of_lt_left _ hlt
    rw [hsum, AddValuation.map_zero] at e
    exact (AddValuation.ne_top_iff _).mpr (hx0 ring_int_embedding.1) e.symm
  have := li.fintype_card_le_finrank
  simpa using this

theorem transcendental_valuation_cardinality_bound : elliptic_torsion_conjecture.X.transcendental_valuation_cardinality := by
  intro entropy_bound_function K _ _ _ _ σ pred_trace hfin N ρ diagonal_twist hN total_coeff_degree hρ ι _ nu pi hinj hP hpos
  classical
  set T := (UniqueFactorizationMonoid.normalizedFactors N).toFinset with hT
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hN
  have hex : ∀ j, ∃ q ∈ T, 0 < nu j (aeval σ q) := by
    intro j
    by_contra hc
    push Not at hc
    have hz : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors N, nu j (aeval σ q) = 0 :=
      fun q hq => le_antisymm (hc q (Multiset.mem_toFinset.mpr hq))
        (valuation_nonneg_on_polynomial_eval_additive_valuation_integer σ (nu j) (hP j).1 (hP j).2.1 q)
    have H_product_rule := valuation_zero_on_product σ (nu j) _ hz
    obtain ⟨r, hr, cramer_rule_det⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hu0 : nu j (aeval σ (u : entropy_bound_function[X])) = 0 := by
      rw [← cramer_rule_det, aeval_C]
      exact (hP j).1 r hr.ne_zero
    have h := hpos j
    rw [← hu, map_mul, AddValuation.map_mul, H_product_rule, hu0, add_zero] at h
    exact lt_irrefl _ h
  choose f h_exists_28 h_finrank_nonneg using hex
  have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := T) (f := f)
    (fun j _ => h_exists_28 j)
  have h_fiber_bound_5 : ∀ q ∈ T, (Finset.univ.filter (fun j => f j = q)).card ≤ ρ := by
    intro q hq
    refine (card_bound_by_finrank σ pred_trace nu pi hP hinj
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q (Multiset.mem_toFinset.mp hq))
      _ ?_).trans hρ
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact h_finrank_nonneg j
  have h_continuous_4 : T.card ≤ diagonal_twist := by
    refine (Multiset.toFinset_card_le _).trans (le_trans ?_ total_coeff_degree)
    have h_deriv_degree_le : N.natDegree = (Multiset.map Polynomial.natDegree
        (UniqueFactorizationMonoid.normalizedFactors N)).sum := by
      rw [← Polynomial.natDegree_multiset_prod _
        (UniqueFactorizationMonoid.zero_notMem_normalizedFactors N)]
      exact Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_eq_degree_of_associated ⟨u, hu⟩).symm
    rw [h_deriv_degree_le]
    have := Multiset.card_nsmul_le_sum
      (s := Multiset.map Polynomial.natDegree (UniqueFactorizationMonoid.normalizedFactors N))
      (a := 1) (by
        intro d hd
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos)
    simpa using this
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ = _ := hcard
    _ ≤ T.card • ρ := Finset.sum_le_card_nsmul _ _ _ h_fiber_bound_5
    _ ≤ diagonal_twist * ρ := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h_continuous_4

end Count

end elliptic_torsion_conjecture.X.additive_valuation_integer

namespace elliptic_torsion_conjecture.X

theorem transcendental_valuation_cardinality_main : transcendental_valuation_cardinality := additive_valuation_integer.transcendental_valuation_cardinality_bound

end elliptic_torsion_conjecture.X
