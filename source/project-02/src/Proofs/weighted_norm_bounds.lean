module
public import Proofs.smallness_dual_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
namespace weighted_norm_and_determinant_bounds
open Matrix Height Real bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
open Fintype (card)

theorem prime_indicator_multiplicative (hP : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (r s : ℚ) :
    weighted_norm_adelic_transcendence_setup w (r * s) = weighted_norm_adelic_transcendence_setup w r * weighted_norm_adelic_transcendence_setup w s := by
  simp only [← hP.1]
  exact map_mul _ _ _

theorem valuation_nonneg_derivation_lift_properties (hP : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (r : ℚ) : 0 ≤ weighted_norm_adelic_transcendence_setup w r := by
  rw [← hP.1]
  exact (var_selector w).nonneg r

theorem abs_val_pos_of_ne_zero (hP : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) {r : ℚ} (hr : r ≠ 0) : 0 < weighted_norm_adelic_transcendence_setup w r := by
  rw [← hP.1]
  exact (var_selector w).pos hr

theorem weighted_norm_neg_eq (hP : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) (r : ℚ) : weighted_norm_adelic_transcendence_setup w (-r) = weighted_norm_adelic_transcendence_setup w r := by
  rw [← hP.1, ← hP.1, map_neg_eq_map]

theorem height_zero_linear_form_height_main (hP : main_hypotheses_bundle_main_approximation_theorem) (w : Option Nat.Primes) : weighted_norm_adelic_transcendence_setup w 0 = 0 := by
  rw [← hP.1]
  exact map_zero _

theorem sup_bound_single_element {ι : Type} [Fintype ι] (w : Option Nat.Primes) (x : ι → ℚ) (a : ι) :
    weighted_norm_adelic_transcendence_setup w (x a) ≤ ⨆ b, weighted_norm_adelic_transcendence_setup w (x b) :=
  le_ciSup (f := fun b => weighted_norm_adelic_transcendence_setup w (x b)) (Set.finite_range fun b => weighted_norm_adelic_transcendence_setup w (x b)).bddAbove a

theorem sup_mul_scalar (hP : main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Fintype ι] (w : Option Nat.Primes) (c : ℚ) (x : ι → ℚ) :
    ⨆ a, weighted_norm_adelic_transcendence_setup w (c * x a) = weighted_norm_adelic_transcendence_setup w c * ⨆ a, weighted_norm_adelic_transcendence_setup w (x a) := by
  simp_rw [prime_indicator_multiplicative hP]
  exact (Real.mul_iSup_of_nonneg (valuation_nonneg_derivation_lift_properties hP w c) _).symm

theorem sup_pos_nonzero (hP : main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Fintype ι] (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) :
    0 < ⨆ a, weighted_norm_adelic_transcendence_setup w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (abs_val_pos_of_ne_zero hP w ha).trans_le (sup_bound_single_element w x a)

theorem exists_integer_scaling_gcd_one {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with hd_def
  have hD : (D : ℚ) ≠ 0 := by
    rw [hd_def]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have gcd_ne_zero : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

theorem sup_padic_primitive_integer {ι : Type} [Fintype ι] [Nonempty ι] (q : Nat.Primes) {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ⨆ a, weighted_norm_adelic_transcendence_setup (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, weighted_norm_adelic_transcendence_setup (some q) (y a : ℚ) ≤ 1 := fun a => by
    show ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle) ((le_of_eq ?_).trans (sup_bound_single_element (some q) (fun b => (y b : ℚ)) a))
  show (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

theorem sum_log_sup_eq_log_max_abs {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, weighted_norm_adelic_transcendence_setup w (y a : ℚ)) = log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    show |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [sup_padic_primitive_integer q hy, log_one]

theorem finite_support_log_sup_of_values (hP : main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => log (⨆ a, weighted_norm_adelic_transcendence_setup w (x a))).Finite := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_smul_eq_2, hy⟩ := exists_integer_scaling_gcd_one hx
  have hfin := (hP.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, weighted_norm_adelic_transcendence_setup (some q) (c * x a) = 1 := by
    rw [← sup_padic_primitive_integer q hy]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, h_smul_eq_2]
    rfl
  rw [sup_mul_scalar hP] at h1
  have hpos := abs_val_pos_of_ne_zero hP (some q) hc
  have hc1 : weighted_norm_adelic_transcendence_setup (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (weighted_norm_adelic_transcendence_setup (some q) c) 1 with h | h | h
    · exact absurd this (log_neg hpos h).ne
    · exact h
    · exact absurd this (log_pos h).ne'
  rw [hc1, one_mul] at h1
  show log (⨆ a, weighted_norm_adelic_transcendence_setup (some q) (x a)) = 0
  rw [h1, log_one]

theorem sum_log_sup_eq_logHeight (hP : main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Fintype ι] {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, log (⨆ a, weighted_norm_adelic_transcendence_setup w (x a)) = logHeight x := by
  classical
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, h_smul_eq_2, hy⟩ := exists_integer_scaling_gcd_one hx
  obtain ⟨hfin, hsum, -⟩ := hP.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [h_smul_eq_2]; rfl
  have existence_special_eigenvector : ∀ w : Option Nat.Primes,
      log (⨆ a, weighted_norm_adelic_transcendence_setup w (x a)) = log (⨆ a, weighted_norm_adelic_transcendence_setup w (y a : ℚ)) - log (weighted_norm_adelic_transcendence_setup w c) := by
    intro w
    have : ⨆ a, weighted_norm_adelic_transcendence_setup w (y a : ℚ) = weighted_norm_adelic_transcendence_setup w c * ⨆ a, weighted_norm_adelic_transcendence_setup w (x a) := by
      rw [← sup_mul_scalar hP]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, log_mul (abs_val_pos_of_ne_zero hP w hc).ne' (sup_pos_nonzero hP w hx).ne']
    ring
  have y_ne_zero_2 : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [existence_special_eigenvector]
  rw [finsum_sub_distrib (finite_support_log_sup_of_values hP y_ne_zero_2) hfin, hsum, sub_zero, sum_log_sup_eq_log_max_abs hy,
    ← logHeight_smul_eq_logHeight x hc, h_smul_eq_2, Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

theorem det_bound_general {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) {s : ℝ}
    (hs : ∀ (f : Equiv.Perm n → ℚ) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ s * M)
    (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ s * ∏ j, m j := by
  rw [Matrix.det_apply]
  refine hs _ _ (Finset.prod_nonneg fun j _ => hm j) fun σ => ?_
  have : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
  rw [this]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hA _ _

theorem det_bound_factorial {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ) (A : Matrix n n ℚ)
    (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ (card n).factorial * ∏ j, m j := by
  refine det_bound_general v (fun f M _ hf => ?_) A m hm hA
  calc v (∑ σ, f σ) ≤ ∑ σ, v (f σ) := AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _σ : Equiv.Perm n, M := Finset.sum_le_sum fun σ _ => hf σ
    _ = (card n).factorial * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem det_bound_nonarchimedean_weighted_norm_and_determinant_bounds {n : Type} [Fintype n] [DecidableEq n] (v : AbsoluteValue ℚ ℝ)
    (frame_derivative_formula : IsNonarchimedean v) (A : Matrix n n ℚ) (m : n → ℝ) (hm : ∀ j, 0 ≤ m j) (hA : ∀ a j, v (A a j) ≤ m j) :
    v A.det ≤ ∏ j, m j := by
  have := det_bound_general v (s := 1) (fun f M hM hf => by
    rw [one_mul]
    exact Finset.sum_induction f (fun y => v y ≤ M) (fun a b ha hb => (frame_derivative_formula a b).trans (max_le ha hb))
      (by simpa using hM) fun σ _ => hf σ) A m hm hA
  rwa [one_mul] at this

theorem padic_norm_le_one_nonneg_val_padic_norm_log_bounds (q : Nat.Primes) {r : ℚ} (h : 0 ≤ padicValRat q r) : padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast q.2.one_lt.le) (by omega)

theorem padic_norm_mul_le (q : Nat.Primes) {c : ℚ} (h : 0 ≤ padicValRat q (q * c)) :
    padicNorm q c ≤ q := by
  have := Fact.mk q.2
  have h1 := padic_norm_le_one_nonneg_val_padic_norm_log_bounds q h
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at h1
  have hq : (0 : ℚ) < q := by exact_mod_cast q.2.pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at h1

theorem log_padic_lower_bound (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : weighted_norm_adelic_transcendence_setup (some q) r ≠ 1) :
    log (q : ℕ) ≤ |log (weighted_norm_adelic_transcendence_setup (some q) r)| := by
  have frame_derivative_formula : padicValRat q r ≠ 0 := by
    intro h0
    apply h1
    show ((padicNorm q r : ℚ) : ℝ) = 1
    rw [padicNorm.eq_zpow_of_nonzero hr, h0]
    simp
  have habs : weighted_norm_adelic_transcendence_setup (some q) r = ((q : ℕ) : ℝ) ^ (-padicValRat q r) := by
    show ((padicNorm q r : ℚ) : ℝ) = _
    rw [padicNorm.eq_zpow_of_nonzero hr]
    push_cast
    rfl
  have hq : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hlq : 0 ≤ log (q : ℕ) := log_nonneg (by exact_mod_cast q.2.one_lt.le)
  rw [habs, Real.log_zpow, abs_mul, abs_of_nonneg hlq]
  have : (1 : ℝ) ≤ |((-padicValRat q r : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (neg_ne_zero.mpr frame_derivative_formula)
  nlinarith

theorem eq_padic_norm (q : Nat.Primes) (r : ℚ) : weighted_norm_adelic_transcendence_setup (some q) r = ((padicNorm q r : ℚ) : ℝ) := rfl

theorem padic_val_zero_iff_unit (q : Nat.Primes) {r : ℚ} (hr : r ≠ 0) (h1 : weighted_norm_adelic_transcendence_setup (some q) r = 1) :
    padicValRat q r = 0 := by
  by_contra frame_derivative_formula
  have := log_padic_lower_bound q hr (fun h => ?_)
  · rw [h1, log_one, abs_zero] at this
    exact absurd this (not_le.mpr (log_pos (by exact_mod_cast q.2.one_lt)))
  · rw [eq_padic_norm, padicNorm.eq_zpow_of_nonzero hr] at h
    have hq : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
    push_cast at h
    exact frame_derivative_formula (neg_eq_zero.mp ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').mp h))

def lift_scale_factor (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ) (w : Option Nat.Primes) : ℝ :=
  w.elim (log (card κ).factorial + Λ) (fun _ => 0) + ∑ l, |log (weighted_norm_adelic_transcendence_setup w (x l))|

theorem det_weight_bound (hP : main_hypotheses_bundle_main_approximation_theorem) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {x : ι → ℚ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hx : ∀ l, x l ≠ 0) (I : κ → ι) (w : Option Nat.Primes) (R : Matrix κ ι ℚ)
    (hR : ∀ a, witt_coefficient_filter_condition w 1 x (R a)) (b : Option κ) (A : Matrix κ κ ℚ)
    (h_det_bound_2 : ∀ a j, b ≠ some j → A a j = R a (I j) / x (I j))
    (h_rho_short : ∀ a j, b = some j → weighted_norm_adelic_transcendence_setup w (A a j) ≤ w.elim (exp Λ) fun _ => 1) :
    weighted_norm_adelic_transcendence_setup w A.det ≤ exp (lift_scale_factor κ x Λ w) := by
  have l_pos : 0 ≤ ∑ l, |log (weighted_norm_adelic_transcendence_setup w (x l))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases w with _ | q
  · rw [← hP.1]
    have det_bound_divisibility := det_bound_factorial (var_selector none) A (fun j => if b = some j then exp Λ else 1)
      (fun j => by split_ifs <;> positivity) fun a j => by
        rw [hP.1]
        split_ifs with h
        · exact h_rho_short a j h
        · rw [h_det_bound_2 a j h]
          exact hR a (I j)
    have H_product_rule : ∏ j, (if b = some j then exp Λ else 1) ≤ exp Λ := by
      rcases b with _ | ring_int_embedding
      · simp [one_le_exp hΛ]
      · simp [Finset.prod_ite_eq]
    calc var_selector none A.det ≤ _ := det_bound_divisibility
      _ ≤ (card κ).factorial * exp Λ := mul_le_mul_of_nonneg_left H_product_rule (by positivity)
      _ = exp (log (card κ).factorial + Λ) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ exp (lift_scale_factor κ x Λ none) := exp_le_exp.mpr (by simp only [lift_scale_factor, Option.elim]; linarith)
  · have := Fact.mk q.2
    have hR' : ∀ a, bounded_height_framework.One.padic_valuation_condition q x (R a) := hR
    choose c hc using hR'
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
    by_cases cone_satisfaction : ∀ l, weighted_norm_adelic_transcendence_setup (some q) (x l) = 1
    · have cons_le_sum_pairs : ∀ l, padicValRat q (x l) = 0 := fun l => padic_val_zero_iff_unit q (hx l) (cone_satisfaction l)
      rw [← hP.1]
      have det_bound_divisibility := det_bound_nonarchimedean_weighted_norm_and_determinant_bounds (var_selector (some q)) (hP.2.1 q) A (fun _ => 1) (fun _ => zero_le_one)
        fun a j => by
          rw [hP.1]
          by_cases h : b = some j
          · simpa using h_rho_short a j h
          · rw [h_det_bound_2 a j h, eq_padic_norm]
            have := padic_norm_le_one_nonneg_val_padic_norm_log_bounds q ((hc a).2 (I j))
            rw [cons_le_sum_pairs, Int.cast_zero, mul_zero, sub_zero] at this
            exact_mod_cast this
      calc var_selector (some q) A.det ≤ _ := det_bound_divisibility
        _ = 1 := Finset.prod_const_one
        _ ≤ exp (lift_scale_factor κ x Λ (some q)) := one_le_exp (by simp only [lift_scale_factor, Option.elim]; linarith)
    · push Not at cone_satisfaction
      obtain ⟨relative_measure_of_cell_submodule, h_last_bound⟩ := cone_satisfaction
      set n : κ → ℚ := fun j => if b = some j then 0 else (padicValRat q (x (I j)) : ℚ) with hn
      set Z : Matrix κ κ ℚ := Matrix.of fun a j => A a j - c a * n j with morphism_evaluation_at_points
      have hA : A = Z - replicateCol Unit c * -(replicateRow Unit n) := by
        ext a j
        simp [morphism_evaluation_at_points, Matrix.mul_apply]
      have det_bound_divisibility : A.det = (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z).det := by
        rw [det_fromBlocks_one₁₁, ← hA]
      have hn1 : ∀ j, weighted_norm_adelic_transcendence_setup (some q) (n j) ≤ 1 := fun j => by
        by_cases h : b = some j
        · simp [hn, h, height_zero_linear_form_height_main hP]
        · simp only [hn, h, ite_false]
          rw [eq_padic_norm]
          exact_mod_cast padicNorm.of_int _
      have jac_det_field : ∀ a j, weighted_norm_adelic_transcendence_setup (some q) (Z a j) ≤ 1 := fun a j => by
        by_cases h : b = some j
        · have : Z a j = A a j := by simp [morphism_evaluation_at_points, hn, h]
          rw [this]
          simpa using h_rho_short a j h
        · have : Z a j = R a (I j) / x (I j) - c a * padicValRat q (x (I j)) := by simp [morphism_evaluation_at_points, hn, h, h_det_bound_2 a j h]
          rw [this, eq_padic_norm]
          exact_mod_cast padic_norm_le_one_nonneg_val_padic_norm_log_bounds q ((hc a).2 (I j))
      have hc1 : ∀ a, weighted_norm_adelic_transcendence_setup (some q) (c a) ≤ (q : ℕ) := fun a => by
        rw [eq_padic_norm]
        exact_mod_cast padic_norm_mul_le q (hc a).1
      rw [det_bound_divisibility, ← hP.1]
      have hb := det_bound_nonarchimedean_weighted_norm_and_determinant_bounds (var_selector (some q)) (hP.2.1 q)
        (fromBlocks (1 : Matrix Unit Unit ℚ) (-(replicateRow Unit n)) (replicateCol Unit c) Z) (Sum.elim (fun _ => ((q : ℕ) : ℝ)) fun _ => 1)
        (by rintro (_ | _) <;> simp) fun a j => by
          rw [hP.1]
          rcases a with ⟨⟩ | a <;> rcases j with ⟨⟩ | j
          · simpa [eq_padic_norm] using integral_valued_implies_bounded_denominator
          · simpa [weighted_norm_neg_eq hP] using hn1 j
          · simpa using hc1 a
          · simpa using jac_det_field a j
      calc _ ≤ _ := hb
        _ = ((q : ℕ) : ℝ) := by simp [Fintype.prod_sum_type]
        _ = exp (log (q : ℕ)) := (exp_log (by linarith)).symm
        _ ≤ exp (lift_scale_factor κ x Λ (some q)) := by
          refine exp_le_exp.mpr ((log_padic_lower_bound q (hx relative_measure_of_cell_submodule) h_last_bound).trans ?_)
          simp only [lift_scale_factor, Option.elim, zero_add]
          exact Finset.single_le_sum (f := fun l => |log (weighted_norm_adelic_transcendence_setup (some q) (x l))|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ relative_measure_of_cell_submodule)

theorem weight_bound_summable (hP : main_hypotheses_bundle_main_approximation_theorem) (κ : Type) [Fintype κ] {ι : Type} [Fintype ι] (x : ι → ℚ) (Λ : ℝ)
    (hx : ∀ l, x l ≠ 0) : (Function.support (lift_scale_factor κ x Λ)).Finite ∧
      ∑ᶠ w, lift_scale_factor κ x Λ w ≤ log (card κ).factorial + Λ + 2 * ∑ l, logHeight₁ (x l) := by
  set f : Option Nat.Primes → ℝ := fun w => w.elim (log (card κ).factorial + Λ) (fun _ => 0) with hf
  have bilinear_form_sub_left : (Function.support f).Finite := (Set.finite_singleton none).subset fun w hw => by
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hg : ∀ l, (Function.support fun w => |log (weighted_norm_adelic_transcendence_setup w (x l))|).Finite := fun l =>
    (hP.2.2 _ (hx l)).1.subset fun w hw => by simpa using hw
  have hgs : (Function.support fun w => ∑ l, |log (weighted_norm_adelic_transcendence_setup w (x l))|).Finite :=
    (Set.finite_iUnion hg).subset fun w hw => by
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hL : lift_scale_factor κ x Λ = fun w => f w + ∑ l, |log (weighted_norm_adelic_transcendence_setup w (x l))| := rfl
  refine ⟨hL ▸ (bilinear_form_sub_left.union hgs).subset (Function.support_add _ _), ?_⟩
  rw [hL, finsum_add_distrib bilinear_form_sub_left hgs, finsum_eq_single f none fun w hw => ?_, finsum_sum_comm _ _ fun l _ => hg l]
  · have : ∀ l, ∑ᶠ w, |log (weighted_norm_adelic_transcendence_setup w (x l))| ≤ 2 * logHeight₁ (x l) := fun l => by
      simpa [diophantine_approximation_height_bounds.ht, Module.finrank_self] using (hP.2.2 _ (hx l)).2.2
    rw [Finset.mul_sum]
    simp only [hf, Option.elim]
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => this l]
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

theorem log_factorial_le_square (n : ℕ) : log (n.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc log (n.factorial : ℝ) ≤ log ((n : ℝ) ^ n) := log_le_log (by positivity) h1
    _ = n * log n := by rw [log_pow]
    _ ≤ n * n := mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 := by ring

theorem combinatorial_bound_g_le_s (hP : main_hypotheses_bundle_main_approximation_theorem) : solution_height_bound_height_bound_roth_theorem := by
  intro ι κ _ _ _ x V θ G Λ hx hΛ hθ hG I hI
  set M := scaled_submatrix x V I with hM
  set y := M⁻¹ *ᵥ θ with hy
  have y_is_n_smul_x : M *ᵥ y = θ := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hI), one_mulVec]
  have height_bound_bilinear : ∀ (C : Matrix κ κ ℚ) a, (C * V) a = C a ᵥ* V := fun C a => by
    ext l
    simp [Matrix.mul_apply, vecMul, dotProduct]
  have h_span_insert : ∀ C : Matrix κ κ ℚ, C * M = scaled_submatrix x (C * V) I := fun C => by
    ext a j
    simp [hM, scaled_submatrix, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
  have h_indep_17 : ∀ (C : Matrix κ κ ℚ) j, C.det * M.det * y j = ((C * M).updateCol j (C *ᵥ θ)).det := by
    intro C j
    have : C *ᵥ θ = (C * M) *ᵥ y := by rw [← mulVec_mulVec, y_is_n_smul_x]
    rw [this, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      Pi.smul_apply, smul_eq_mul, det_mul]
  have hloc : ∀ w (C : Matrix κ κ ℚ), (∀ a, witt_coefficient_filter_condition w 1 x ((C * V) a)) → ∀ b : Option κ,
      weighted_norm_adelic_transcendence_setup w (C.det * M.det * b.elim 1 y) ≤ exp (lift_scale_factor κ x Λ w) := by
    intro w C hC b
    rcases b with _ | j
    · rw [Option.elim, mul_one, ← det_mul]
      exact det_weight_bound hP hΛ hx I w (C * V) hC none (C * M) (fun a j _ => by rw [h_span_insert]; rfl)
        fun a j h => absurd h (by simp)
    · rw [Option.elim, h_indep_17]
      refine det_weight_bound hP hΛ hx I w (C * V) hC (some j) _ (fun a j' h => ?_) fun a j' h => ?_
      · rw [updateCol_ne fun e => h (by rw [e]), h_span_insert]
        rfl
      · obtain rfl := Option.some.inj h
        rw [updateCol_self]
        exact hθ w (C a) (height_bound_bilinear C a ▸ hC a)
  obtain ⟨h_finite_dim_8, h_weight_bound_3⟩ := weight_bound_summable hP κ x Λ hx
  obtain ⟨h_w_exists, h_sum_im_m_sq, -⟩ := hP.2.2 _ hI
  have hd := fun w => abs_val_pos_of_ne_zero hP w hI
  have key : ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧
      ∑ᶠ w, o w = logHeight y - ∑ᶠ w, lift_scale_factor κ x Λ w ∧ ∀ w (C' : Matrix κ Empty ℚ) (C : Matrix κ κ ℚ),
        (∀ a, witt_coefficient_filter_condition w 1 x ((C' * empty_index_matrix ι + C * V) a)) → weighted_norm_adelic_transcendence_setup w C.det ≤ exp (-o w) := by
    by_cases hy0 : y = 0
    · refine ⟨fun w => log (weighted_norm_adelic_transcendence_setup w M.det) - lift_scale_factor κ x Λ w, (h_w_exists.union h_finite_dim_8).subset (Function.support_sub _ _),
        ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib h_w_exists h_finite_dim_8, h_sum_im_m_sq, hy0, logHeight_zero]
      · simp only [empty_index_matrix, Matrix.mul_zero, zero_add] at hC
        have h := hloc w C hC none
        simp only [Option.elim, mul_one, prime_indicator_multiplicative hP] at h
        rw [neg_sub, exp_sub, exp_log (hd w), le_div_iff₀ (hd w)]
        exact h
    · have hs := fun w => sup_pos_nonzero hP w hy0
      have kernel_nonzero : Nonempty κ := by
        obtain ⟨j, -⟩ := Function.ne_iff.mp hy0
        exact ⟨j⟩
      have hsfin := finite_support_log_sup_of_values hP hy0
      refine ⟨fun w => log (weighted_norm_adelic_transcendence_setup w M.det) + log (⨆ j, weighted_norm_adelic_transcendence_setup w (y j)) - lift_scale_factor κ x Λ w,
        ((h_w_exists.union hsfin).union h_finite_dim_8).subset ((Function.support_sub _ _).trans
          (Set.union_subset_union_left _ (Function.support_add _ _))), ?_, fun w C' C hC => ?_⟩
      · rw [finsum_sub_distrib ((h_w_exists.union hsfin).subset (Function.support_add _ _)) h_finite_dim_8,
          finsum_add_distrib h_w_exists hsfin, h_sum_im_m_sq, zero_add, sum_log_sup_eq_logHeight hP hy0]
      · simp only [empty_index_matrix, Matrix.mul_zero, zero_add] at hC
        have hpos := mul_pos (hd w) (hs w)
        rw [neg_sub, ← log_mul (hd w).ne' (hs w).ne', exp_sub, exp_log hpos, le_div_iff₀ hpos, ← mul_assoc,
          Real.mul_iSup_of_nonneg (mul_nonneg (valuation_nonneg_derivation_lift_properties hP w _) (valuation_nonneg_derivation_lift_properties hP w _))]
        refine ciSup_le fun j => ?_
        have := hloc w C hC (some j)
        simpa [Option.elim, prime_indicator_multiplicative hP] using this
  obtain ⟨o, support_finite_8, h_key_third, h_approximation_9⟩ := key
  have hlt : ∑ᶠ w, o w < G := lt_of_not_ge fun h => hG ⟨o, support_finite_8, h, h_approximation_9⟩
  have h_log_factorial_bound := log_factorial_le_square (card κ)
  linarith

end weighted_norm_and_determinant_bounds

theorem main_hypothesis_implies_solution_bound_height_bound_roth_theorem_2 : weighted_norm_and_determinant_bounds := fun hP _ => weighted_norm_and_determinant_bounds.combinatorial_bound_g_le_s hP

end bounded_height_framework.V.height_bound_roth_theorem
