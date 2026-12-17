import Proofs.derivation_valuation_complex

noncomputable section

namespace bounded_height_framework.derivation_valuation_complex

open Classical

namespace main_p_prop_result

open Polynomial

abbrev padic_alg_cl_abbrev (p : ℕ) [Fact p.Prime] := PadicAlgCl p

abbrev ratfunc_over_padic_algcl (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def ex {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) : (padic_alg_cl_abbrev p)[X] := P.comp (X + C a)

def weighted_support_sup {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

theorem mk_mul_add (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_zero_zero_equals_one_first : mk 0 0 = 1 := rfl

theorem mk_pow_n (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using mk_zero_zero_equals_one_first.symm
  | succ n ih =>
    rw [pow_succ, ih, mk_mul_add]
    congr 1 <;> push_cast <;> ring

theorem mk_ne_zero_padic_valuation_gauss_norm_2 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_le_mono {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩

theorem strict_mul_lt_of_le {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem p_adic_valuation_log_exists (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (padic_alg_cl_abbrev p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using mk_zero_zero_equals_one_first
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, mk_mul_add, add_zero, norm_mul]
        rw [Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have hl : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
          rcases le_total ‖x‖ ‖y‖ with h | h
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le h le_rfl))).trans (le_max_right _ _)
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le le_rfl h))).trans (le_max_left _ _)
        rcases le_total (Real.log ‖x‖) (Real.log ‖y‖) with h | h
        · rw [max_eq_right h] at hl
          exact (mk_le_mono hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (mk_le_mono hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩

theorem p_adic_valuation_trivial_or_log_exists (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (padic_alg_cl_abbrev p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, mk_zero_zero_equals_one_first]⟩
  · obtain ⟨φ, hφ⟩ := p_adic_valuation_log_exists p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩

def gauss_norm_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem gauss_norm_coeff_le_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ gauss_norm_padic_valuation_gauss_norm φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem gauss_norm_ne_zero_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : gauss_norm_padic_valuation_gauss_norm φ g P ≠ 0 := by
  intro h
  have h1 := gauss_norm_coeff_le_padic_valuation_gauss_norm φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem gauss_norm_zero_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    gauss_norm_padic_valuation_gauss_norm φ g 0 = 0 := by
  simp only [gauss_norm_padic_valuation_gauss_norm, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem gauss_norm_attained_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = gauss_norm_padic_valuation_gauss_norm φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < gauss_norm_padic_valuation_gauss_norm φ g P := by
  obtain ⟨n0, quadratic_form_real_part_nonnegativity, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = gauss_norm_padic_valuation_gauss_norm φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨quadratic_form_real_part_nonnegativity, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (gauss_norm_coeff_le_padic_valuation_gauss_norm φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact gauss_norm_ne_zero_padic_valuation_gauss_norm φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem gauss_norm_add_le_max_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    gauss_norm_padic_valuation_gauss_norm φ g (P + Q) ≤ max (gauss_norm_padic_valuation_gauss_norm φ g P) (gauss_norm_padic_valuation_gauss_norm φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (gauss_norm_coeff_le_padic_valuation_gauss_norm φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (gauss_norm_coeff_le_padic_valuation_gauss_norm φ g P n).trans (le_max_left _ _)

theorem gauss_norm_mul_le_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    gauss_norm_padic_valuation_gauss_norm φ g (P * Q) ≤ gauss_norm_padic_valuation_gauss_norm φ g P * gauss_norm_padic_valuation_gauss_norm φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (gauss_norm_coeff_le_padic_valuation_gauss_norm φ g P x.1) (gauss_norm_coeff_le_padic_valuation_gauss_norm φ g Q x.2)

theorem gauss_norm_mul_eq_padic_valuation_gauss_norm {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    gauss_norm_padic_valuation_gauss_norm φ g (P * Q) = gauss_norm_padic_valuation_gauss_norm φ g P * gauss_norm_padic_valuation_gauss_norm φ g Q := by
  by_cases hP : P = 0
  · simp [hP, gauss_norm_zero_padic_valuation_gauss_norm]
  by_cases hQ : Q = 0
  · simp [hQ, gauss_norm_zero_padic_valuation_gauss_norm]
  refine le_antisymm (gauss_norm_mul_le_padic_valuation_gauss_norm φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := gauss_norm_attained_padic_valuation_gauss_norm φ hg P hP
  obtain ⟨j, hj, hj'⟩ := gauss_norm_attained_padic_valuation_gauss_norm φ hg Q hQ
  have hA := gauss_norm_ne_zero_padic_valuation_gauss_norm φ hg hP
  have hB := gauss_norm_ne_zero_padic_valuation_gauss_norm φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have H_product_rule : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, H_product_rule, hs, H_product_rule, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact strict_mul_lt_of_le (hi' _ h) (gauss_norm_coeff_le_padic_valuation_gauss_norm φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (gauss_norm_padic_valuation_gauss_norm φ g P)]
      exact strict_mul_lt_of_le (hj' _ (by omega)) (gauss_norm_coeff_le_padic_valuation_gauss_norm φ g P _) hA
  calc gauss_norm_padic_valuation_gauss_norm φ g P * gauss_norm_padic_valuation_gauss_norm φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, H_product_rule, hi, hj]
    _ ≤ gauss_norm_padic_valuation_gauss_norm φ g (P * Q) := gauss_norm_coeff_le_padic_valuation_gauss_norm φ g _ _

def gauss_norm_valuation {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := gauss_norm_padic_valuation_gauss_norm φ g
  map_zero' := gauss_norm_zero_padic_valuation_gauss_norm φ g
  map_one' := by
    show gauss_norm_padic_valuation_gauss_norm φ g 1 = 1
    rw [gauss_norm_padic_valuation_gauss_norm, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := gauss_norm_mul_eq_padic_valuation_gauss_norm φ hg
  map_add_le_max' := gauss_norm_add_le_max_padic_valuation_gauss_norm φ g

theorem eval_eq_gauss_norm (p : ℕ) [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (padic_alg_cl_abbrev p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (padic_alg_cl_abbrev p)[X]) : weighted_support_sup a t s k P = gauss_norm_padic_valuation_gauss_norm φ (mk s k) (ex a P) := by
  unfold weighted_support_sup gauss_norm_padic_valuation_gauss_norm
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), mk_pow_n,
    mk_mul_add]
  congr 1
  ring

theorem ex_ne_zero_padic_valuation_gauss_norm_2 {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) {P : (padic_alg_cl_abbrev p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]

theorem exists_valuation_ext (p : ℕ) [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (ratfunc_over_padic_algcl p) Γ, ∀ P : (padic_alg_cl_abbrev p)[X],
      v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup a t s k P := by
  obtain ⟨φ, hφ⟩ := p_adic_valuation_trivial_or_log_exists p t
  let V : Valuation (padic_alg_cl_abbrev p)[X] Γ :=
    (gauss_norm_valuation φ (mk_ne_zero_padic_valuation_gauss_norm_2 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (padic_alg_cl_abbrev p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact gauss_norm_ne_zero_padic_valuation_gauss_norm _ (mk_ne_zero_padic_valuation_gauss_norm_2 s k)
      (ex_ne_zero_padic_valuation_gauss_norm_2 a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (ratfunc_over_padic_algcl p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, eval_eq_gauss_norm p a t s k φ hφ]
  rfl

def map_scalar_mult {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (ratfunc_over_padic_algcl p) Γ :=
  Classical.choose (exists_valuation_ext p a t s k)

theorem exists_ratfunc_derivative (K : Type*) [Field K] :
    ∃ D : Derivation K (RatFunc K) (RatFunc K), D RatFunc.X = 1 ∧
      ∀ P : K[X], D (algebraMap K[X] (RatFunc K) P) =
        algebraMap K[X] (RatFunc K) (derivative P) := by
  let F := RatFunc K
  let i : K[X] →+* F := algebraMap K[X] F
  let g : K[X] →+* TrivSqZeroExt F F :=
    { toFun := fun P => TrivSqZeroExt.inl (i P) + TrivSqZeroExt.inr (i (derivative P))
      map_one' := by ext <;> simp
      map_mul' := by
        intro P Q
        ext
        · simp
          ring
        · simp [derivative_mul, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := by intro P Q; ext <;> simp <;> ring }
  have hgf : ∀ P, (g P).fst = i P := fun P => by simp [g]
  have hgs : ∀ P, (g P).snd = i (derivative P) := fun P => by simp [g]
  have hg : ∀ y : nonZeroDivisors K[X], IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (y : K[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
    rw [hgf]
    have h2 := (IsFractionRing.injective K[X] F).ne this
    rw [map_zero] at h2
    exact isUnit_iff_ne_zero.mpr h2
  let L : F →+* TrivSqZeroExt F F := IsLocalization.lift (M := nonZeroDivisors K[X]) hg
  have h_one_le_pow_6 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [h_one_le_pow_6 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, h_one_le_pow_6, hgs]
    simp
  let approx_delta : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' approx_delta ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [h_one_le_pow_6, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [h_one_le_pow_6, hgs]

theorem exists_p_ratfunc_derivative (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (ratfunc_over_padic_algcl p), D RatFunc.X = 1 ∧
      ∀ P : (padic_alg_cl_abbrev p)[X], D (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (derivative P) := by
  exact exists_ratfunc_derivative (padic_alg_cl_abbrev p)

def norm_quotient_bound (p : ℕ) [Fact p.Prime] : Derivation (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (ratfunc_over_padic_algcl p) := Classical.choose (exists_p_ratfunc_derivative p)

def near_logarithm_conditions (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖

def taylor_twist_by_linear_map {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) : (padic_alg_cl_abbrev p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

def frobenius_lift_quotient_rule {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) : ratfunc_over_padic_algcl p :=
  (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b g.num) -
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b g.denom)) /
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ^ 2

theorem padic_norm_add_le_max_norm {p : ℕ} [Fact p.Prime] (x y : padic_alg_cl_abbrev p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_of_forall_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → padic_alg_cl_abbrev p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (padic_norm_add_le_max_norm _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem ex_add_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem ex_sub {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem ex_mul {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem coeff_apply_l_ex {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p)
    (P : (padic_alg_cl_abbrev p)[X]) (n : ℕ) :
    (ex b (taylor_twist_by_linear_map l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (taylor_twist_by_linear_map l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, taylor_twist_by_linear_map, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem apply_l_ex_const {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b c : padic_alg_cl_abbrev p) :
    taylor_twist_by_linear_map l b (C c) = C (c * l c) := by
  simp only [taylor_twist_by_linear_map, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem mk_mono_padic_valuation_gauss_norm {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mk_mul_padic_valuation_gauss_norm_2 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem const_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (b c : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    weighted_support_sup b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [weighted_support_sup, ex, C_comp, Polynomial.support_C hc]

theorem coeff_lower_bound {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ weighted_support_sup b true s k P := by
  unfold weighted_support_sup
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem le_of_coeff_bounds {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    weighted_support_sup b true s k P ≤ T := by
  unfold weighted_support_sup
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem mk_mul_mk_ineq {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : padic_alg_cl_abbrev p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : padic_alg_cl_abbrev p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mk_mul_padic_valuation_gauss_norm_2, zero_add]
  apply mk_mono_padic_valuation_gauss_norm
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem norm_le_implies_nonzero {p : ℕ} [Fact p.Prime] {e a : padic_alg_cl_abbrev p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem norm_sum_apply_l_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) {ι : Type*}
    (s : Finset ι) (f : ι → padic_alg_cl_abbrev p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_sum_le_of_forall_le s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (padic_norm_add_le_max_norm _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem apply_l_add_sub_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (A B : (padic_alg_cl_abbrev p)[X]) :
    weighted_support_sup b true s k (taylor_twist_by_linear_map l b (A + B) - taylor_twist_by_linear_map l b A - taylor_twist_by_linear_map l b B) ≤
      mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 * max (weighted_support_sup b true s k A) (weighted_support_sup b true s k B) := by
  refine le_of_coeff_bounds b s k _ _ fun n hn => ?_
  have hc : (ex b (taylor_twist_by_linear_map l b (A + B) - taylor_twist_by_linear_map l b A - taylor_twist_by_linear_map l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [ex_sub, coeff_sub, coeff_apply_l_ex, ex_add_padic_valuation_gauss_norm, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := norm_le_implies_nonzero hn hb
    refine (mk_mul_mk_ineq s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((coeff_lower_bound b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := norm_le_implies_nonzero hn hb
    refine (mk_mul_mk_ineq s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((coeff_lower_bound b s k A n hA).trans (le_max_left _ _)) _

theorem antidiagonal_deriv_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l)
    (a h : ℕ → padic_alg_cl_abbrev p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : padic_alg_cl_abbrev p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (padic_norm_add_le_max_norm _ _).trans (max_le ?_ ?_)
  · exact norm_sum_apply_l_bound l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_of_forall_le S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem poly_deriv_product_ineq {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (A H : (padic_alg_cl_abbrev p)[X]) :
    weighted_support_sup b true s k (taylor_twist_by_linear_map l b (A * H) - A * taylor_twist_by_linear_map l b H - taylor_twist_by_linear_map l b A * H) ≤
      mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 * (weighted_support_sup b true s k A * weighted_support_sup b true s k H) := by
  refine le_of_coeff_bounds b s k _ _ fun n hn => ?_
  have hc : (ex b (taylor_twist_by_linear_map l b (A * H) - A * taylor_twist_by_linear_map l b H - taylor_twist_by_linear_map l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [ex_sub, coeff_sub, coeff_apply_l_ex, ex_mul, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := antidiagonal_deriv_bound l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have h_subgroup_le : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := norm_le_implies_nonzero hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul h_subgroup_le
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul h_subgroup_le
  refine (mk_mul_mk_ineq s k n _ _ hn h_subgroup_le hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mk_mul_padic_valuation_gauss_norm_2, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (coeff_lower_bound b s k A _ hA) (coeff_lower_bound b s k H _ hH)

def teichmuller_quotient {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (A B : (padic_alg_cl_abbrev p)[X]) : ratfunc_over_padic_algcl p :=
  (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b A) -
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b B)) /
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B ^ 2

theorem teichmuller_eq_quotient {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) :
    frobenius_lift_quotient_rule l b g = teichmuller_quotient l b g.num g.denom := rfl

theorem height_poly_compat {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X]) :
    map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P :=
  Classical.choose_spec (exists_valuation_ext p b true s k) P

theorem height_of_p {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) :
    map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) = mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 := by
  have hp : (p : padic_alg_cl_abbrev p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ratfunc_over_padic_algcl p) = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C (p : padic_alg_cl_abbrev p)) := by simp
  rw [e, height_poly_compat, const_padic_valuation_gauss_norm b _ s k hp]

theorem valuation_div_ineq_single {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem quotient_difference_identity_padic_valuation_gauss_norm {F : Type*} [Field F] (x y h standard_derivative_on_ratfunc vanishing_on_invertible_R_matrices polynomial_hom_add_variable x_val y_val : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * x_val - x * h * y_val) / (y * h) ^ 2 - (y * standard_derivative_on_ratfunc - x * vanishing_on_invertible_R_matrices) / y ^ 2 =
      (x_val - x * polynomial_hom_add_variable - standard_derivative_on_ratfunc * h) / (y * h) - x * (y_val - y * polynomial_hom_add_variable - vanishing_on_invertible_R_matrices * h) / (y * (y * h)) := by
  field_simp
  ring

theorem teichmuller_quotient_product_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p) (s : ℝ)
    (k : ℤ) (X Y H : (padic_alg_cl_abbrev p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    map_scalar_mult b true s k (teichmuller_quotient l b (X * H) (Y * H) - teichmuller_quotient l b X Y) ≤
      map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) *
        map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y) := by
  have hY' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y ≠ 0 := by simpa using hY
  have h_apply_3 : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H ≠ 0 := by simpa using hH
  have hm := poly_deriv_product_ineq l hl b s k
  simp only [← height_poly_compat, map_sub, map_mul] at hm
  unfold teichmuller_quotient
  rw [map_mul, map_mul, quotient_difference_identity_padic_valuation_gauss_norm _ _ _ _ _ _ _ _ hY' h_apply_3]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine valuation_div_ineq_single _ _ _ (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)
      _ _ ?_ (by field_simp)
    rw [height_of_p, map_mul]
    exact hm X H
  · refine valuation_div_ineq_single _ _ _ (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X *
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) _ _ ?_ (by field_simp)
    rw [height_of_p, map_mul, map_mul]
    calc _ ≤ map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X) * (mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 *
          (map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Y) *
            map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem valuation_div_ineq_pair {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y derivation_pair_in_closure total_scale : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = derivation_pair_in_closure) (h2 : t2 / y = total_scale) :
    v (e / y) ≤ c * max (v derivation_pair_in_closure) (v total_scale) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (valuation_div_ineq_single v c e t2 y total_scale h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (valuation_div_ineq_single v c e t1 y derivation_pair_in_closure h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem teichmuller_quotient_approx_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p) (s : ℝ)
    (k : ℤ) (A B : (padic_alg_cl_abbrev p)[X]) (hB : B ≠ 0) :
    map_scalar_mult b true s k (teichmuller_quotient l b A B -
        frobenius_lift_quotient_rule l b (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B)) ≤
      map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) *
        map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B)
  have hB' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B ≠ 0 := by simpa using hB
  have h_nonneg_product_5 := RatFunc.num_div_denom
    (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B)
  set g := algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) A / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) B with hg
  have hM' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 := by simpa using hM
  have h_shift_degree_eq : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at h_nonneg_product_5
    exact h_nonneg_product_5.symm
  have e : teichmuller_quotient l b A B - frobenius_lift_quotient_rule l b g =
      -(teichmuller_quotient l b (A * g.denom) (B * g.denom) - teichmuller_quotient l b A B) +
        (teichmuller_quotient l b (g.num * B) (g.denom * B) - teichmuller_quotient l b g.num g.denom) := by
    rw [teichmuller_eq_quotient, h_shift_degree_eq, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact teichmuller_quotient_product_bound l hl b s k A B g.denom hB hM
  · have := teichmuller_quotient_product_bound l hl b s k g.num g.denom B hM hB
    rwa [h_nonneg_product_5] at this

theorem quotient_triple_decomposition {F : Type*} [Field F] (a tower_function_growth_tower_construction c e derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity derivation_lift_to_poly de singletons_iInf h_field_elem_2 w_fraction_term h_val_ext : F)
    (hb : tower_function_growth_tower_construction ≠ 0) (he : e ≠ 0) :
    ((tower_function_growth_tower_construction * e) * singletons_iInf - (a * e + c * tower_function_growth_tower_construction) * h_val_ext) / (tower_function_growth_tower_construction * e) ^ 2 - (tower_function_growth_tower_construction * derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden - a * fourier_transform_sum_b_identity) / tower_function_growth_tower_construction ^ 2 -
        (e * derivation_lift_to_poly - c * de) / e ^ 2 =
      (singletons_iInf - h_field_elem_2 - w_fraction_term) / (tower_function_growth_tower_construction * e) + (h_field_elem_2 - a * de - derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden * e) / (tower_function_growth_tower_construction * e) +
        (w_fraction_term - c * fourier_transform_sum_b_identity - derivation_lift_to_poly * tower_function_growth_tower_construction) / (tower_function_growth_tower_construction * e) -
        (a * e + c * tower_function_growth_tower_construction) * (h_val_ext - tower_function_growth_tower_construction * de - fourier_transform_sum_b_identity * e) / ((tower_function_growth_tower_construction * e) * (tower_function_growth_tower_construction * e)) := by
  field_simp
  ring

theorem quotient_product_decomposition {F : Type*} [Field F] (a tower_function_growth_tower_construction c e derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden fourier_transform_sum_b_identity derivation_lift_to_poly de h_14 h_val_ext : F)
    (hb : tower_function_growth_tower_construction ≠ 0) (he : e ≠ 0) :
    ((tower_function_growth_tower_construction * e) * h_14 - (a * c) * h_val_ext) / (tower_function_growth_tower_construction * e) ^ 2 - a / tower_function_growth_tower_construction * ((e * derivation_lift_to_poly - c * de) / e ^ 2) -
        c / e * ((tower_function_growth_tower_construction * derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden - a * fourier_transform_sum_b_identity) / tower_function_growth_tower_construction ^ 2) =
      (h_14 - a * derivation_lift_to_poly - derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden * c) / (tower_function_growth_tower_construction * e) -
        (a * c) * (h_val_ext - tower_function_growth_tower_construction * de - fourier_transform_sum_b_identity * e) / ((tower_function_growth_tower_construction * e) * (tower_function_growth_tower_construction * e)) := by
  field_simp
  ring

theorem deriv_product_defect_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (x : ratfunc_over_padic_algcl p) (X H : (padic_alg_cl_abbrev p)[X]) :
    map_scalar_mult b true s k (x * (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (X * H)) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b H) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b X) * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) ≤
      map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) *
        map_scalar_mult b true s k (x * (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) := by
  have hm := poly_deriv_product_ineq l hl b s k X H
  simp only [← height_poly_compat, map_sub, map_mul] at hm
  rw [height_of_p, map_mul, map_mul]
  calc _ ≤ map_scalar_mult b true s k x * (mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 *
        (map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X) *
          map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (map_scalar_mult b true s k) (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X)]
      exact mul_left_comm _ _ _

theorem deriv_sum_defect_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (X H : (padic_alg_cl_abbrev p)[X]) :
    map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (X + H)) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b X) - algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b H)) ≤
      map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) * max (map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) X))
        (map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) H)) := by
  have ha := apply_l_add_sub_bound l hl b s k X H
  simp only [← height_poly_compat, map_sub] at ha
  rwa [height_of_p]

theorem teichmuller_additivity_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (g h : ratfunc_over_padic_algcl p) :
    map_scalar_mult b true s k (frobenius_lift_quotient_rule l b (g + h) - frobenius_lift_quotient_rule l b g - frobenius_lift_quotient_rule l b h) ≤
      map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) * max (map_scalar_mult b true s k g) (map_scalar_mult b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 := by simpa using hB
  have h_k_exists : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := teichmuller_quotient_approx_bound l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : frobenius_lift_quotient_rule l b (g + h) - frobenius_lift_quotient_rule l b g - frobenius_lift_quotient_rule l b h =
      -(teichmuller_quotient l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - frobenius_lift_quotient_rule l b (g + h)) +
        (teichmuller_quotient l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          teichmuller_quotient l b g.num g.denom - teichmuller_quotient l b h.num h.denom) := by
    rw [teichmuller_eq_quotient l b g, teichmuller_eq_quotient l b h]; ring
  rw [e]
  have hmax : map_scalar_mult b true s k (g + h) ≤ max (map_scalar_mult b true s k g) (map_scalar_mult b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [teichmuller_quotient]
  rw [map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.denom h.denom,
    map_add (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.num h.denom,
    map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) h.num g.denom,
    quotient_triple_decomposition _ _ _ _ _ _ _ _ _ (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (g.num * h.denom)))
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l b (h.num * g.denom))) _ hB' h_k_exists]
  have h_z_pow_mem : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom /
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have h_house_bound_2 : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom /
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := deriv_sum_defect_bound l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.num h.denom,
      map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) h.num g.denom] at ha
    exact valuation_div_ineq_pair _ _ _ _ _ _ _ _ ha h_z_pow_mem h_house_bound_2
  · have hm := deriv_product_defect_bound l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_div_ineq_single _ _ _ _ _ _ hm h_z_pow_mem).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := deriv_product_defect_bound l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_div_ineq_single _ _ _ _ _ _ hm h_house_bound_2).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := deriv_product_defect_bound l hl b s k
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom +
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) g.denom h.denom
    refine (valuation_div_ineq_single _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem val_product_rule_inequality {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) (g h : ratfunc_over_padic_algcl p) :
    map_scalar_mult b true s k (frobenius_lift_quotient_rule l b (g * h) - g * frobenius_lift_quotient_rule l b h - h * frobenius_lift_quotient_rule l b g) ≤
      map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) * (map_scalar_mult b true s k g * map_scalar_mult b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 := by simpa using hB
  have h_k_exists : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom ≠ 0 := by simpa using hE
  have H_product_rule : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.num * h.num) /
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := teichmuller_quotient_approx_bound l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [H_product_rule] at hR
  rw [← Valuation.map_mul (map_scalar_mult b true s k) g h]
  have e : frobenius_lift_quotient_rule l b (g * h) - g * frobenius_lift_quotient_rule l b h - h * frobenius_lift_quotient_rule l b g =
      -(teichmuller_quotient l b (g.num * h.num) (g.denom * h.denom) - frobenius_lift_quotient_rule l b (g * h)) +
        (teichmuller_quotient l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom *
            teichmuller_quotient l b h.num h.denom -
          algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.denom *
            teichmuller_quotient l b g.num g.denom) := by
    rw [hg, hh, teichmuller_eq_quotient l b g, teichmuller_eq_quotient l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [teichmuller_quotient]
  rw [map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.denom h.denom,
    map_mul (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)) g.num h.num,
    quotient_product_decomposition _ _ _ _ _ _ _ _ _ _ hB' h_k_exists]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := deriv_product_defect_bound l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine valuation_div_ineq_single _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := deriv_product_defect_bound l hl b s k
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) h.num) g.denom h.denom
    refine valuation_div_ineq_single _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem val_frobenius_minus_p_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p)
    (s : ℝ) (k : ℤ) :
    map_scalar_mult b true s k (frobenius_lift_quotient_rule l b (p : ratfunc_over_padic_algcl p) - p) ≤
      map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) * map_scalar_mult b true s k (p : ratfunc_over_padic_algcl p) := by
  have hp0 : (p : padic_alg_cl_abbrev p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C (p : padic_alg_cl_abbrev p)) / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) 1 =
      (p : ratfunc_over_padic_algcl p) := by simp
  have hR := teichmuller_quotient_approx_bound l hl b s k (C (p : padic_alg_cl_abbrev p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : teichmuller_quotient l b (C (p : padic_alg_cl_abbrev p)) 1 - (p : ratfunc_over_padic_algcl p) =
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C ((p : padic_alg_cl_abbrev p) * (l p - 1 - l 1))) := by
    unfold teichmuller_quotient
    rw [← C_1, apply_l_ex_const, apply_l_ex_const]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : frobenius_lift_quotient_rule l b (p : ratfunc_over_padic_algcl p) - p =
      -(teichmuller_quotient l b (C (p : padic_alg_cl_abbrev p)) 1 - frobenius_lift_quotient_rule l b (p : ratfunc_over_padic_algcl p)) +
        (teichmuller_quotient l b (C (p : padic_alg_cl_abbrev p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, height_poly_compat, height_of_p]
  have h1 : ‖l 1‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (padic_norm_add_le_max_norm _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : padic_alg_cl_abbrev p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [weighted_support_sup, ex]
  rw [const_padic_valuation_gauss_norm b _ s k he]
  have hb : ‖(p : padic_alg_cl_abbrev p) * (l p - 1 - l 1)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * ‖(p : padic_alg_cl_abbrev p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using mk_mul_mk_ineq s k 0 _ _ he hp0 hb

theorem valuation_is_ring_homomorphism (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (b : padic_alg_cl_abbrev p) (s : ℝ)
    (k : ℤ) : approximation_sequence p (map_scalar_mult b true s k) (frobenius_lift_quotient_rule l b) :=
  ⟨teichmuller_additivity_bound l hl b s k, val_product_rule_inequality l hl b s k, val_frobenius_minus_p_bound l hl b s k⟩

theorem norm_triangle_inequality_ultrametric {p : ℕ} [Fact p.Prime] (x y : padic_alg_cl_abbrev p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem mk_add_zero_mul (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem mk_add_zero_le_mono {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩

theorem mk_add_zero_pow (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, mk_add_zero_mul]
    congr 1
    push_cast
    ring

theorem norm_sum_bound_by_max {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → padic_alg_cl_abbrev p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_triangle_inequality_ultrametric _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem norm_frobenius_one_le_p {p : ℕ} [Fact p.Prime] {l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p} (hl : near_logarithm_conditions p l) :
    ‖l 1‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h

theorem norm_nat_coe_le_one {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : padic_alg_cl_abbrev p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (norm_triangle_inequality_ultrametric _ _).trans (max_le ih norm_one.le)

theorem norm_j_times_frobenius_j_le_p {p : ℕ} [Fact p.Prime] {l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p} (hl : near_logarithm_conditions p l) (j : ℕ) :
    ‖(j : padic_alg_cl_abbrev p) * l j‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : padic_alg_cl_abbrev p) 1
    have hm : max ‖(j : padic_alg_cl_abbrev p)‖ ‖(1 : padic_alg_cl_abbrev p)‖ ≤ 1 := max_le (norm_nat_coe_le_one j) norm_one.le
    have h3 : ‖((j : padic_alg_cl_abbrev p) + 1) * l ((j : padic_alg_cl_abbrev p) + 1) - (j : padic_alg_cl_abbrev p) * l j - 1 * l 1‖ ≤
        ‖(p : padic_alg_cl_abbrev p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : padic_alg_cl_abbrev p) * l ((j + 1 : ℕ) : padic_alg_cl_abbrev p) =
        (((j : padic_alg_cl_abbrev p) + 1) * l ((j : padic_alg_cl_abbrev p) + 1) - (j : padic_alg_cl_abbrev p) * l j - 1 * l 1) +
          ((j : padic_alg_cl_abbrev p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (norm_triangle_inequality_ultrametric _ _).trans (max_le h3 ((norm_triangle_inequality_ultrametric _ _).trans (max_le ih ?_)))
    simpa using norm_frobenius_one_le_p hl

theorem norm_frobenius_power_minus_linear {p : ℕ} [Fact p.Prime] {l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p} (hl : near_logarithm_conditions p l) {β : padic_alg_cl_abbrev p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : padic_alg_cl_abbrev p) * l β‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ := by
  induction m with
  | zero => simpa using norm_frobenius_one_le_p hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : padic_alg_cl_abbrev p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : padic_alg_cl_abbrev p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (norm_triangle_inequality_ultrametric _ _).trans (max_le h ih)

theorem norm_frobenius_sum_product_error {p : ℕ} [Fact p.Prime] {l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p} (hl : near_logarithm_conditions p l) {ι : Type*}
    (s : Finset ι) (f : ι → padic_alg_cl_abbrev p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := norm_sum_bound_by_max s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (norm_triangle_inequality_ultrametric _ _).trans (max_le h3 (ih hs))

theorem norm_binomial_frobenius_error {p : ℕ} [Fact p.Prime] {l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p} (hl : near_logarithm_conditions p l) (c β : padic_alg_cl_abbrev p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : padic_alg_cl_abbrev p) * β ^ (n - k) * l (c * (n.choose k : padic_alg_cl_abbrev p) * β ^ (n - k)) -
      c * (n.choose k : padic_alg_cl_abbrev p) * β ^ (n - k) * (l c + ((n - k : ℕ) : padic_alg_cl_abbrev p) * l β)‖ ≤
      ‖(p : padic_alg_cl_abbrev p)‖ * M := by
  have h_mem_filter_snd : 0 ≤ ‖(p : padic_alg_cl_abbrev p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases main_result_q_submodule_and_formal_series : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp main_result_q_submodule_and_formal_series)]
    simpa using h_mem_filter_snd
  by_cases hc0 : c = 0
  · simpa [hc0] using h_mem_filter_snd
  set C : padic_alg_cl_abbrev p := (n.choose k : padic_alg_cl_abbrev p) with h_c_def_3
  set q : padic_alg_cl_abbrev p := β ^ (n - k) with hq
  have valuation_compat_2 : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos main_result_q_submodule_and_formal_series).ne'
  have zero_character_bounded_denominator : q ≠ 0 := pow_ne_zero _ hβ
  have hc_le_n : ‖C‖ ≤ 1 := norm_nat_coe_le_one _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc main_result_q_submodule_and_formal_series
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : padic_alg_cl_abbrev p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : padic_alg_cl_abbrev p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have g23_has_valuation_one : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : padic_alg_cl_abbrev p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero valuation_compat_2 zero_character_bounded_denominator)) (norm_nonneg _) hM
  have product_le_exponential : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : padic_alg_cl_abbrev p)‖]
    exact mul_le_mul hT (hl.1 _ _ valuation_compat_2 zero_character_bounded_denominator) (norm_nonneg _) hM
  have card_le_two_pow_threshold : ‖c * C * q * (l q - ((n - k : ℕ) : padic_alg_cl_abbrev p) * l β)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : padic_alg_cl_abbrev p)‖]
    exact mul_le_mul hT (norm_frobenius_power_minus_linear hl hβ _) (norm_nonneg _) hM
  have complex_expression_le_bound : ‖c * q * (C * l C)‖ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : padic_alg_cl_abbrev p)‖]
    exact mul_le_mul (hc main_result_q_submodule_and_formal_series) (norm_j_times_frobenius_j_le_p hl _) (norm_nonneg _) hM
  exact (norm_triangle_inequality_ultrametric _ _).trans (max_le ((norm_triangle_inequality_ultrametric _ _).trans
    (max_le ((norm_triangle_inequality_ultrametric _ _).trans (max_le g23_has_valuation_one product_le_exponential)) card_le_two_pow_threshold)) complex_expression_le_bound)

theorem val_poly_eval_eq {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (P : (padic_alg_cl_abbrev p)[X]) :
    map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup a true s 0 P :=
  Classical.choose_spec (exists_valuation_ext p a true s 0) P

theorem val_poly_lower_bound_coefficient {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (P : (padic_alg_cl_abbrev p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) := by
  rw [val_poly_eval_eq]
  unfold weighted_support_sup
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h

theorem taylor_coeff_log_bound {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s t : ℝ) (P : (padic_alg_cl_abbrev p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) ≤ mk t 0 := by
  rw [val_poly_eval_eq]
  unfold weighted_support_sup
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact mk_add_zero_le_mono (h n (mem_support_iff.mp hn))

theorem constant_polynomial_valuation_bound_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s t : ℝ) (e : padic_alg_cl_abbrev p)
    (he : ‖e‖ ≤ Real.exp t) :
    map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C e)) ≤ mk t 0 := by
  refine taylor_coeff_log_bound a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn

theorem prime_valuation_lower_bound {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) :
    mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 ≤ map_scalar_mult a true s 0 (p : ratfunc_over_padic_algcl p) := by
  have hp : (p : padic_alg_cl_abbrev p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : ratfunc_over_padic_algcl p) = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C (p : padic_alg_cl_abbrev p)) := by simp
  have h := val_poly_lower_bound_coefficient a s (C (p : padic_alg_cl_abbrev p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h

theorem linear_factor_valuation_bound {p : ℕ} [Fact p.Prime] (a b : padic_alg_cl_abbrev p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (X - C b)) ≤ mk s 0 := by
  refine taylor_coeff_log_bound a s s _ fun n hn => ?_
  rcases n with _ | _ | n
  · simp only [ex, sub_comp, X_comp, C_comp, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add] at hn ⊢
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hn
    rw [norm_sub_rev] at hpos
    have := (Real.log_le_iff_le_exp hpos).mpr hb
    rw [norm_sub_rev]
    simpa using this
  · simp [ex, coeff_X] at hn ⊢
  · exfalso
    apply hn
    simp [ex, coeff_X]

theorem taylor_sum_valuation_bound {p : ℕ} [Fact p.Prime] (a b : padic_alg_cl_abbrev p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → padic_alg_cl_abbrev p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (∑ k ∈ Finset.range N, C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (constant_polynomial_valuation_bound_padic_valuation_gauss_norm a s _ _ (h k hk)) (pow_le_pow_left' (linear_factor_valuation_bound a b s hb) k)
    _ = mk t 0 := by
        rw [mk_add_zero_pow, mk_add_zero_mul]
        congr 1
        ring

theorem taylor_natDegree_eq {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]

theorem taylor_coefficient_change_of_origin {p : ℕ} [Fact p.Prime] (a b : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [taylor_natDegree_eq]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring

theorem polynomial_comp_sum_expansion {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → padic_alg_cl_abbrev p) (q : (padic_alg_cl_abbrev p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]

theorem additive_polynomial_map_expansion {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    taylor_twist_by_linear_map l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [taylor_twist_by_linear_map, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [taylor_natDegree_eq]; exact Nat.lt_succ_self _), polynomial_comp_sum_expansion]

theorem taylor_reconstruction {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [taylor_natDegree_eq]; exact Nat.lt_succ_self (P.natDegree))]
  rw [polynomial_comp_sum_expansion]

theorem binomial_shift_identity {p : ℕ} [Fact p.Prime] (a b : padic_alg_cl_abbrev p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      (X - C a) ^ n := by
  have e : X - C a = (X - C b) + C (b - a) := by rw [C_sub]; ring
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢; omega
  rw [e, add_pow, ← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem derivative_binomial_shift_identity {p : ℕ} [Fact p.Prime] (a b : padic_alg_cl_abbrev p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : padic_alg_cl_abbrev p) * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (padic_alg_cl_abbrev p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← binomial_shift_identity a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have logHeight_nat_bound : ((m + 1 - k : ℕ) : padic_alg_cl_abbrev p) * ((m + 1).choose k : padic_alg_cl_abbrev p) =
      ((m + 1 : ℕ) : padic_alg_cl_abbrev p) * (m.choose k : padic_alg_cl_abbrev p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [logHeight_nat_bound, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : padic_alg_cl_abbrev p) * ((m + 1).choose k : padic_alg_cl_abbrev p) = 0 := by
      rw [logHeight_nat_bound, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp

theorem derivative_taylor_expansion {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (padic_alg_cl_abbrev p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [taylor_reconstruction a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp

theorem double_sum_rearrangement {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → padic_alg_cl_abbrev p) (u : ℕ → ℕ → padic_alg_cl_abbrev p)
    (Y : (padic_alg_cl_abbrev p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring

theorem additive_map_difference_expansion {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (a b : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    taylor_twist_by_linear_map l b P - taylor_twist_by_linear_map l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : padic_alg_cl_abbrev p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : taylor_twist_by_linear_map l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [additive_polynomial_map_expansion l a P, ← double_sum_rearrangement]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [binomial_shift_identity a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : padic_alg_cl_abbrev p) * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [derivative_taylor_expansion a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← double_sum_rearrangement]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [derivative_binomial_shift_identity a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [additive_polynomial_map_expansion l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem norm_power_bound_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (c β : padic_alg_cl_abbrev p) (s L : ℝ) (n k : ℕ) (main_result_q_submodule_and_formal_series : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub main_result_q_submodule_and_formal_series]
      congr 1
      ring

theorem polynomial_taylor_remainder_bound {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (a b : padic_alg_cl_abbrev p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (padic_alg_cl_abbrev p)[X]) :
    map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)
      (taylor_twist_by_linear_map l b P - taylor_twist_by_linear_map l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      map_scalar_mult a true s 0 (p : ratfunc_over_padic_algcl p) * map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [taylor_twist_by_linear_map, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [taylor_reconstruction a P]
    simp [h]
  obtain ⟨n0, quadratic_form_real_part_nonnegativity, hmax⟩ := Finset.exists_max_image (ex a P).support
    (fun n => Real.log ‖(ex a P).coeff n‖ + n * s) (Polynomial.nonempty_support_iff.mpr hex)
  have hc : ∀ n, ‖(ex a P).coeff n‖ ≤
      Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - n * s) := by
    intro n
    by_cases h0 : (ex a P).coeff n = 0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    · have h1 := hmax n (mem_support_iff.mpr h0)
      have hpos : 0 < ‖(ex a P).coeff n‖ := norm_pos_iff.mpr h0
      rw [← Real.log_le_iff_le_exp hpos]
      linarith
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hp : (p : padic_alg_cl_abbrev p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h_sum_bound_2 : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : padic_alg_cl_abbrev p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : padic_alg_cl_abbrev p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases main_result_q_submodule_and_formal_series : k ≤ n
      · have h1 := norm_power_bound_padic_valuation_gauss_norm _ _ s _ n k main_result_q_submodule_and_formal_series (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact norm_nat_coe_le_one _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp main_result_q_submodule_and_formal_series)]
        simpa using hM
    have h1 := norm_frobenius_sum_product_error hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k)) hM hT
    rw [← taylor_coefficient_change_of_origin] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : padic_alg_cl_abbrev p) * l (b - a))‖ ≤
        ‖(p : padic_alg_cl_abbrev p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_bound_by_max _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        norm_binomial_frobenius_error hl _ _ hβ n k hM fun main_result_q_submodule_and_formal_series => norm_power_bound_padic_valuation_gauss_norm _ _ s _ n k main_result_q_submodule_and_formal_series (hc n) hb
    have e : ∀ x y z : padic_alg_cl_abbrev p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : padic_alg_cl_abbrev p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : padic_alg_cl_abbrev p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (norm_triangle_inequality_ultrametric _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : padic_alg_cl_abbrev p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : padic_alg_cl_abbrev p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [additive_map_difference_expansion]
  calc _ ≤ mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        taylor_sum_valuation_bound a b s _ hb _ _ h_sum_bound_2
    _ = mk (Real.log ‖(p : padic_alg_cl_abbrev p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (mk_add_zero_mul _ _).symm
    _ ≤ _ := mul_le_mul' (prime_valuation_lower_bound a s) (val_poly_lower_bound_coefficient a s P n0 (mem_support_iff.mp quadratic_form_real_part_nonnegativity))

theorem teichmuller_taylor_remainder_bound (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (a b : padic_alg_cl_abbrev p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : ratfunc_over_padic_algcl p) :
    map_scalar_mult a true s 0 (frobenius_lift_quotient_rule l b g - frobenius_lift_quotient_rule l a g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) ((b - a) * l (b - a)) * norm_quotient_bound p g) ≤
      map_scalar_mult a true s 0 (p : ratfunc_over_padic_algcl p) * map_scalar_mult a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (padic_alg_cl_abbrev p)[X], norm_quotient_bound p (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) =
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (derivative P) := (Classical.choose_spec (exists_p_ratfunc_derivative p)).2
  have h_divisibility_2 : ∀ x : padic_alg_cl_abbrev p, algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C x) = algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (padic_alg_cl_abbrev p) (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p), Polynomial.algebraMap_eq]
  have h_valuation_bound_7 : norm_quotient_bound p g = (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom *
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (derivative g.num) - algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num *
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (derivative g.denom)) /
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : frobenius_lift_quotient_rule l b g - frobenius_lift_quotient_rule l a g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) ((b - a) * l (b - a)) * norm_quotient_bound p g =
      (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)
        (taylor_twist_by_linear_map l b g.num - taylor_twist_by_linear_map l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)
        (taylor_twist_by_linear_map l b g.denom - taylor_twist_by_linear_map l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) /
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ^ 2 := by
    unfold frobenius_lift_quotient_rule
    rw [h_valuation_bound_7]
    simp only [map_sub, map_mul, h_divisibility_2]
    ring
  set v := map_scalar_mult a true s 0
  have hA : v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)
        (taylor_twist_by_linear_map l b g.num - taylor_twist_by_linear_map l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)
        (taylor_twist_by_linear_map l b g.denom - taylor_twist_by_linear_map l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) ≤
      v (p : ratfunc_over_padic_algcl p) * v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num) *
        v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) *
            (v (p : ratfunc_over_padic_algcl p) * v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num)) :=
            mul_le_mul' le_rfl (polynomial_taylor_remainder_bound l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num) *
            (v (p : ratfunc_over_padic_algcl p) * v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom)) :=
            mul_le_mul' le_rfl (polynomial_taylor_remainder_bound l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : ratfunc_over_padic_algcl p) * v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num) *
        v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) * (v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]

def epsilon_ball_pick {p : ℕ} [Fact p.Prime] (s : ℝ) (x : padic_alg_cl_abbrev p) : padic_alg_cl_abbrev p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s

abbrev ball_data_type {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) : Type :=
  Option {x : padic_alg_cl_abbrev p // ‖x - a‖ ≤ Real.exp s ∧ epsilon_ball_pick s x = x}

def nearest_in_finset {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (s : ℝ) (x : padic_alg_cl_abbrev p) : padic_alg_cl_abbrev p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x

def resolve_ball_data {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a : padic_alg_cl_abbrev p) (s : ℝ) : ball_data_type a s → padic_alg_cl_abbrev p
  | none => a
  | some x => nearest_in_finset Z s x.1

def ball_data_sign {p : ℕ} [Fact p.Prime] {a : padic_alg_cl_abbrev p} {s : ℝ} : ball_data_type a s → ℤ
  | none => 1
  | some _ => -1

theorem gamma_mk_mul_padic_valuation_gauss_norm (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem gamma_mk_inv (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem gamma_mk_fst_padic_valuation_gauss_norm (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  simp [log_cubed_bound, mk]

theorem gamma_mk_snd_padic_valuation_gauss_norm (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  simp [valuation_int_part, mk]

theorem gamma_zero_fst : log_cubed_bound 0 = 0 := by simp [log_cubed_bound]

theorem gamma_zero_snd : valuation_int_part 0 = 0 := by simp [valuation_int_part]

theorem gamma_nonzero_decomp (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem gamma_mk_le_iff_padic_valuation_gauss_norm (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem gamma_one_eq_mk : (1 : Γ) = mk 0 0 := rfl

theorem valuation_quotient_rule_padic_valuation_gauss_norm (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    log_cubed_bound (γ / δ) = log_cubed_bound γ - log_cubed_bound δ := by
  obtain ⟨x, k, rfl⟩ := gamma_nonzero_decomp γ hγ
  obtain ⟨y, j, rfl⟩ := gamma_nonzero_decomp δ hδ
  rw [div_eq_mul_inv, gamma_mk_inv, gamma_mk_mul_padic_valuation_gauss_norm]
  simp only [gamma_mk_fst_padic_valuation_gauss_norm]; ring

theorem valuation_quotient_rule_alt (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    valuation_int_part (γ / δ) = valuation_int_part γ - valuation_int_part δ := by
  obtain ⟨x, k, rfl⟩ := gamma_nonzero_decomp γ hγ
  obtain ⟨y, j, rfl⟩ := gamma_nonzero_decomp δ hδ
  rw [div_eq_mul_inv, gamma_mk_inv, gamma_mk_mul_padic_valuation_gauss_norm]
  simp only [gamma_mk_snd_padic_valuation_gauss_norm]; ring

theorem valuation_via_num_denom {p : ℕ} [Fact p.Prime] (v : Valuation (ratfunc_over_padic_algcl p) Γ) (g : ratfunc_over_padic_algcl p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num) / v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) ∧
    v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num) ≠ 0 ∧
    v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g

theorem valuation_agree_on_polynomials_implies_all {p : ℕ} [Fact p.Prime] (v w : Valuation (ratfunc_over_padic_algcl p) Γ)
    (h : ∀ P, log_cubed_bound (v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P)) = log_cubed_bound (w (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P)))
    (g : ratfunc_over_padic_algcl p) : log_cubed_bound (v g) = log_cubed_bound (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨boolean_component_weight, hv1, global_presentation_existence_conjecture_trivial⟩ := valuation_via_num_denom v g hg
  obtain ⟨hw, hw1, exists_lift_with_decomposition⟩ := valuation_via_num_denom w g hg
  rw [boolean_component_weight, hw, valuation_quotient_rule_padic_valuation_gauss_norm _ _ hv1 global_presentation_existence_conjecture_trivial, valuation_quotient_rule_padic_valuation_gauss_norm _ _ hw1 exists_lift_with_decomposition, h, h]

theorem valuation_trivial_on_polynomials_implies_all {p : ℕ} [Fact p.Prime] (v : Valuation (ratfunc_over_padic_algcl p) Γ)
    (h : ∀ P, valuation_int_part (v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P)) = 0) (g : ratfunc_over_padic_algcl p) : valuation_int_part (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, gamma_zero_snd]
  obtain ⟨boolean_component_weight, hv1, global_presentation_existence_conjecture_trivial⟩ := valuation_via_num_denom v g hg
  rw [boolean_component_weight, valuation_quotient_rule_alt _ _ hv1 global_presentation_existence_conjecture_trivial, h, h, sub_zero]

theorem newton_polygon_via_algebra_map {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (padic_alg_cl_abbrev p)[X]) : map_scalar_mult a t s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup a t s k P := by
  unfold map_scalar_mult; exact Classical.choose_spec (exists_valuation_ext p a t s k) P

theorem ex_equals_taylor {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl

theorem ex_nonzero_of_nonzero {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [ex_equals_taylor, Ne, taylor_eq_zero]; exact h

theorem newton_polygon_zero_poly {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ) :
    weighted_support_sup a t s k (0 : (padic_alg_cl_abbrev p)[X]) = 0 := by
  simp only [weighted_support_sup, ex, zero_comp, support_zero, Finset.sup_empty]; rfl

theorem newton_polygon_achieved_at_support {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ)
    (P : (padic_alg_cl_abbrev p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      weighted_support_sup a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold weighted_support_sup
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (ex_nonzero_of_nonzero a P h)) _

theorem newton_polygon_lower_bound {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ weighted_support_sup a true s k P := by
  unfold weighted_support_sup
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn

theorem newton_polygon_log_bound {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ log_cubed_bound (weighted_support_sup a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := newton_polygon_achieved_at_support a s k P hP
  have hle := newton_polygon_lower_bound a s k P n hn
  rw [he] at hle ⊢
  rw [gamma_mk_fst_padic_valuation_gauss_norm]
  rcases (gamma_mk_le_iff_padic_valuation_gauss_norm _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem taylor_coefficient_log_bound {p : ℕ} [Fact p.Prime] (Q : (padic_alg_cl_abbrev p)[X]) (t : padic_alg_cl_abbrev p) (s M : ℝ)
    (ht : ‖t‖ ≤ Real.exp s) (hM : ∀ m, Q.coeff m ≠ 0 → Real.log ‖Q.coeff m‖ + m * s ≤ M)
    (n : ℕ) (hn : (taylor t Q).coeff n ≠ 0) : Real.log ‖(taylor t Q).coeff n‖ + n * s ≤ M := by
  have key : ‖(taylor t Q).coeff n‖ ≤ Real.exp (M - n * s) := by
    rw [taylor_coeff, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro i _
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    by_cases hq : Q.coeff (i + n) = 0
    · rw [hq, norm_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
    have h1 := hM _ hq
    have hc : ‖(((i + n).choose n : ℕ) : padic_alg_cl_abbrev p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (padic_alg_cl_abbrev p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : padic_alg_cl_abbrev p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith

theorem newton_polygon_shift_invariance {p : ℕ} [Fact p.Prime] (a b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (padic_alg_cl_abbrev p)[X]) :
    log_cubed_bound (weighted_support_sup b true s k P) = log_cubed_bound (weighted_support_sup a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [newton_polygon_zero_poly, newton_polygon_zero_poly]
  have gen : ∀ (c d : padic_alg_cl_abbrev p) (product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm : ℤ), ‖d - c‖ ≤ Real.exp s →
      log_cubed_bound (weighted_support_sup d true s product_le_c_m_sq_both_le_m P) ≤ log_cubed_bound (weighted_support_sup c true s product_le_c_m_sq_one_le_cm P) := by
    intro c d product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm hcd
    obtain ⟨n, hn, he⟩ := newton_polygon_achieved_at_support d s product_le_c_m_sq_both_le_m P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [ex_equals_taylor, ex_equals_taylor, taylor_taylor, sub_add_cancel]
    rw [he, gamma_mk_fst_padic_valuation_gauss_norm]
    rw [hex] at hn ⊢
    exact taylor_coefficient_log_bound (ex c P) (d - c) s _ hcd
      (fun m hm => newton_polygon_log_bound c s product_le_c_m_sq_one_le_cm P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))

theorem algebra_map_constant_polynomial {p : ℕ} [Fact p.Prime] (x : padic_alg_cl_abbrev p) :
    algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (padic_alg_cl_abbrev p) (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p)]; rfl

theorem newton_polygon_of_constant {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (x : padic_alg_cl_abbrev p)
    (hx : x ≠ 0) : weighted_support_sup a true s k (C x) = mk (Real.log ‖x‖) 0 := by
  unfold weighted_support_sup ex; rw [C_comp, support_C hx, Finset.sup_singleton]
  simp

theorem valuation_of_element_is_log_norm {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (x : padic_alg_cl_abbrev p)
    (hx : x ≠ 0) : map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) = mk (Real.log ‖x‖) 0 := by
  rw [algebra_map_constant_polynomial, newton_polygon_via_algebra_map, newton_polygon_of_constant _ _ _ _ hx]

theorem valuation_of_element_has_zero_second_component {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (x : padic_alg_cl_abbrev p) :
    valuation_int_part (map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, gamma_zero_snd]
  rw [valuation_of_element_is_log_norm _ _ _ _ hx, gamma_mk_snd_padic_valuation_gauss_norm]; rfl

theorem valuation_of_p_lt_one_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) :
    map_scalar_mult a true s 0 (p : ratfunc_over_padic_algcl p) < 1 := by
  have hp0 : (p : padic_alg_cl_abbrev p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : padic_alg_cl_abbrev p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]; exact PadicAlgCl.norm_extends p _
  have nonvanishing_log_representation : Real.log ‖(p : padic_alg_cl_abbrev p)‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hp0) (hn ▸ Padic.norm_p_lt_one)
  rw [← map_natCast (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p)) p, valuation_of_element_is_log_norm _ _ _ _ hp0,
    gamma_one_eq_mk, lt_iff_not_ge, gamma_mk_le_iff_padic_valuation_gauss_norm]
  rintro (h | ⟨h, -⟩) <;> linarith

theorem valuation_has_zero_second_component {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (g : ratfunc_over_padic_algcl p) :
    valuation_int_part (map_scalar_mult a true s 0 g) = 0 := by
  refine valuation_trivial_on_polynomials_implies_all _ (fun P => ?_) g
  rw [newton_polygon_via_algebra_map]
  by_cases hP : P = 0
  · rw [hP, newton_polygon_zero_poly, gamma_zero_snd]
  obtain ⟨n, -, he⟩ := newton_polygon_achieved_at_support a s 0 P hP
  rw [he, gamma_mk_snd_padic_valuation_gauss_norm]; simp

theorem valuation_of_polynomial_equals_valuation_of_element {p : ℕ} [Fact p.Prime] (a ρ : padic_alg_cl_abbrev p) (s : ℝ) (hρ : ρ ≠ 0)
    (term_wykgtk : Real.log ‖ρ‖ = s) (P : (padic_alg_cl_abbrev p)[X]) : ∃ x : padic_alg_cl_abbrev p,
      map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) =
        map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨n, hn, he⟩ := newton_polygon_achieved_at_support a s 0 P hP
  have hc := mem_support_iff.mp hn
  refine ⟨(ex a P).coeff n * ρ ^ n, ?_⟩
  rw [newton_polygon_via_algebra_map, he, valuation_of_element_is_log_norm _ _ _ _ (mul_ne_zero hc (pow_ne_zero _ hρ)),
    norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)), Real.log_pow, term_wykgtk]
  simp

theorem valuation_of_element_surjective_onto {p : ℕ} [Fact p.Prime] (a ρ : padic_alg_cl_abbrev p) (s : ℝ) (hρ : ρ ≠ 0)
    (term_wykgtk : Real.log ‖ρ‖ = s) (g : ratfunc_over_padic_algcl p) :
    ∃ x : padic_alg_cl_abbrev p, map_scalar_mult a true s 0 g = map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨boolean_component_weight, -, -⟩ := valuation_via_num_denom (map_scalar_mult a true s 0) g hg
  obtain ⟨x, hx⟩ := valuation_of_polynomial_equals_valuation_of_element a ρ s hρ term_wykgtk g.num
  obtain ⟨y, hy⟩ := valuation_of_polynomial_equals_valuation_of_element a ρ s hρ term_wykgtk g.denom
  exact ⟨x / y, by rw [boolean_component_weight, hx, hy, ← map_div₀ (map_scalar_mult a true s 0),
    ← map_div₀ (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p))]⟩

theorem approximation_within_exp_s {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a : padic_alg_cl_abbrev p) (s : ℝ)
    (d : ball_data_type a s) : ‖resolve_ball_data Z a s d - a‖ ≤ Real.exp s := by
  rcases d with _ | ⟨x, hx, -⟩
  · simp [resolve_ball_data, (Real.exp_pos s).le]
  · simp only [resolve_ball_data, nearest_in_finset]
    split_ifs with h
    · have he := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) h
      calc ‖Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - a‖
          = ‖(Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - x) + (x - a)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ Real.exp s := max_le he.2.le hx
    · exact hx

theorem existence_of_transcendental_element_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (a ρ : padic_alg_cl_abbrev p) (s : ℝ) (hρ : ρ ≠ 0)
    (term_wykgtk : Real.log ‖ρ‖ = s) :
    ∃ σ : ratfunc_over_padic_algcl p, (∀ P : (padic_alg_cl_abbrev p)[X], map_scalar_mult a true s 0 (Polynomial.aeval σ P) =
        P.support.sup fun n => map_scalar_mult a true s 0 (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (padic_alg_cl_abbrev p)[X], map_scalar_mult a true s 0
        (g - Polynomial.aeval σ P / Polynomial.aeval σ Q) < map_scalar_mult a true s 0 g := by
  have hA : ∀ P : (padic_alg_cl_abbrev p)[X],
      Polynomial.aeval (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C ρ⁻¹ * (X - C a))) P =
        algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (P.comp (C ρ⁻¹ * (X - C a))) := fun P => by
    rw [Polynomial.aeval_algebraMap_apply, ← comp_eq_aeval]
  refine ⟨algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C ρ⁻¹ * (X - C a)), fun P => ?_, fun g hg => ?_⟩
  · rw [hA, newton_polygon_via_algebra_map]
    have hex : ex a (P.comp (C ρ⁻¹ * (X - C a))) = P.comp (C ρ⁻¹ * X) := by
      unfold ex
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    unfold weighted_support_sup; rw [hex]
    have hsupp : (P.comp (C ρ⁻¹ * X)).support = P.support := by
      ext n; simp [mem_support_iff, hρ]
    rw [hsupp]
    refine Finset.sup_congr rfl fun n hn => ?_
    have hc := mem_support_iff.mp hn
    rw [valuation_of_element_is_log_norm _ _ _ _ hc, comp_C_mul_X_coeff, norm_mul, norm_pow, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hc)
        (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hρ))),
      Real.log_pow, Real.log_inv, term_wykgtk]
    simp only [ite_true]
    congr 1
    · ring
    · simp
  · refine ⟨g.num.comp (C a + C ρ * X), g.denom.comp (C a + C ρ * X), ?_⟩
    have hX : (C a + C ρ * X).comp (C ρ⁻¹ * (X - C a)) = (X : (padic_alg_cl_abbrev p)[X]) := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hρ, C_1, one_mul, add_sub_cancel]
    rw [hA, hA, comp_assoc, comp_assoc, hX, comp_X, comp_X, RatFunc.num_div_denom, sub_self,
      map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)

theorem polynomial_image_in_adjoin_X {p : ℕ} [Fact p.Prime] (Q : (padic_alg_cl_abbrev p)[X]) :
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) Q ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨Q, by change aeval _ Q = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem adjoin_X_elements_are_polynomial_images {p : ℕ} [Fact p.Prime] (g : ratfunc_over_padic_algcl p)
    (hg : g ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)}) :
    ∃ P : (padic_alg_cl_abbrev p)[X], g = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  exact ⟨P, by change aeval _ P = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem derivative_commutes_with_algebra_map {p : ℕ} [Fact p.Prime] (P : (padic_alg_cl_abbrev p)[X]) :
    norm_quotient_bound p (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (derivative P) := by
  unfold norm_quotient_bound; exact (Classical.choose_spec (exists_p_ratfunc_derivative p)).2 P

theorem adjoin_X_closed_under_operations {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (s : ℝ) :
    ∀ g ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)},
      norm_quotient_bound p g ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)} ∧
      (∀ b, frobenius_lift_quotient_rule l b g ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)}) ∧
      ∀ b, 0 ≤ valuation_int_part (map_scalar_mult b true s (-1) g) := by
  intro g hg
  obtain ⟨P, rfl⟩ := adjoin_X_elements_are_polynomial_images g hg
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [derivative_commutes_with_algebra_map]; exact polynomial_image_in_adjoin_X _
  · unfold frobenius_lift_quotient_rule
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, one_pow, div_one, one_mul]
    exact Subalgebra.sub_mem _ (polynomial_image_in_adjoin_X _)
      (Subalgebra.mul_mem _ (polynomial_image_in_adjoin_X _) (polynomial_image_in_adjoin_X _))
  · rw [newton_polygon_via_algebra_map]
    by_cases hP : P = 0
    · rw [hP, newton_polygon_zero_poly, gamma_zero_snd]
    obtain ⟨n, -, he⟩ := newton_polygon_achieved_at_support b s (-1) P hP
    rw [he, gamma_mk_snd_padic_valuation_gauss_norm]; omega

theorem main_compilation_theorem (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (Z : Finset (padic_alg_cl_abbrev p)) (a c : padic_alg_cl_abbrev p) :
    (∀ d : ball_data_type a (Real.log ‖c‖), ‖resolve_ball_data Z a (Real.log ‖c‖) d - a‖ ≤ Real.exp (Real.log ‖c‖)) ∧
    map_scalar_mult a true (Real.log ‖c‖) 0 (p : ratfunc_over_padic_algcl p) < 1 ∧
    (∀ g, valuation_int_part (map_scalar_mult a true (Real.log ‖c‖) 0 g) = 0) ∧
    (∀ (b : padic_alg_cl_abbrev p) (k : ℤ) (g : ratfunc_over_padic_algcl p), ‖b - a‖ ≤ Real.exp (Real.log ‖c‖) →
      log_cubed_bound (map_scalar_mult b true (Real.log ‖c‖) k g) = log_cubed_bound (map_scalar_mult a true (Real.log ‖c‖) 0 g)) ∧
    (∀ (b : padic_alg_cl_abbrev p) (k : ℤ) (x : padic_alg_cl_abbrev p), valuation_int_part (map_scalar_mult b true (Real.log ‖c‖) k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)) = 0) ∧
    (∀ g, ∃ x : padic_alg_cl_abbrev p, map_scalar_mult a true (Real.log ‖c‖) 0 g =
      map_scalar_mult a true (Real.log ‖c‖) 0 (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)) ∧
    (∃ s : ratfunc_over_padic_algcl p, (∀ P : (padic_alg_cl_abbrev p)[X], map_scalar_mult a true (Real.log ‖c‖) 0 (Polynomial.aeval s P) =
        P.support.sup fun n => map_scalar_mult a true (Real.log ‖c‖) 0 (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (padic_alg_cl_abbrev p)[X], map_scalar_mult a true (Real.log ‖c‖) 0
        (g - Polynomial.aeval s P / Polynomial.aeval s Q) < map_scalar_mult a true (Real.log ‖c‖) 0 g) ∧
    (∀ g ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)},
      norm_quotient_bound p g ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)} ∧
      (∀ b, frobenius_lift_quotient_rule l b g ∈ Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)}) ∧
      ∀ b, 0 ≤ valuation_int_part (map_scalar_mult b true (Real.log ‖c‖) (-1) g)) := by
  set s := Real.log ‖c‖ with hs
  obtain ⟨ρ, hρ, term_wykgtk⟩ : ∃ ρ : padic_alg_cl_abbrev p, ρ ≠ 0 ∧ Real.log ‖ρ‖ = s := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hs, hc]⟩
    · exact ⟨c, hc, rfl⟩
  refine ⟨fun d => approximation_within_exp_s Z a s d, valuation_of_p_lt_one_padic_valuation_gauss_norm a s, fun g => valuation_has_zero_second_component a s g,
    fun b k g hb => valuation_agree_on_polynomials_implies_all _ _ (fun P => ?_) g, fun b k x => valuation_of_element_has_zero_second_component b s k x,
    fun g => valuation_of_element_surjective_onto a ρ s hρ term_wykgtk g, existence_of_transcendental_element_padic_valuation_gauss_norm a ρ s hρ term_wykgtk,
    adjoin_X_closed_under_operations l s⟩
  rw [newton_polygon_via_algebra_map, newton_polygon_via_algebra_map]; exact newton_polygon_shift_invariance a b s k hb P

theorem mk_mul_mk_eq_mk_add (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_inv_eq_mk_neg_padic_valuation_gauss_norm (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem mk_zero_zero_equals_one_second : mk 0 0 = 1 := rfl

theorem mk_ne_zero_padic_valuation_gauss_norm_3 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_le_mk_iff_padic_valuation_gauss_norm_2 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem mk_lt_mk_iff_padic_valuation_gauss_norm_2 {x y : ℝ} {k j : ℤ} : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem valuation_of_mk_padic_valuation_gauss_norm (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  unfold valuation_int_part; rw [dif_neg (mk_ne_zero_padic_valuation_gauss_norm_3 x k)]; rfl

theorem unit_of_mk (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  unfold log_cubed_bound; rw [dif_neg (mk_ne_zero_padic_valuation_gauss_norm_3 x k)]; rfl

theorem exists_mk_representation {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem valuation_zero_padic_valuation_gauss_norm : valuation_int_part (0 : Γ) = 0 := by
  unfold valuation_int_part; simp

theorem valuation_one_padic_valuation_gauss_norm : valuation_int_part (1 : Γ) = 0 := by
  rw [← mk_zero_zero_equals_one_second, valuation_of_mk_padic_valuation_gauss_norm]; rfl

theorem valuation_mul_padic_valuation_gauss_norm {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_representation hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_representation hδ
  rw [mk_mul_mk_eq_mk_add, valuation_of_mk_padic_valuation_gauss_norm, valuation_of_mk_padic_valuation_gauss_norm, valuation_of_mk_padic_valuation_gauss_norm]; ring

theorem unit_mul_padic_valuation_gauss_norm {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : log_cubed_bound (γ * δ) = log_cubed_bound γ + log_cubed_bound δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_representation hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_representation hδ
  rw [mk_mul_mk_eq_mk_add, unit_of_mk, unit_of_mk, unit_of_mk]

theorem valuation_inv_padic_valuation_gauss_norm (γ : Γ) : valuation_int_part γ⁻¹ = -valuation_int_part γ := by
  by_cases h : γ = 0
  · subst h; rw [inv_zero, valuation_zero_padic_valuation_gauss_norm]; rfl
  obtain ⟨x, k, rfl⟩ := exists_mk_representation h
  rw [mk_inv_eq_mk_neg_padic_valuation_gauss_norm, valuation_of_mk_padic_valuation_gauss_norm, valuation_of_mk_padic_valuation_gauss_norm]

theorem mk_unit_valuation {γ : Γ} (h : γ ≠ 0) : γ = mk (log_cubed_bound γ) (-valuation_int_part γ) := by
  obtain ⟨x, k, rfl⟩ := exists_mk_representation h
  rw [unit_of_mk, valuation_of_mk_padic_valuation_gauss_norm, neg_neg]

theorem gauss_valuation_of_C {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) {x : padic_alg_cl_abbrev p}
    (hx : x ≠ 0) : weighted_support_sup b true s k (C x) = mk (Real.log ‖x‖) 0 := by
  have h1 : ex b (C x) = C x := by simp [ex]
  unfold weighted_support_sup; rw [h1, support_C hx, Finset.sup_singleton]; simp

theorem gauss_valuation_of_X_sub_C {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) :
    weighted_support_sup b true s k (X - C b) = mk s k := by
  have h1 : ex b (X - C b) = X := by simp [ex]
  unfold weighted_support_sup; rw [h1, support_X, Finset.sup_singleton]; simp

def root_to_ring_hom {p : ℕ} [Fact p.Prime] (α : padic_alg_cl_abbrev p) : ratfunc_over_padic_algcl p :=
  algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (X - C α)

theorem gauss_valuation_compat_algebraMap {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X]) :
    map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup b true s k P :=
  Classical.choose_spec (exists_valuation_ext p b true s k) P

theorem alg_map_eq_poly_C_map {p : ℕ} [Fact p.Prime] (x : padic_alg_cl_abbrev p) :
    algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (padic_alg_cl_abbrev p) (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p), Polynomial.algebraMap_eq]

theorem valuation_of_algebra_map_eq_log {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) {x : padic_alg_cl_abbrev p}
    (hx : x ≠ 0) : map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) = mk (Real.log ‖x‖) 0 := by
  rw [alg_map_eq_poly_C_map, gauss_valuation_compat_algebraMap, gauss_valuation_of_C b s k hx]

theorem valuation_of_special_elem_eq_mk {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) :
    map_scalar_mult b true s k (root_to_ring_hom b) = mk s k := by
  unfold root_to_ring_hom; rw [gauss_valuation_compat_algebraMap, gauss_valuation_of_X_sub_C]

theorem valuation_of_alg_map_has_zero_exponent {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (k : ℤ) (x : padic_alg_cl_abbrev p) :
    valuation_int_part (map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, valuation_zero_padic_valuation_gauss_norm]
  rw [valuation_of_algebra_map_eq_log b s k hx, valuation_of_mk_padic_valuation_gauss_norm, neg_zero]

theorem special_elem_ne_zero {p : ℕ} [Fact p.Prime] (α : padic_alg_cl_abbrev p) : root_to_ring_hom α ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)

theorem special_elem_decomposition {p : ℕ} [Fact p.Prime] (b α : padic_alg_cl_abbrev p) :
    root_to_ring_hom α = root_to_ring_hom b + algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α) := by
  unfold root_to_ring_hom; rw [alg_map_eq_poly_C_map, ← map_add]; congr 1; rw [C_sub]; ring

theorem valuation_exponent_of_special_elem {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (α : padic_alg_cl_abbrev p) : valuation_int_part (map_scalar_mult b true s k (root_to_ring_hom α)) =
      if map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k then -k else 0 := by
  rw [special_elem_decomposition b α]
  split_ifs with h
  · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [valuation_of_special_elem_eq_mk]), valuation_of_special_elem_eq_mk,
      valuation_of_mk_padic_valuation_gauss_norm]
  · have kernel_nonzero_3 : map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) ≠ mk s k := by
      intro he
      have := valuation_of_alg_map_has_zero_exponent b s k (b - α)
      rw [he, valuation_of_mk_padic_valuation_gauss_norm] at this; exact hk (neg_eq_zero.mp this)
    have hlt : mk s k < map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) :=
      lt_of_le_of_ne (not_lt.mp h) (Ne.symm kernel_nonzero_3)
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [valuation_of_special_elem_eq_mk]), valuation_of_alg_map_has_zero_exponent]

theorem alg_map_poly_eq_leading_times_roots_prod {p : ℕ} [Fact p.Prime] (P : (padic_alg_cl_abbrev p)[X]) :
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P =
      algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) P.leadingCoeff * (P.roots.map root_to_ring_hom).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := padic_alg_cl_abbrev p) (p := P))
  conv_lhs => rw [← h]
  rw [map_mul, map_multiset_prod, Multiset.map_map, alg_map_eq_poly_C_map]; rfl

theorem valuation_multiplicative_exponent {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ) {x y : ratfunc_over_padic_algcl p}
    (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (V (x * y)) = valuation_int_part (V x) + valuation_int_part (V y) := by
  rw [map_mul]; exact valuation_mul_padic_valuation_gauss_norm ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy)

theorem map_special_elem_prod_ne_zero {p : ℕ} [Fact p.Prime] (M : Multiset (padic_alg_cl_abbrev p)) :
    (M.map root_to_ring_hom).prod ≠ 0 :=
  Multiset.prod_ne_zero (by simp [special_elem_ne_zero])

theorem valuation_exponent_of_prod {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ) (M : Multiset (padic_alg_cl_abbrev p)) :
    valuation_int_part (V (M.map root_to_ring_hom).prod) = (M.map fun α => valuation_int_part (V (root_to_ring_hom α))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [valuation_one_padic_valuation_gauss_norm]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      valuation_multiplicative_exponent V (special_elem_ne_zero a) (map_special_elem_prod_ne_zero M), ih]
    simp

theorem valuation_exponent_of_fraction {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ)
    (hV : ∀ x : padic_alg_cl_abbrev p, valuation_int_part (V (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)) = 0) (g : ratfunc_over_padic_algcl p) (hg : g ≠ 0) :
    valuation_int_part (V g) = (g.num.roots.map fun α => valuation_int_part (V (root_to_ring_hom α))).sum -
      (g.denom.roots.map fun α => valuation_int_part (V (root_to_ring_hom α))).sum := by
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn' : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) g.num.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hn
  have hd' : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) g.denom.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hd
  have hD : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) g.denom.leadingCoeff * (g.denom.roots.map root_to_ring_hom).prod
      ≠ 0 := mul_ne_zero hd' (map_special_elem_prod_ne_zero _)
  conv_lhs => rw [← RatFunc.num_div_denom g, alg_map_poly_eq_leading_times_roots_prod g.num, alg_map_poly_eq_leading_times_roots_prod g.denom]
  rw [div_eq_mul_inv, valuation_multiplicative_exponent V (mul_ne_zero hn' (map_special_elem_prod_ne_zero _))
      (inv_ne_zero hD), map_inv₀, valuation_inv_padic_valuation_gauss_norm,
    valuation_multiplicative_exponent V hn' (map_special_elem_prod_ne_zero _),
    valuation_multiplicative_exponent V hd' (map_special_elem_prod_ne_zero _),
    hV, hV, valuation_exponent_of_prod, valuation_exponent_of_prod]
  ring

theorem valuation_lt_iff_norm_lt_exp {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (α : padic_alg_cl_abbrev p) :
    map_scalar_mult b true s (-1) (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s (-1) ↔ ‖α - b‖ < Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => Real.exp_pos s, fun _ => zero_lt_iff.mpr (mk_ne_zero_padic_valuation_gauss_norm_3 _ _)⟩
  rw [valuation_of_algebra_map_eq_log b s _ h, mk_lt_mk_iff_padic_valuation_gauss_norm_2, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl h1

theorem valuation_lt_iff_norm_le_exp {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) (α : padic_alg_cl_abbrev p) :
    map_scalar_mult b true s 1 (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s 1 ↔ ‖α - b‖ ≤ Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => (Real.exp_pos s).le, fun _ => zero_lt_iff.mpr (mk_ne_zero_padic_valuation_gauss_norm_3 _ _)⟩
  rw [valuation_of_algebra_map_eq_log b s _ h, mk_lt_mk_iff_padic_valuation_gauss_norm_2, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact h1.le
    · exact h1.le
  · intro h1
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by norm_num⟩

theorem ultrametric_inequality_padic_valuation_gauss_norm_2 {p : ℕ} [Fact p.Prime] (x y z : padic_alg_cl_abbrev p) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem epsilon_ball_pick_approximates_x {p : ℕ} [Fact p.Prime] (s : ℝ) (x : padic_alg_cl_abbrev p) :
    ‖epsilon_ball_pick s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s) ⟨x, by simp [Real.exp_pos]⟩

theorem round_nearby_eq {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : padic_alg_cl_abbrev p}
    (h : ‖x - y‖ < Real.exp s) : epsilon_ball_pick s x = epsilon_ball_pick s y := by
  unfold epsilon_ball_pick; congr 1; funext z; apply propext; constructor
  · intro hz; exact lt_of_le_of_lt (ultrametric_inequality_padic_valuation_gauss_norm_2 z x y) (max_lt hz h)
  · intro hz; exact lt_of_le_of_lt (ultrametric_inequality_padic_valuation_gauss_norm_2 z y x) (max_lt hz (by rwa [norm_sub_rev]))

theorem round_idempotent_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (s : ℝ) (α : padic_alg_cl_abbrev p) : epsilon_ball_pick s (epsilon_ball_pick s α) = epsilon_ball_pick s α :=
  round_nearby_eq s (epsilon_ball_pick_approximates_x s α)

theorem round_eq_iff_near {p : ℕ} [Fact p.Prime] (s : ℝ) {x : padic_alg_cl_abbrev p} (hx : epsilon_ball_pick s x = x)
    (α : padic_alg_cl_abbrev p) : ‖α - x‖ < Real.exp s ↔ epsilon_ball_pick s α = x := by
  constructor
  · intro h; rw [round_nearby_eq s h, hx]
  · intro h; rw [← h, norm_sub_rev]; exact epsilon_ball_pick_approximates_x s α

theorem approx_within_exp_s {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (s : ℝ) (x : padic_alg_cl_abbrev p) :
    ‖nearest_in_finset Z s x - x‖ < Real.exp s := by
  unfold nearest_in_finset; split_ifs with h
  · obtain ⟨y, hy, h2⟩ := h
    exact (Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) ⟨y, hy, h2⟩).2
  · simp [Real.exp_pos]

theorem indicator_ball_eq {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (α : padic_alg_cl_abbrev p) :
    valuation_int_part (map_scalar_mult a true s 1 (root_to_ring_hom α)) = if ‖α - a‖ ≤ Real.exp s then -1 else 0 := by
  rw [valuation_exponent_of_special_elem a s one_ne_zero α]; simp only [valuation_lt_iff_norm_le_exp]

theorem indicator_round_fiber {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (s : ℝ) {x : padic_alg_cl_abbrev p}
    (hx : epsilon_ball_pick s x = x) (α : padic_alg_cl_abbrev p) :
    valuation_int_part (map_scalar_mult (nearest_in_finset Z s x) true s (-1) (root_to_ring_hom α)) = if epsilon_ball_pick s α = x then 1 else 0 := by
  rw [valuation_exponent_of_special_elem _ s (by norm_num) α]; simp only [valuation_lt_iff_norm_lt_exp]
  have : ‖α - nearest_in_finset Z s x‖ < Real.exp s ↔ epsilon_ball_pick s α = x := by
    rw [← round_eq_iff_near s hx α]; constructor
    · intro h
      exact lt_of_le_of_lt (ultrametric_inequality_padic_valuation_gauss_norm_2 α (nearest_in_finset Z s x) x) (max_lt h (approx_within_exp_s Z s x))
    · intro h
      exact lt_of_le_of_lt (ultrametric_inequality_padic_valuation_gauss_norm_2 α x (nearest_in_finset Z s x))
        (max_lt h (by rw [norm_sub_rev]; exact approx_within_exp_s Z s x))
  simp only [this, neg_neg]

def round_candidate {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (α : padic_alg_cl_abbrev p) : ball_data_type a s :=
  if h : ‖epsilon_ball_pick s α - a‖ ≤ Real.exp s ∧ epsilon_ball_pick s (epsilon_ball_pick s α) = epsilon_ball_pick s α then some ⟨epsilon_ball_pick s α, h⟩
  else none

theorem sum_cancels_with_none {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a : padic_alg_cl_abbrev p) (s : ℝ)
    (S : Finset (ball_data_type a s)) (α : padic_alg_cl_abbrev p) (h0 : none ∈ S) (h1 : round_candidate a s α ∈ S) :
    ∑ d ∈ S, valuation_int_part (map_scalar_mult (resolve_ball_data Z a s d) true s (ball_data_sign d) (root_to_ring_hom α)) = 0 := by
  by_cases hα : ‖α - a‖ ≤ Real.exp s
  · have boolean_component_weight : ‖epsilon_ball_pick s α - a‖ ≤ Real.exp s ∧ epsilon_ball_pick s (epsilon_ball_pick s α) = epsilon_ball_pick s α :=
      ⟨le_trans (ultrametric_inequality_padic_valuation_gauss_norm_2 _ α a) (max_le (epsilon_ball_pick_approximates_x s α).le hα),
        round_idempotent_padic_valuation_gauss_norm s α⟩
    have hd : round_candidate a s α = some ⟨epsilon_ball_pick s α, boolean_component_weight⟩ := by
      unfold round_candidate; rw [dif_pos boolean_component_weight]
    rw [hd] at h1
    have existence_special_eigenvector : ∀ d ∈ S, valuation_int_part (map_scalar_mult (resolve_ball_data Z a s d) true s (ball_data_sign d) (root_to_ring_hom α)) =
        (if d = none then -1 else 0) + (if d = some ⟨epsilon_ball_pick s α, boolean_component_weight⟩ then 1 else 0) := by
      intro d _
      rcases d with _ | x
      · show valuation_int_part (map_scalar_mult a true s 1 (root_to_ring_hom α)) = _
        rw [indicator_ball_eq, if_pos hα]; simp
      · show valuation_int_part (map_scalar_mult (nearest_in_finset Z s x.1) true s (-1) (root_to_ring_hom α)) = _
        rw [indicator_round_fiber Z s x.2.2 α, if_neg (Option.some_ne_none x), zero_add]
        by_cases hx : epsilon_ball_pick s α = x.1
        · obtain rfl : x = ⟨epsilon_ball_pick s α, boolean_component_weight⟩ := Subtype.ext hx.symm
          simp
        · rw [if_neg hx, if_neg (fun h => hx (congrArg Subtype.val (Option.some.inj h)).symm)]
    rw [Finset.sum_congr rfl existence_special_eigenvector, Finset.sum_add_distrib, Finset.sum_ite_eq' S none,
      Finset.sum_ite_eq' S, if_pos h0, if_pos h1]
    norm_num
  · apply Finset.sum_eq_zero; intro d _
    rcases d with _ | x
    · show valuation_int_part (map_scalar_mult a true s 1 (root_to_ring_hom α)) = 0
      rw [indicator_ball_eq, if_neg hα]
    · show valuation_int_part (map_scalar_mult (nearest_in_finset Z s x.1) true s (-1) (root_to_ring_hom α)) = 0
      rw [indicator_round_fiber Z s x.2.2 α, if_neg]; intro h; apply hα
      exact le_trans (ultrametric_inequality_padic_valuation_gauss_norm_2 α x.1 a)
        (max_le ((round_eq_iff_near s x.2.2 α).mpr h).le x.2.1)

theorem nonmatching_candidate_gives_zero {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a : padic_alg_cl_abbrev p) (s : ℝ)
    (x : {x : padic_alg_cl_abbrev p // ‖x - a‖ ≤ Real.exp s ∧ epsilon_ball_pick s x = x}) (α : padic_alg_cl_abbrev p)
    (h : round_candidate a s α ≠ some x) :
    valuation_int_part (map_scalar_mult (nearest_in_finset Z s x.1) true s (-1) (root_to_ring_hom α)) = 0 := by
  rw [indicator_round_fiber Z s x.2.2 α, if_neg]; intro he; apply h
  unfold round_candidate
  rw [dif_pos (by rw [he]; exact x.2)]; congr 1; exact Subtype.ext he

theorem finset_sum_multiset_map_swap {ι β : Type*} (S : Finset ι) (M : Multiset β) (f : ι → β → ℤ) :
    ∑ d ∈ S, (M.map (f d)).sum = (M.map fun α => ∑ d ∈ S, f d α).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Finset.sum_add_distrib, ih]

def relevant_candidates {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (s : ℝ) (g : ratfunc_over_padic_algcl p) : Finset (ball_data_type a s) :=
  insert none ((g.num.roots + g.denom.roots).toFinset.image (round_candidate a s))

theorem irrelevant_candidate_gives_zero {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a : padic_alg_cl_abbrev p) (s : ℝ)
    (g : ratfunc_over_padic_algcl p) (d : ball_data_type a s) (hd : d ∉ relevant_candidates a s g) :
    valuation_int_part (map_scalar_mult (resolve_ball_data Z a s d) true s (ball_data_sign d) g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero, valuation_zero_padic_valuation_gauss_norm]
  rcases d with _ | x
  · exact absurd (Finset.mem_insert_self _ _) hd
  rw [valuation_exponent_of_fraction _ (valuation_of_alg_map_has_zero_exponent _ _ _) g hg]
  have hz : ∀ α ∈ g.num.roots + g.denom.roots,
      valuation_int_part (map_scalar_mult (resolve_ball_data Z a s (some x)) true s (ball_data_sign (some x)) (root_to_ring_hom α)) = 0 := by
    intro α hα; apply nonmatching_candidate_gives_zero; intro he; apply hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, he⟩)
  rw [Multiset.sum_eq_zero, Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inr hα))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inl hα))

theorem nonzero_evals_finite {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a : padic_alg_cl_abbrev p) (s : ℝ) (g : ratfunc_over_padic_algcl p) :
    {d : ball_data_type a s | valuation_int_part (map_scalar_mult (resolve_ball_data Z a s d) true s (ball_data_sign d) g) ≠ 0}.Finite :=
  (relevant_candidates a s g).finite_toSet.subset fun d hd => by
    by_contra h; exact hd (irrelevant_candidate_gives_zero Z a s g d h)

theorem finsum_evals_eq_zero {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a : padic_alg_cl_abbrev p) (s : ℝ) (g : ratfunc_over_padic_algcl p) :
    ∑ᶠ d : ball_data_type a s, valuation_int_part (map_scalar_mult (resolve_ball_data Z a s d) true s (ball_data_sign d) g) = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := relevant_candidates a s g) fun d hd => by
    by_contra h; exact (Function.mem_support.mp hd) (irrelevant_candidate_gives_zero Z a s g d h)]
  by_cases hg : g = 0
  · apply Finset.sum_eq_zero; intro d _; rw [hg, map_zero, valuation_zero_padic_valuation_gauss_norm]
  rw [Finset.sum_congr rfl fun d _ => valuation_exponent_of_fraction _ (valuation_of_alg_map_has_zero_exponent _ _ _) g hg,
    Finset.sum_sub_distrib, finset_sum_multiset_map_swap, finset_sum_multiset_map_swap, Multiset.sum_eq_zero,
    Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact sum_cancels_with_none Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact sum_cancels_with_none Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩))

theorem valuation_quotient_lt_one_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ) {x y : ratfunc_over_padic_algcl p}
    (hy : y ≠ 0) (h : V x < V y) : V (x / y) < 1 := by
  rw [Valuation.map_div]; exact (div_lt_one₀ (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hy))).mpr h

theorem valuation_one_near_one_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ) {x : ratfunc_over_padic_algcl p}
    (h : V (x - 1) < 1) : V x = 1 := by
  have := Valuation.map_one_add_of_lt V h; rwa [add_sub_cancel] at this

theorem valuation_prod_near_one {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ) {x y : ratfunc_over_padic_algcl p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]; apply Valuation.map_add_lt V
  · rw [map_mul, valuation_one_near_one_padic_valuation_gauss_norm V hx, one_mul]; exact hy
  · exact hx

theorem valuation_div_near_one_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ) {x y : ratfunc_over_padic_algcl p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_sub, Valuation.map_neg, map_one] at hy; exact lt_irrefl _ hy
  have : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [this, Valuation.map_div, valuation_one_near_one_padic_valuation_gauss_norm V hy, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub V _ _) (max_lt hx hy)

theorem valuation_multiset_prod_near_one {p : ℕ} [Fact p.Prime] (V : Valuation (ratfunc_over_padic_algcl p) Γ) (u : padic_alg_cl_abbrev p → ratfunc_over_padic_algcl p)
    (hu : ∀ α, V (u α - 1) < 1) (M : Multiset (padic_alg_cl_abbrev p)) : V ((M.map u).prod - 1) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact valuation_prod_near_one V (hu a) ih

theorem valuation_pow_mul_padic_valuation_gauss_norm {γ : Γ} (h : γ ≠ 0) (n : ℕ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  induction n with
  | zero => simp [valuation_one_padic_valuation_gauss_norm]
  | succ n ih => rw [pow_succ, valuation_mul_padic_valuation_gauss_norm (pow_ne_zero _ h) h, ih]; push_cast; ring

theorem valuation_factorization_multiset_prod {p : ℕ} [Fact p.Prime] (y : ratfunc_over_padic_algcl p) (c : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (e : padic_alg_cl_abbrev p → ℕ)
    (u : padic_alg_cl_abbrev p → ratfunc_over_padic_algcl p) (h : ∀ α, root_to_ring_hom α = algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (c α) * y ^ e α * u α)
    (M : Multiset (padic_alg_cl_abbrev p)) : (M.map root_to_ring_hom).prod =
      algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (M.map c).prod * y ^ (M.map e).sum * (M.map u).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    rw [h a]; ring

theorem valuation_strict_bound_implies_nonzero {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) (α : padic_alg_cl_abbrev p)
    (h : ¬ map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k) :
    mk s k < map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) ∧ b - α ≠ 0 := by
  have kernel_nonzero_3 : map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) ≠ mk s k := by
    intro he; have := valuation_of_alg_map_has_zero_exponent b s k (b - α); rw [he, valuation_of_mk_padic_valuation_gauss_norm] at this
    exact hk (neg_eq_zero.mp this)
  refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm kernel_nonzero_3), fun h0 => h ?_⟩
  rw [h0, map_zero, map_zero]; exact zero_lt_iff.mpr (mk_ne_zero_padic_valuation_gauss_norm_3 _ _)

theorem valuation_unit_factorization_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (c : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (e : padic_alg_cl_abbrev p → ℕ) (u : padic_alg_cl_abbrev p → ratfunc_over_padic_algcl p), (∀ α, c α ≠ 0) ∧
      (∀ α, root_to_ring_hom α = algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (c α) * root_to_ring_hom b ^ e α * u α) ∧
      ∀ α, map_scalar_mult b true s k (u α - 1) < 1 := by
  have h_good_structure_bound : root_to_ring_hom b ≠ 0 := special_elem_ne_zero b
  refine ⟨fun α => if map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k then 1 else b - α,
    fun α => if map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k then 1 else 0,
    fun α => if map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k then
      root_to_ring_hom α / root_to_ring_hom b else root_to_ring_hom α / algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α),
    ?_, ?_, ?_⟩
  · intro α; by_cases h : map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact (valuation_strict_bound_implies_nonzero b s hk α h).2
  · intro α; by_cases h : map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k
    · simp only [h, if_true]; rw [map_one, one_mul, pow_one, mul_div_cancel₀ _ h_good_structure_bound]
    · simp only [h, if_false]
      have hC : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (valuation_strict_bound_implies_nonzero b s hk α h).2
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hC]
  · intro α; by_cases h : map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α)) < mk s k
    · simp only [h, if_true]
      have : root_to_ring_hom α / root_to_ring_hom b - 1 =
          algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α) / root_to_ring_hom b := by
        rw [special_elem_decomposition b α, add_div, div_self h_good_structure_bound]; ring
      rw [this]; exact valuation_quotient_lt_one_padic_valuation_gauss_norm _ h_good_structure_bound (by rwa [valuation_of_special_elem_eq_mk])
    · simp only [h, if_false]
      have hC : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (valuation_strict_bound_implies_nonzero b s hk α h).2
      have : root_to_ring_hom α / algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α) - 1 =
          root_to_ring_hom b / algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (b - α) := by
        rw [special_elem_decomposition b α, add_div, div_self hC]; ring
      rw [this]
      exact valuation_quotient_lt_one_padic_valuation_gauss_norm _ hC (by rw [valuation_of_special_elem_eq_mk]; exact (valuation_strict_bound_implies_nonzero b s hk α h).1)

theorem valuation_approximation_by_base_element {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (g : ratfunc_over_padic_algcl p) (hg1 : map_scalar_mult b true s k g ≤ 1) :
    ∃ x : padic_alg_cl_abbrev p, map_scalar_mult b true s k (g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) < 1 := by
  by_cases hlt : map_scalar_mult b true s k g < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hV1 : map_scalar_mult b true s k g = 1 := le_antisymm hg1 (not_lt.mp hlt)
  have hg : g ≠ 0 := by rintro rfl; rw [map_zero] at hV1; exact zero_ne_one hV1
  obtain ⟨c, e, u, hc, h_frobenius_defect_eq, hu⟩ := valuation_unit_factorization_padic_valuation_gauss_norm b s hk
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have h_good_structure_bound : root_to_ring_hom b ≠ 0 := special_elem_ne_zero b
  set V := map_scalar_mult b true s k with hV
  set valuation_le_valuation_core_properties := root_to_ring_hom b with h_good_bundle
  set all_valuations_equal := (g.num.roots.map u).prod with h_u_nonempty
  set set_roots_prod := (g.denom.roots.map u).prod with pairwise_disjoint_x
  set nN := (g.num.roots.map e).sum with hnN
  set polynomial_seventh_power_bound := (g.denom.roots.map e).sum with h_n_le_d
  set fixed_point_automorphism := (g.num.roots.map c).prod with h_find_spec
  set derivation_sum_orthogonality := (g.denom.roots.map c).prod with h_divides
  have val_prod_lt_one : V (all_valuations_equal - 1) < 1 := valuation_multiset_prod_near_one V u hu g.num.roots
  have term_xvmksn : V (set_roots_prod - 1) < 1 := valuation_multiset_prod_near_one V u hu g.denom.roots
  have h_ne_zero_8 : set_roots_prod ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at term_xvmksn; exact lt_irrefl _ term_xvmksn
  have hW : V (all_valuations_equal / set_roots_prod - 1) < 1 := valuation_div_near_one_padic_valuation_gauss_norm V val_prod_lt_one term_xvmksn
  have h_w_nonneg : all_valuations_equal / set_roots_prod ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hW; exact lt_irrefl _ hW
  have commuting_prod_ne_zero : fixed_point_automorphism ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have h_eval_ne_zero_10 : derivation_sum_orthogonality ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hln : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have h_log_nonneg_7 : g.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have hA : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num = algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) g.num.leadingCoeff *
      (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) fixed_point_automorphism * valuation_le_valuation_core_properties ^ nN * all_valuations_equal) := by
    rw [alg_map_poly_eq_leading_times_roots_prod, valuation_factorization_multiset_prod valuation_le_valuation_core_properties c e u h_frobenius_defect_eq]
  have hB : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom = algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) g.denom.leadingCoeff *
      (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) derivation_sum_orthogonality * valuation_le_valuation_core_properties ^ polynomial_seventh_power_bound * set_roots_prod) := by
    rw [alg_map_poly_eq_leading_times_roots_prod, valuation_factorization_multiset_prod valuation_le_valuation_core_properties c e u h_frobenius_defect_eq]
  set c0 := g.num.leadingCoeff * fixed_point_automorphism / (g.denom.leadingCoeff * derivation_sum_orthogonality) with hc0
  have c0_nonneg : c0 ≠ 0 := div_ne_zero (mul_ne_zero hln commuting_prod_ne_zero) (mul_ne_zero h_log_nonneg_7 h_eval_ne_zero_10)
  have valuation_compat_2 : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) c0 ≠ 0 := (_root_.map_ne_zero _).mpr c0_nonneg
  have v_le_bound_expr : g * valuation_le_valuation_core_properties ^ polynomial_seventh_power_bound = algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) c0 * valuation_le_valuation_core_properties ^ nN * (all_valuations_equal / set_roots_prod) := by
    have hg' := RatFunc.num_div_denom g
    rw [hA, hB] at hg'
    rw [← hg', hc0, map_div₀, map_mul, map_mul]
    have h1 : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) g.denom.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr h_log_nonneg_7
    have h2 : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) derivation_sum_orthogonality ≠ 0 := (_root_.map_ne_zero _).mpr h_eval_ne_zero_10
    field_simp
  have specialized_chart_implication : valuation_int_part (V (g * valuation_le_valuation_core_properties ^ polynomial_seventh_power_bound)) =
      valuation_int_part (V (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) c0 * valuation_le_valuation_core_properties ^ nN * (all_valuations_equal / set_roots_prod))) := by rw [v_le_bound_expr]
  rw [valuation_multiplicative_exponent V hg (pow_ne_zero _ h_good_structure_bound),
    valuation_multiplicative_exponent V (mul_ne_zero valuation_compat_2 (pow_ne_zero _ h_good_structure_bound)) h_w_nonneg,
    valuation_multiplicative_exponent V valuation_compat_2 (pow_ne_zero _ h_good_structure_bound), map_pow, map_pow,
    valuation_pow_mul_padic_valuation_gauss_norm ((V.ne_zero_iff).mpr h_good_structure_bound), valuation_pow_mul_padic_valuation_gauss_norm ((V.ne_zero_iff).mpr h_good_structure_bound),
    valuation_of_alg_map_has_zero_exponent, hV1, valuation_one_near_one_padic_valuation_gauss_norm V hW, valuation_one_padic_valuation_gauss_norm, h_good_bundle, valuation_of_special_elem_eq_mk,
    valuation_of_mk_padic_valuation_gauss_norm] at specialized_chart_implication
  have hnn : polynomial_seventh_power_bound = nN := by
    have : (polynomial_seventh_power_bound : ℤ) * -k = (nN : ℤ) * -k := by linarith
    exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hk) this
  rw [hnn] at v_le_bound_expr
  have hg2 : g = algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) c0 * (all_valuations_equal / set_roots_prod) := by
    apply mul_right_cancel₀ (pow_ne_zero nN h_good_structure_bound)
    rw [v_le_bound_expr]; ring
  refine ⟨c0, ?_⟩
  have hVc : V (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) c0) = 1 := by
    have := hV1; rw [hg2, map_mul, valuation_one_near_one_padic_valuation_gauss_norm V hW, mul_one] at this; exact this
  rw [hg2, ← mul_sub_one, map_mul, hVc, one_mul]; exact hW

theorem valuation_algebra_map_independent {p : ℕ} [Fact p.Prime] (b b' : padic_alg_cl_abbrev p) (s : ℝ) (k k' : ℤ) (x : padic_alg_cl_abbrev p) :
    map_scalar_mult b true s k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) = map_scalar_mult b' true s k' (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [valuation_of_algebra_map_eq_log b s k hx, valuation_of_algebra_map_eq_log b' s k' hx]

theorem star_main_properties (p : ℕ) [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (a c : padic_alg_cl_abbrev p) :
    (∀ (d : ball_data_type a (Real.log ‖c‖)) (g : ratfunc_over_padic_algcl p),
      map_scalar_mult (resolve_ball_data Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (ball_data_sign d) g ≤ 1 →
      ∃ x : padic_alg_cl_abbrev p, map_scalar_mult (resolve_ball_data Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (ball_data_sign d)
        (g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) < 1) ∧
    (∀ g : ratfunc_over_padic_algcl p, {d : ball_data_type a (Real.log ‖c‖) |
      valuation_int_part (map_scalar_mult (resolve_ball_data Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (ball_data_sign d) g) ≠ 0}.Finite) ∧
    (∀ g : ratfunc_over_padic_algcl p, ∑ᶠ d : ball_data_type a (Real.log ‖c‖),
      valuation_int_part (map_scalar_mult (resolve_ball_data Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (ball_data_sign d) g) = 0) ∧
    (∀ g : ratfunc_over_padic_algcl p, (∀ d : ball_data_type a (Real.log ‖c‖),
      map_scalar_mult (resolve_ball_data Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (ball_data_sign d) g ≤ 1) →
      ∃ x : padic_alg_cl_abbrev p, map_scalar_mult a true (Real.log ‖c‖) 0 (g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d g hg
    rcases d with _ | x
    · exact valuation_approximation_by_base_element (k := 1) a _ one_ne_zero g hg
    · exact valuation_approximation_by_base_element (k := -1) (nearest_in_finset Z _ x.1) _ (by norm_num) g hg
  · intro g; exact nonzero_evals_finite Z a _ g
  · intro g; exact finsum_evals_eq_zero Z a _ g
  · intro g hreg
    set s := Real.log ‖c‖ with hs
    have hE := main_compilation_theorem p (fun y => y) Z a c
    obtain ⟨x, hx⟩ := valuation_approximation_by_base_element (k := 1) a s one_ne_zero g (hreg none)
    refine ⟨x, ?_⟩
    set h := g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x with hh
    by_cases h0 : h = 0
    · rw [h0, map_zero]; exact zero_lt_one
    have log_height_upper_bound_height_bounds_and_monotonicity : ∀ d : ball_data_type a s,
        log_cubed_bound (map_scalar_mult (resolve_ball_data Z a s d) true s (ball_data_sign d) h) = log_cubed_bound (map_scalar_mult a true s 0 h) :=
      fun d => hE.2.2.2.1 _ _ h (hE.1 d)
    have kernel_nonzero_3 : ∀ (b : padic_alg_cl_abbrev p) (k : ℤ), map_scalar_mult b true s k h ≠ 0 :=
      fun b k => (Valuation.ne_zero_iff _).mpr h0
    by_cases hL : log_cubed_bound (map_scalar_mult a true s 0 h) < 0
    · rw [mk_unit_valuation (kernel_nonzero_3 a 0), ← mk_zero_zero_equals_one_second, mk_lt_mk_iff_padic_valuation_gauss_norm_2]; exact Or.inl hL
    exfalso
    have h_log_cubed_bound_eq : log_cubed_bound (map_scalar_mult a true s 1 h) = log_cubed_bound (map_scalar_mult a true s 0 h) := log_height_upper_bound_height_bounds_and_monotonicity none
    have bound_monotone_exponent := hx
    rw [mk_unit_valuation (kernel_nonzero_3 a 1), ← mk_zero_zero_equals_one_second, mk_lt_mk_iff_padic_valuation_gauss_norm_2, h_log_cubed_bound_eq] at bound_monotone_exponent
    rcases bound_monotone_exponent with bound_monotone_exponent | ⟨l_pos, specialized_chart_implication⟩
    · exact hL bound_monotone_exponent
    have hxv : map_scalar_mult a true s 1 (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) ≤ 1 := by
      have : algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x = g - h := by rw [hh]; ring
      rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hreg none) hx.le)
    have hdn : ∀ y, 0 ≤ valuation_int_part (map_scalar_mult (resolve_ball_data Z a s (some y)) true s (ball_data_sign (some y)) h) := by
      intro y
      have h1 : map_scalar_mult (resolve_ball_data Z a s (some y)) true s (ball_data_sign (some y)) h ≤ 1 := by
        rw [hh]; refine le_trans (Valuation.map_sub _ _ _) (max_le (hreg (some y)) ?_)
        rw [valuation_algebra_map_independent _ a s _ 1]; exact hxv
      rw [mk_unit_valuation (kernel_nonzero_3 _ _), ← mk_zero_zero_equals_one_second, mk_le_mk_iff_padic_valuation_gauss_norm_2, log_height_upper_bound_height_bounds_and_monotonicity (some y),
        l_pos] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd h1 (lt_irrefl 0)
      · linarith
    have hsum := finsum_evals_eq_zero Z a s h
    rw [finsum_eq_sum_of_support_subset _ (s := relevant_candidates a s h) fun d hd => by
      by_contra hn; exact (Function.mem_support.mp hd) (irrelevant_candidate_gives_zero Z a s h d hn)] at hsum
    rw [← Finset.add_sum_erase _ _ (by unfold relevant_candidates; exact Finset.mem_insert_self none _)]
      at hsum
    have hpos : 0 ≤ ∑ d ∈ (relevant_candidates a s h).erase none,
        valuation_int_part (map_scalar_mult (resolve_ball_data Z a s d) true s (ball_data_sign d) h) := by
      apply Finset.sum_nonneg; intro d hd
      rcases d with _ | y
      · exact absurd rfl (Finset.ne_of_mem_erase hd)
      · exact hdn y
    have : 0 < valuation_int_part (map_scalar_mult (resolve_ball_data Z a s none) true s (ball_data_sign (none : ball_data_type a s)) h) := by
      show 0 < valuation_int_part (map_scalar_mult a true s 1 h); linarith
    linarith

def star (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (Z : Finset (padic_alg_cl_abbrev p)) (a c : padic_alg_cl_abbrev p) :
    complex_structure_derivation_valuation_complex p (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (norm_quotient_bound p) where
  base_valuation := map_scalar_mult a true (Real.log ‖c‖) 0
  δ0 := frobenius_lift_quotient_rule l a
  Dir := ball_data_type a (Real.log ‖c‖)
  w d := map_scalar_mult (resolve_ball_data Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (ball_data_sign d)
  δ d := frobenius_lift_quotient_rule l (resolve_ball_data Z a (Real.log ‖c‖) d)
  small := (main_compilation_theorem p l Z a c).2.1
  valuation_int_zero := (main_compilation_theorem p l Z a c).2.2.1
  size d g := (main_compilation_theorem p l Z a c).2.2.2.1 _ _ g ((main_compilation_theorem p l Z a c).1 d)
  const _ x := (main_compilation_theorem p l Z a c).2.2.2.2.1 _ _ x
  scale := (main_compilation_theorem p l Z a c).2.2.2.2.2.1
  value := (star_main_properties p Z a c).1
  fin := (star_main_properties p Z a c).2.1
  sum := (star_main_properties p Z a c).2.2.1
  regular := (star_main_properties p Z a c).2.2.2
  alpha_idempotent_on_projection := valuation_is_ring_homomorphism p l hl a _ 0
  ap _ := valuation_is_ring_homomorphism p l hl _ _ _
  compat d := ⟨_, teichmuller_taylor_remainder_bound p l hl a _ _ ((main_compilation_theorem p l Z a c).1 d)⟩

def degenerate_sigma_set {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) : Set ℝ :=
  {σ | ∃ P ∈ ({g.num, g.denom} : Set (padic_alg_cl_abbrev p)[X]), ∃ Q ∈ ({g.num, g.denom} : Set (padic_alg_cl_abbrev p)[X]),
    ∃ i j : ℕ, i ≠ j ∧ (ex b P).coeff i ≠ 0 ∧ (ex b Q).coeff j ≠ 0 ∧
      Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ}

def zeros_in_finite_set {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (base : Set (ratfunc_over_padic_algcl p)) : Prop :=
  ∀ g ∈ base, g ≠ 0 → ∀ x : padic_alg_cl_abbrev p, g.num.eval x = 0 ∨ g.denom.eval x = 0 → x ∈ Z

theorem mk_mul_padic_valuation_gauss_norm_3 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_inv_padic_valuation_gauss_norm (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem mk_div_x (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  rw [div_eq_mul_inv, mk_inv_padic_valuation_gauss_norm, mk_mul_padic_valuation_gauss_norm_3, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem mk_ne_zero_padic_valuation_gauss_norm_4 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem one_eq_mk_zero_zero_padic_valuation_gauss_norm_2 : (1 : Γ) = mk 0 0 := rfl

theorem mk_le_mk_iff_padic_valuation_gauss_norm_3 (x y : ℝ) (k j : ℤ) : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem mk_lt_mk_iff_padic_valuation_gauss_norm_3 (x y : ℝ) (k j : ℤ) : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem val_of_mk (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  unfold log_cubed_bound
  split_ifs with h
  · exact absurd h (mk_ne_zero_padic_valuation_gauss_norm_4 x k)
  · rfl

theorem neg_k_of_mk (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  unfold valuation_int_part
  split_ifs with h
  · exact absurd h (mk_ne_zero_padic_valuation_gauss_norm_4 x k)
  · rfl

theorem eval_algebraMap_eq {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (padic_alg_cl_abbrev p)[X]) : map_scalar_mult c t s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup c t s k P :=
  Classical.choose_spec (exists_valuation_ext p c t s k) P

theorem valuation_num_denom {p : ℕ} [Fact p.Prime] (v : Valuation (ratfunc_over_padic_algcl p) Γ) (g : ratfunc_over_padic_algcl p) :
    v g = v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num) / v (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀]

theorem expand_comp_shift {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    (ex c P).comp (X - C c) = P := by
  simp [ex, Polynomial.comp_assoc]

theorem expand_ne_zero_x {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) {P : (padic_alg_cl_abbrev p)[X]} (hP : P ≠ 0) :
    ex c P ≠ 0 := by
  intro h
  apply hP
  rw [← expand_comp_shift c P, h, Polynomial.zero_comp]

theorem norm_eq_sup_mk {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X]) :
    weighted_support_sup c false 0 k P = (ex c P).support.sup fun n => mk 0 (k * n) := by
  simp [weighted_support_sup]

theorem norm_attained_at_max {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (k : ℤ) {P : (padic_alg_cl_abbrev p)[X]}
    (hP : P ≠ 0) : ∃ i ∈ (ex c P).support, weighted_support_sup c false 0 k P = mk 0 (k * i) ∧
      ∀ n ∈ (ex c P).support, k * (n : ℤ) ≤ k * i := by
  rw [norm_eq_sup_mk]
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _
    (Polynomial.support_nonempty.2 (expand_ne_zero_x c hP)) (fun n : ℕ => mk 0 (k * n))
  refine ⟨i, hi, h, fun n hn => ?_⟩
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) hn
  rw [h, mk_le_mk_iff_padic_valuation_gauss_norm_3] at this
  rcases this with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact h1.2

theorem expand_commutes_derivative {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) :
    ex c (derivative P) = derivative (ex c P) := by
  simp [ex, Polynomial.derivative_comp]

theorem norm_derivative_bound_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (k : ℤ) (P : (padic_alg_cl_abbrev p)[X]) :
    weighted_support_sup c false 0 k (derivative P) ≤ weighted_support_sup c false 0 k P * mk 0 (-k) := by
  rw [norm_eq_sup_mk, norm_eq_sup_mk, expand_commutes_derivative]
  refine Finset.sup_le fun n hn => ?_
  have h1 : n + 1 ∈ (ex c P).support := by
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro h
    apply hn
    rw [Polynomial.coeff_derivative, h, zero_mul]
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) h1
  calc mk 0 (k * n) = mk 0 (k * ((n + 1 : ℕ) : ℤ)) * mk 0 (-k) := by
        rw [mk_mul_padic_valuation_gauss_norm_3]
        congr 1
        · ring
        · push_cast
          ring
    _ ≤ _ := mul_le_mul_left this _

theorem coeff_apply_map {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (c : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X])
    (n : ℕ) : (ex c (taylor_twist_by_linear_map l c P)).coeff n = (ex c P).coeff n * l ((ex c P).coeff n) := by
  have : ex c (taylor_twist_by_linear_map l c P) = (ex c P).sum fun n x => C (x * l x) * X ^ n := by
    simp [ex, taylor_twist_by_linear_map, Polynomial.comp_assoc]
  rw [this, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

theorem norm_map_le_norm {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (c : padic_alg_cl_abbrev p) (k : ℤ)
    (P : (padic_alg_cl_abbrev p)[X]) : weighted_support_sup c false 0 k (taylor_twist_by_linear_map l c P) ≤ weighted_support_sup c false 0 k P := by
  rw [norm_eq_sup_mk, norm_eq_sup_mk]
  refine Finset.sup_mono fun n hn => ?_
  rw [Polynomial.mem_support_iff] at hn ⊢
  intro h
  apply hn
  rw [coeff_apply_map, h, zero_mul]

theorem algebra_map_eq_poly_C_map {p : ℕ} [Fact p.Prime] (x : padic_alg_cl_abbrev p) :
    algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (C x) := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem valuation_exists_integer_exponent {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (k : ℤ) {g : ratfunc_over_padic_algcl p} (hg : g ≠ 0) :
    ∃ j : ℤ, map_scalar_mult c false 0 k g = mk 0 j := by
  rw [valuation_num_denom, eval_algebraMap_eq, eval_algebraMap_eq]
  obtain ⟨i, -, hi, -⟩ := norm_attained_at_max c k (RatFunc.num_ne_zero hg)
  obtain ⟨j, -, hj, -⟩ := norm_attained_at_max c k (RatFunc.denom_ne_zero g)
  exact ⟨_, by rw [hi, hj, mk_div_x, sub_self]⟩

theorem valuation_is_zero {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (k : ℤ) (g : ratfunc_over_padic_algcl p) :
    log_cubed_bound (map_scalar_mult c false 0 k g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp [log_cubed_bound]
  · obtain ⟨j, hj⟩ := valuation_exists_integer_exponent c k hg
    rw [hj, val_of_mk]

theorem valuation_algebra_map_zero_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (k : ℤ) (x : padic_alg_cl_abbrev p) :
    valuation_int_part (map_scalar_mult c false 0 k (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    simp [valuation_int_part]
  · rw [algebra_map_eq_poly_C_map, eval_algebraMap_eq, norm_eq_sup_mk]
    simp [ex, Polynomial.support_C hx, neg_k_of_mk]

theorem derivative_commutes_with_alg_map {p : ℕ} [Fact p.Prime] (P : (padic_alg_cl_abbrev p)[X]) :
    norm_quotient_bound p (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (derivative P) :=
  (Classical.choose_spec (exists_p_ratfunc_derivative p)).2 P

theorem valuation_derivative_bound_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) (k : ℤ) (g : ratfunc_over_padic_algcl p) :
    map_scalar_mult c false 0 k (norm_quotient_bound p g) ≤ map_scalar_mult c false 0 k g * mk 0 (-k) := by
  have every_mv_polynomial_is_bounded : ∀ P : (padic_alg_cl_abbrev p)[X], map_scalar_mult c false 0 k (norm_quotient_bound p (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P)) ≤
      map_scalar_mult c false 0 k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) * mk 0 (-k) := by
    intro P
    rw [derivative_commutes_with_alg_map, eval_algebraMap_eq, eval_algebraMap_eq]
    exact norm_derivative_bound_padic_valuation_gauss_norm c k P
  have omega1_relation : map_scalar_mult c false 0 k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [valuation_num_denom]
  set u := map_scalar_mult c false 0 k
  set N := algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num
  set M := algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : u (M * norm_quotient_bound p N - N * norm_quotient_bound p M) ≤ u M * u N * mk 0 (-k) := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul_right (every_mv_polynomial_is_bounded _) _
    · rw [map_mul, mul_comm (u M) (u N), mul_assoc]
      exact mul_le_mul_right (every_mv_polynomial_is_bounded _) _
  rw [map_mul, map_pow, map_inv₀]
  calc (u M)⁻¹ ^ 2 * u (M * norm_quotient_bound p N - N * norm_quotient_bound p M) ≤ (u M)⁻¹ ^ 2 * (u M * u N * mk 0 (-k)) :=
        mul_le_mul_right h1 _
    _ = (u M)⁻¹ * u M * ((u M)⁻¹ * u N * mk 0 (-k)) := by rw [pow_two]; ac_rfl
    _ = u N / u M * mk 0 (-k) := by
      rw [inv_mul_cancel₀ omega1_relation, one_mul, div_eq_mul_inv, mul_comm (u N)]

theorem valuation_le_g {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (c : padic_alg_cl_abbrev p) (k : ℤ) (g : ratfunc_over_padic_algcl p) :
    map_scalar_mult c false 0 k (frobenius_lift_quotient_rule l c g) ≤ map_scalar_mult c false 0 k g := by
  have omega1_relation : map_scalar_mult c false 0 k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_rhs => rw [valuation_num_denom]
  unfold frobenius_lift_quotient_rule
  set u := map_scalar_mult c false 0 k
  have hd : ∀ P : (padic_alg_cl_abbrev p)[X], u (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l c P)) ≤
      u (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) := by
    intro P
    rw [eval_algebraMap_eq, eval_algebraMap_eq]
    exact norm_map_le_norm l c k P
  set N := algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.num
  set M := algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom
  have h1 : u (M * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l c g.num) -
      N * algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (taylor_twist_by_linear_map l c g.denom)) ≤ u M * u N := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_right (hd _) _
    · rw [map_mul, mul_comm (u M) (u N)]
      exact mul_le_mul_right (hd _) _
  rw [map_div₀, map_pow, div_eq_mul_inv]
  calc _ ≤ u M * u N * (u M ^ 2)⁻¹ := mul_le_mul_left h1 _
    _ = (u M)⁻¹ * u M * (u N * (u M)⁻¹) := by rw [pow_two, mul_inv]; ac_rfl
    _ = u N / u M := by rw [inv_mul_cancel₀ omega1_relation, one_mul, div_eq_mul_inv]

theorem mk_zero_le_iff (a b : ℤ) : mk 0 a ≤ mk 0 b ↔ a ≤ b := by
  rw [mk_le_mk_iff_padic_valuation_gauss_norm_3]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem mk_zero_lt_iff (a b : ℤ) : mk 0 a < mk 0 b ↔ a < b := by
  rw [mk_lt_mk_iff_padic_valuation_gauss_norm_3]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem approximation_by_algebra_map_element {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) {k : ℤ} (hk : k ≠ 0) {g : ratfunc_over_padic_algcl p}
    (hg : map_scalar_mult c false 0 k g ≤ 1) :
    ∃ x : padic_alg_cl_abbrev p, map_scalar_mult c false 0 k (g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) < 1 := by
  obtain ⟨i, hi, he_applied, hmax⟩ := norm_attained_at_max c k (RatFunc.denom_ne_zero g)
  have hci : (ex c g.denom).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  refine ⟨(ex c g.num).coeff i / (ex c g.denom).coeff i, ?_⟩
  set x := (ex c g.num).coeff i / (ex c g.denom).coeff i with h_x_def
  set R := g.num - C x * g.denom with r_def
  have hM : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsub : g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x =
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) R / algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom := by
    rw [r_def, map_sub, map_mul, sub_div, mul_div_assoc, div_self hM, mul_one,
      RatFunc.num_div_denom, algebra_map_eq_poly_C_map]
  have hNM : weighted_support_sup c false 0 k g.num ≤ mk 0 (k * i) := by
    rw [valuation_num_denom, eval_algebraMap_eq, eval_algebraMap_eq, he_applied] at hg
    calc weighted_support_sup c false 0 k g.num = weighted_support_sup c false 0 k g.num / mk 0 (k * i) * mk 0 (k * i) := by
          rw [div_mul_cancel₀ _ (mk_ne_zero_padic_valuation_gauss_norm_4 _ _)]
      _ ≤ 1 * mk 0 (k * i) := mul_le_mul_left hg _
      _ = _ := one_mul _
  have h_ex_c_eq : ex c R = ex c g.num - C x * ex c g.denom := by
    simp [r_def, ex, Polynomial.sub_comp, Polynomial.mul_comp]
  have hlt : ∀ n ∈ (ex c R).support, k * (n : ℤ) < k * i := by
    intro n hn
    rw [Polynomial.mem_support_iff, h_ex_c_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hn
    have hni : n ≠ i := by
      rintro rfl
      apply hn
      rw [h_x_def, div_mul_cancel₀ _ hci, sub_self]
    have hle : k * (n : ℤ) ≤ k * i := by
      by_cases hN : (ex c g.num).coeff n = 0
      · have : (ex c g.denom).coeff n ≠ 0 := by
          intro h
          apply hn
          rw [hN, h, mul_zero, sub_zero]
        exact hmax n (Polynomial.mem_support_iff.2 this)
      · have h1 := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) (Polynomial.mem_support_iff.2 hN)
        rw [← norm_eq_sup_mk] at h1
        exact (mk_zero_le_iff _ _).1 (h1.trans hNM)
    refine lt_of_le_of_ne hle fun h => hni ?_
    have := mul_left_cancel₀ hk h
    exact_mod_cast this
  rw [hsub, map_div₀, eval_algebraMap_eq, eval_algebraMap_eq, he_applied]
  by_cases hR : R = 0
  · have h0 : weighted_support_sup c false 0 k 0 = 0 := by simp [weighted_support_sup, ex]
    rw [hR, h0, zero_div]
    exact zero_lt_one
  · obtain ⟨j, hj, has_fderiv_proj, -⟩ := norm_attained_at_max c k hR
    rw [has_fderiv_proj, mk_div_x, sub_self, one_eq_mk_zero_zero_padic_valuation_gauss_norm_2, mk_zero_lt_iff]
    linarith [hlt j hj]

theorem exists_sigma_crossing {k : ℤ} (hk : k = 1 ∨ k = -1) {i j : ℕ} (hij : k * (j : ℤ) < k * i)
    (substitution_bezout_degree h_proximity s : ℝ) (h : substitution_bezout_degree + i * s ≤ h_proximity + j * s) :
    ∃ σ : ℝ, substitution_bezout_degree + i * σ = h_proximity + j * σ ∧ (k : ℝ) * s ≤ k * σ := by
  have kernel_nonzero_3 : (i : ℝ) - j ≠ 0 := by
    intro h'
    have : (i : ℤ) = j := by exact_mod_cast sub_eq_zero.1 h'
    rw [this] at hij
    exact lt_irrefl _ hij
  set σ := (h_proximity - substitution_bezout_degree) / ((i : ℝ) - j)
  have hσ : ((i : ℝ) - j) * σ = h_proximity - substitution_bezout_degree := mul_div_cancel₀ _ kernel_nonzero_3
  refine ⟨σ, by linear_combination hσ, ?_⟩
  rcases hk with rfl | rfl
  · have hij' : (j : ℝ) < i := by exact_mod_cast (by linarith : (j : ℤ) < i)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left (by linarith : σ < s) (by linarith : (0 : ℝ) < i - j)
    linarith
  · have hij' : (i : ℝ) < j := by exact_mod_cast (by linarith : (i : ℤ) < j)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_neg_left (by linarith : s < σ) (by linarith : (i : ℝ) - j < 0)
    linarith

theorem valuation_coefficient_formula {p : ℕ} [Fact p.Prime] (c : padic_alg_cl_abbrev p) {k : ℤ} (hk : k = 1 ∨ k = -1) (s : ℝ)
    (g : ratfunc_over_padic_algcl p) (asymptotic_coefficient_limit : ∀ σ ∈ degenerate_sigma_set c g, (k : ℝ) * σ < k * s) {P : (padic_alg_cl_abbrev p)[X]}
    (hP : P ∈ ({g.num, g.denom} : Set (padic_alg_cl_abbrev p)[X])) (hP0 : P ≠ 0) :
    ∃ i ∈ (ex c P).support, weighted_support_sup c false 0 k P = mk 0 (k * i) ∧
      weighted_support_sup c true s k P = mk (Real.log ‖(ex c P).coeff i‖ + i * s) (k * i) := by
  obtain ⟨i, hi, hu, hmax⟩ := norm_attained_at_max c k hP0
  refine ⟨i, hi, hu, ?_⟩
  have hdom : ∀ n ∈ (ex c P).support, n ≠ i →
      Real.log ‖(ex c P).coeff n‖ + n * s < Real.log ‖(ex c P).coeff i‖ + i * s := by
    intro n hn hni
    by_contra hle
    rw [not_lt] at hle
    have hlt : k * (n : ℤ) < k * i :=
      lt_of_le_of_ne (hmax n hn) (fun h => hni (by rcases hk with rfl | rfl <;> omega))
    obtain ⟨σ, hσ, homomorphism_lift_via_surjection⟩ := exists_sigma_crossing hk hlt _ _ s hle
    have := asymptotic_coefficient_limit σ ⟨P, hP, P, hP, i, n, fun h => hni h.symm, Polynomial.mem_support_iff.1 hi,
      Polynomial.mem_support_iff.1 hn, hσ⟩
    linarith
  show ((ex c P).support.sup fun n =>
    mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) = _
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    by_cases hni : n = i
    · rw [hni]
    · rw [mk_le_mk_iff_padic_valuation_gauss_norm_3]
      exact Or.inl (hdom n hn hni)
  · exact Finset.le_sup (f := fun n : ℕ =>
      mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) hi

theorem exists_valuation_with_properties {p : ℕ} [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (c : padic_alg_cl_abbrev p) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (s : ℝ) (T : Set (ratfunc_over_padic_algcl p)) (n : ℤ) (hn : n = 1 + k)
    (hT : ∀ g ∈ T, ∀ σ ∈ degenerate_sigma_set c g, (k : ℝ) * σ < k * s) :
    ∃ u : Valuation (ratfunc_over_padic_algcl p) Γ, (∀ g, log_cubed_bound (u g) = 0) ∧
      (∀ x : padic_alg_cl_abbrev p, valuation_int_part (u (algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)) = 0) ∧
      (∀ g, norm_quotient_bound p g ≠ 0 → (0 ≤ valuation_int_part (u g) → n ≤ valuation_int_part (u (norm_quotient_bound p g))) ∧
        n - 1 ≤ valuation_int_part (u (norm_quotient_bound p g)) - valuation_int_part (u g)) ∧
      (∀ g, u (frobenius_lift_quotient_rule l c g) ≤ u g) ∧
      ∀ g ∈ T, valuation_int_part (map_scalar_mult c true s k g) = valuation_int_part (u g) ∧ (map_scalar_mult c true s k g ≤ 1 → u g ≤ 1) := by
  subst hn
  refine ⟨map_scalar_mult c false 0 k, valuation_is_zero c k, valuation_algebra_map_zero_padic_valuation_gauss_norm c k, ?_, valuation_le_g l c k,
    ?_⟩
  · intro g h_valuation_bound_7
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_valuation_bound_7 (map_zero _)
    obtain ⟨j, hj⟩ := valuation_exists_integer_exponent c k hg
    obtain ⟨j', hj'⟩ := valuation_exists_integer_exponent c k h_valuation_bound_7
    have h1 := valuation_derivative_bound_padic_valuation_gauss_norm c k g
    rw [hj, hj', mk_mul_padic_valuation_gauss_norm_3, zero_add, mk_zero_le_iff] at h1
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [hj, neg_k_of_mk] at h0
      have hle : map_scalar_mult c false 0 k g ≤ 1 := by
        rw [hj, one_eq_mk_zero_zero_padic_valuation_gauss_norm_2, mk_zero_le_iff]
        omega
      obtain ⟨x, hx⟩ := approximation_by_algebra_map_element c (by rcases hk with rfl | rfl <;> norm_num) hle
      have hD : norm_quotient_bound p (g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x) = norm_quotient_bound p g := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      have kernel_nonzero_3 : g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x ≠ 0 := by
        intro h
        rw [h, map_zero] at hD
        exact h_valuation_bound_7 hD.symm
      obtain ⟨m, hm⟩ := valuation_exists_integer_exponent c k kernel_nonzero_3
      have h2 := valuation_derivative_bound_padic_valuation_gauss_norm c k (g - algebraMap (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) x)
      rw [hD, hj', hm, mk_mul_padic_valuation_gauss_norm_3, zero_add, mk_zero_le_iff] at h2
      rw [hm, one_eq_mk_zero_zero_padic_valuation_gauss_norm_2, mk_zero_lt_iff] at hx
      rw [hj', neg_k_of_mk]
      omega
    · rw [hj, hj', neg_k_of_mk, neg_k_of_mk]
      omega
  · intro g hg
    by_cases permuted_u_nonzero : g = 0
    · subst permuted_u_nonzero
      simp only [map_zero]
      exact ⟨trivial, fun h => h⟩
    have h_basis_ext := hT g hg
    obtain ⟨i, hi, hui, hwi⟩ :=
      valuation_coefficient_formula c hk s g h_basis_ext (P := g.num) (by simp) (RatFunc.num_ne_zero permuted_u_nonzero)
    obtain ⟨j, hj, uj_nonzero, w_nonzero⟩ :=
      valuation_coefficient_formula c hk s g h_basis_ext (P := g.denom) (by simp) (RatFunc.denom_ne_zero g)
    rw [valuation_num_denom (map_scalar_mult c true s k), valuation_num_denom (map_scalar_mult c false 0 k), eval_algebraMap_eq,
      eval_algebraMap_eq, eval_algebraMap_eq, eval_algebraMap_eq, hui, uj_nonzero, hwi, w_nonzero,
      mk_div_x, mk_div_x, neg_k_of_mk, neg_k_of_mk]
    refine ⟨rfl, fun hle => ?_⟩
    rw [one_eq_mk_zero_zero_padic_valuation_gauss_norm_2, mk_le_mk_iff_padic_valuation_gauss_norm_3] at hle
    rw [sub_self, one_eq_mk_zero_zero_padic_valuation_gauss_norm_2, mk_zero_le_iff]
    by_contra hlt
    rw [not_le] at hlt
    have hij : k * (j : ℤ) < k * i := by linarith
    have hgt : Real.log ‖(ex c g.denom).coeff j‖ + j * s <
        Real.log ‖(ex c g.num).coeff i‖ + i * s := by
      by_contra h_card_sum
      rw [not_lt] at h_card_sum
      obtain ⟨σ, hσ, homomorphism_lift_via_surjection⟩ := exists_sigma_crossing hk hij _ _ s h_card_sum
      have kernel_nonzero_3 : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      have := h_basis_ext σ ⟨g.num, by simp, g.denom, by simp, i, j, kernel_nonzero_3, Polynomial.mem_support_iff.1 hi,
        Polynomial.mem_support_iff.1 hj, hσ⟩
      linarith
    rcases hle with h | h
    · linarith
    · linarith [h.1]

theorem star_branching (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (Z : Finset (padic_alg_cl_abbrev p))
    (a c : padic_alg_cl_abbrev p) (T : Set (ratfunc_over_padic_algcl p)) :
    ((∀ g ∈ T, ∀ σ ∈ degenerate_sigma_set a g, σ < Real.log ‖c‖) →
      (star p l hl Z a c).punctured_disk_root_topology T 2 (none : ball_data_type a (Real.log ‖c‖))) ∧
    ∀ d : ball_data_type a (Real.log ‖c‖), d ≠ none →
      (∀ g ∈ T, ∀ σ ∈ degenerate_sigma_set (resolve_ball_data Z a (Real.log ‖c‖) d) g, Real.log ‖c‖ < σ) →
      (star p l hl Z a c).punctured_disk_root_topology T 0 d := by
  refine ⟨fun h => ?_, ?_⟩
  · exact exists_valuation_with_properties l a (Or.inl rfl) _ T 2 (by norm_num) fun g hg σ hσ => by
      have := h g hg σ hσ
      push_cast
      linarith
  · rintro (_ | x) hd h
    · exact absurd rfl hd
    · exact exists_valuation_with_properties l _ (Or.inr rfl) _ T 0 (by norm_num) fun g hg σ hσ => by
        have := h g hg σ hσ
        push_cast
        linarith

theorem mk_mul_rule (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem mk_inv_rule (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk
  rw [← WithZero.coe_inv, ← ofAdd_neg]
  rfl

theorem floor_of_mk_eq_neg_k (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  unfold valuation_int_part mk
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem mk_le_of_lex_le {x y : ℝ} {k j : ℤ} (h : toLex (x, k) ≤ toLex (y, j)) :
    mk x k ≤ mk y j := by
  unfold mk
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

def poly_from_finset {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) : (padic_alg_cl_abbrev p)[X] := ∏ y ∈ Z, (X - C y)

theorem poly_from_finset_ne_zero {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) : poly_from_finset Z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => X_sub_C_ne_zero y

def subalgebra_localization {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) : Subalgebra (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) where
  carrier := {g | ∃ (P : (padic_alg_cl_abbrev p)[X]) (n : ℕ), g = algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P *
    (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (poly_from_finset Z ^ n))⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    exact ⟨P * P', n + n', by simp only [map_mul, map_pow, pow_add, mul_inv]; ring⟩
  add_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    refine ⟨P * poly_from_finset Z ^ n' + P' * poly_from_finset Z ^ n, n + n', ?_⟩
    have hq : algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (poly_from_finset Z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (poly_from_finset_ne_zero Z)
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨C c, 0, by
    rw [pow_zero, map_one, inv_one, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]⟩

theorem poly_in_subalgebra_localization {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (P : (padic_alg_cl_abbrev p)[X]) :
    algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P ∈ subalgebra_localization Z :=
  ⟨P, 0, by simp⟩

theorem inv_poly_in_subalgebra_localization {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) {P : (padic_alg_cl_abbrev p)[X]} {n : ℕ}
    (hP : P ≠ 0) (h : P ∣ poly_from_finset Z ^ n) :
    (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P)⁻¹ ∈ subalgebra_localization Z := by
  obtain ⟨S, hS⟩ := h
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact pow_ne_zero n (poly_from_finset_ne_zero Z) hS
  refine ⟨S, n, ?_⟩
  have h1 := RatFunc.algebraMap_ne_zero hP
  have h2 := RatFunc.algebraMap_ne_zero hS0
  rw [hS, map_mul]
  field_simp

theorem poly_divides_power_of_product {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) {P : (padic_alg_cl_abbrev p)[X]} (hP : P ≠ 0)
    (morphism_evaluation_at_points : ∀ x, P.eval x = 0 → x ∈ Z) : P ∣ poly_from_finset Z ^ Multiset.card P.roots := by
  have key : ∀ s : Multiset (padic_alg_cl_abbrev p), (∀ a ∈ s, a ∈ Z) →
      (s.map fun a => X - C a).prod ∣ poly_from_finset Z ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      unfold poly_from_finset
      exact Finset.dvd_prod_of_mem (fun y => X - C y) (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP).isUnit).mul_left_dvd]
  exact key _ fun a ha => morphism_evaluation_at_points a ((mem_roots hP).mp ha)

theorem base_elem_in_subalgebra {p : ℕ} [Fact p.Prime] {Z : Finset (padic_alg_cl_abbrev p)} {base : Set (ratfunc_over_padic_algcl p)}
    (hB : zeros_in_finite_set Z base) {g : ratfunc_over_padic_algcl p} (hg : g ∈ base) :
    g ∈ subalgebra_localization Z ∧ g⁻¹ ∈ subalgebra_localization Z := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  have hn : g.num ≠ 0 := fun h => h0 (RatFunc.num_eq_zero_iff.mp h)
  have hd := g.denom_ne_zero
  have hnm := inv_poly_in_subalgebra_localization Z hn (poly_divides_power_of_product Z hn fun x hx => hB g hg h0 x (Or.inl hx))
  have hdm := inv_poly_in_subalgebra_localization Z hd (poly_divides_power_of_product Z hd fun x hx => hB g hg h0 x (Or.inr hx))
  have e := RatFunc.num_div_denom g
  constructor
  · rw [← e, div_eq_mul_inv]
    exact mul_mem (poly_in_subalgebra_localization Z _) hdm
  · rw [← e, inv_div, div_eq_mul_inv]
    exact mul_mem (poly_in_subalgebra_localization Z _) hnm

theorem denom_inv_in_subalgebra {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) {g : ratfunc_over_padic_algcl p}
    (hg : g ∈ subalgebra_localization Z) : (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) g.denom)⁻¹ ∈ subalgebra_localization Z := by
  obtain ⟨P, n, rfl⟩ := hg
  refine inv_poly_in_subalgebra_localization Z (n := n) (RatFunc.denom_ne_zero _) ?_
  have := RatFunc.denom_div_dvd P (poly_from_finset Z ^ n)
  rwa [div_eq_mul_inv] at this

theorem numerator_in_subalgebra {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) {g : ratfunc_over_padic_algcl p}
    (hg : g ∈ subalgebra_localization Z) : norm_quotient_bound p g ∈ subalgebra_localization Z := by
  obtain ⟨P, n, rfl⟩ := hg
  have hD : ∀ P : (padic_alg_cl_abbrev p)[X], norm_quotient_bound p (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) =
      algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (derivative P) := (Classical.choose_spec (exists_p_ratfunc_derivative p)).2
  have hu : (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (poly_from_finset Z ^ n))⁻¹ ∈ subalgebra_localization Z :=
    ⟨1, n, by simp⟩
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hD]
  exact add_mem (mul_mem (poly_in_subalgebra_localization Z _) (mul_mem (neg_mem (pow_mem hu 2))
    (poly_in_subalgebra_localization Z _))) (mul_mem hu (poly_in_subalgebra_localization Z _))

theorem in_subalgebra {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (b : padic_alg_cl_abbrev p)
    {g : ratfunc_over_padic_algcl p} (hg : g ∈ subalgebra_localization Z) : frobenius_lift_quotient_rule l b g ∈ subalgebra_localization Z := by
  have hd := denom_inv_in_subalgebra Z hg
  unfold frobenius_lift_quotient_rule
  rw [div_eq_mul_inv, pow_two, mul_inv]
  exact mul_mem (sub_mem (mul_mem (poly_in_subalgebra_localization Z _) (poly_in_subalgebra_localization Z _))
    (mul_mem (poly_in_subalgebra_localization Z _) (poly_in_subalgebra_localization Z _))) (mul_mem hd hd)

theorem linear_poly_valuation {p : ℕ} [Fact p.Prime] (z y : padic_alg_cl_abbrev p) (s : ℝ)
    (h : Real.exp s ≤ ‖y - z‖) : weighted_support_sup z true s (-1) (X - C y) = mk (Real.log ‖z - y‖) 0 := by
  have he : ex z (X - C y) = X + C (z - y) := by
    unfold ex
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hL : s ≤ Real.log ‖z - y‖ := by
    have := Real.log_le_log (Real.exp_pos s) h
    rwa [Real.log_exp, norm_sub_rev] at this
  have hzy : z - y ≠ 0 := by
    intro h0
    rw [← norm_neg, neg_sub, h0, norm_zero] at h
    exact absurd h (not_le.mpr (Real.exp_pos s))
  unfold weighted_support_sup
  rw [he]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [mem_support_iff] at hn
    rcases n with _ | _ | n
    · simp
    · simp
      exact mk_le_of_lex_le (Prod.Lex.toLex_le_toLex.mpr
        (hL.lt_or_eq.imp id fun h => ⟨h, by norm_num⟩))
    · exfalso
      apply hn
      simp [coeff_X]
  · have h0 : (0 : ℕ) ∈ (X + C (z - y)).support := by
      rw [mem_support_iff]
      simpa using hzy
    refine le_trans (le_of_eq ?_) (Finset.le_sup h0)
    simp

theorem poly_valuation_form {p : ℕ} [Fact p.Prime] (z : padic_alg_cl_abbrev p) (s : ℝ) {P : (padic_alg_cl_abbrev p)[X]}
    (hP : P ≠ 0) : ∃ (x : ℝ) (m : ℕ), weighted_support_sup z true s (-1) P = mk x (-(m : ℤ)) := by
  have kernel_nonzero_3 : (ex z P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    intro h
    unfold ex at h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hP h
    · have := congrArg natDegree h
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  unfold weighted_support_sup
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero_3
    (fun n => mk ((if true then Real.log ‖(ex z P).coeff n‖ else 0) + (n : ℝ) * s)
      (-1 * (n : ℤ)))
  exact ⟨_, n, by rw [hn, neg_one_mul]⟩

theorem product_poly_valuation_form {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (z : padic_alg_cl_abbrev p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) (n : ℕ) :
    ∃ x : ℝ, map_scalar_mult z true s (-1) (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (poly_from_finset Z ^ n)) = mk x 0 := by
  have boolean_component_weight : ∀ P : (padic_alg_cl_abbrev p)[X], map_scalar_mult z true s (-1) (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) =
      weighted_support_sup z true s (-1) P := Classical.choose_spec (exists_valuation_ext p z true s (-1))
  have h1 : ∃ x : ℝ, map_scalar_mult z true s (-1) (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) (poly_from_finset Z)) =
      mk x 0 := by
    unfold poly_from_finset
    rw [map_prod, map_prod]
    refine Finset.prod_induction _ (fun γ => ∃ x : ℝ, γ = mk x 0) ?_ ⟨0, ?_⟩ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [mk_mul_rule, add_zero]⟩
    · rfl
    · intro y hy
      exact ⟨_, (boolean_component_weight _).trans (linear_poly_valuation z y s (hz y hy))⟩
  obtain ⟨x, hx⟩ := h1
  rw [map_pow, map_pow, hx]
  clear hx
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [pow_succ, hy, mk_mul_rule, add_zero]⟩

theorem valuation_nonneg_on_subalgebra {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (z : padic_alg_cl_abbrev p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) {g : ratfunc_over_padic_algcl p} (hg : g ∈ subalgebra_localization Z) :
    0 ≤ valuation_int_part (map_scalar_mult z true s (-1) g) := by
  obtain ⟨P, n, rfl⟩ := hg
  by_cases hP : P = 0
  · subst hP
    simp [valuation_int_part]
  have boolean_component_weight : ∀ P : (padic_alg_cl_abbrev p)[X], map_scalar_mult z true s (-1) (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) =
      weighted_support_sup z true s (-1) P := Classical.choose_spec (exists_valuation_ext p z true s (-1))
  obtain ⟨x, m, hx⟩ := poly_valuation_form z s hP
  obtain ⟨y, hy⟩ := product_poly_valuation_form Z z s hz n
  rw [map_mul, map_inv₀, hy, boolean_component_weight, hx, mk_inv_rule, mk_mul_rule, floor_of_mk_eq_neg_k]
  simp

theorem star_valuation_bound (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (Z : Finset (padic_alg_cl_abbrev p))
    (base : Set (ratfunc_over_padic_algcl p)) (hB : zeros_in_finite_set Z base) (a c : padic_alg_cl_abbrev p)
    (z : {x : padic_alg_cl_abbrev p // ‖x - a‖ ≤ Real.exp (Real.log ‖c‖) ∧ epsilon_ball_pick (Real.log ‖c‖) x = x})
    (hz : ∀ y ∈ Z, Real.exp (Real.log ‖c‖) ≤ ‖y - z.1‖) :
    (star p l hl Z a c).independent_pair_structure base (some z : ball_data_type a (Real.log ‖c‖)) := by
  have hc : resolve_ball_data Z a (Real.log ‖c‖) (some z) = z.1 := by
    show nearest_in_finset Z _ z.1 = z.1
    unfold nearest_in_finset
    rw [if_neg]
    rintro ⟨y, hy, hlt⟩
    exact absurd (hz y hy) (not_le.mpr hlt)
  refine ⟨subalgebra_localization Z, fun g hg => base_elem_in_subalgebra hB hg,
    fun g hg => ⟨numerator_in_subalgebra Z hg, in_subalgebra Z l (resolve_ball_data Z a (Real.log ‖c‖) (some z)) hg, ?_⟩⟩
  show 0 ≤ valuation_int_part (map_scalar_mult (resolve_ball_data Z a (Real.log ‖c‖) (some z)) true (Real.log ‖c‖) (-1) g)
  rw [hc]
  exact valuation_nonneg_on_subalgebra Z z.1 _ hz hg

def valuation_structure_valuation_core_properties (p : ℕ) [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (T : padic_alg_cl_abbrev p → Set (ratfunc_over_padic_algcl p)) (m : ℕ)
    (max_distance : ℕ → padic_alg_cl_abbrev p) : Prop :=
  0 ∈ Z ∧ (∀ j ≤ m, max_distance j ≠ 0) ∧ (∀ j < m, ‖max_distance (j + 1)‖ < ‖max_distance j‖) ∧
  (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ‖max_distance m‖ < ‖a - b‖ ∧ ‖a - b‖ < ‖max_distance 0‖ ∧ ∃ j ≤ m, ‖max_distance j‖ = ‖a - b‖) ∧
  ∀ b ∈ Z, ∀ g ∈ T b, ∀ σ ∈ degenerate_sigma_set b g, Real.log ‖max_distance m‖ < σ ∧ σ < Real.log ‖max_distance 0‖ ∧
    ∀ j < m, ¬ (Real.log ‖max_distance (j + 1)‖ < σ ∧ σ < Real.log ‖max_distance j‖)

theorem exists_element_with_given_norm {p : ℕ} [Fact p.Prime] {a b : padic_alg_cl_abbrev p} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 0 < n) {σ : ℝ} (h : (n : ℝ) * σ = Real.log ‖a‖ - Real.log ‖b‖) :
    ∃ x : padic_alg_cl_abbrev p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact div_ne_zero ha hb hz.symm
  refine ⟨z, norm_nonneg_z, ?_⟩
  have h1 : ‖z‖ ^ n = Real.exp σ ^ n := by
    rw [← norm_pow, hz, norm_div, ← Real.exp_nat_mul, h, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 ha), Real.exp_log (norm_pos_iff.2 hb)]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').1 h1

theorem exists_element_from_sigma_set {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) {σ : ℝ}
    (hσ : σ ∈ degenerate_sigma_set b g) : ∃ x : padic_alg_cl_abbrev p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨P, -, Q, -, i, j, hij, hi, hj, h⟩ := hσ
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine exists_element_with_given_norm hi hj (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination -h
  · refine exists_element_with_given_norm hj hi (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem sigma_set_finite {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) :
    (degenerate_sigma_set b g).Finite := by
  set M := max (ex b g.num).natDegree (ex b g.denom).natDegree
  have hS : ({g.num, g.denom} : Set (padic_alg_cl_abbrev p)[X]).Finite := Set.toFinite _
  refine (((hS.prod hS).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).image
    (fun q => (Real.log ‖(ex b q.1.2).coeff q.2.2‖ - Real.log ‖(ex b q.1.1).coeff q.2.1‖) /
      ((q.2.1 : ℝ) - q.2.2))).subset ?_
  rintro σ ⟨P, hP, Q, hQ, i, j, hij, hi, hj, h⟩
  have hM : ∀ R ∈ ({g.num, g.denom} : Set (padic_alg_cl_abbrev p)[X]), (ex b R).natDegree ≤ M := by
    rintro R (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨((P, Q), (i, j)), ⟨⟨hP, hQ⟩, (le_natDegree_of_ne_zero hi).trans (hM P hP),
    (le_natDegree_of_ne_zero hj).trans (hM Q hQ)⟩, ?_⟩
  have kernel_nonzero_3 : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij)
  show (Real.log ‖(ex b Q).coeff j‖ - Real.log ‖(ex b P).coeff i‖) / ((i : ℝ) - j) = σ
  rw [div_eq_iff kernel_nonzero_3]
  linear_combination -h

theorem finite_norm_set_realization {p : ℕ} [Fact p.Prime] (W : Finset ℝ) (kernel_nonzero_3 : W.Nonempty)
    (hW : ∀ w ∈ W, ∃ x : padic_alg_cl_abbrev p, x ≠ 0 ∧ ‖x‖ = w) :
    ∃ (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p), (∀ j ≤ m, max_distance j ≠ 0) ∧
      (∀ i j, i < j → j ≤ m → ‖max_distance j‖ < ‖max_distance i‖) ∧ (∀ j ≤ m, ‖max_distance j‖ ∈ W) ∧
      ∀ w ∈ W, ∃ j ≤ m, ‖max_distance j‖ = w := by
  revert kernel_nonzero_3 hW
  refine Finset.induction_on_max W (fun h => absurd h Finset.not_nonempty_empty) ?_
  intro a s map_4 ih _ hW
  obtain ⟨x, hx0, hx⟩ := hW a (Finset.mem_insert_self a s)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun _ => x, fun _ _ => hx0, fun i j hij hj => by omega, ?_, ?_⟩
    · intro j _
      rw [hx]
      exact Finset.mem_insert_self a _
    · intro w hw
      have hwa : w = a := by simpa using hw
      exact ⟨0, le_rfl, hx.trans hwa.symm⟩
  · obtain ⟨m, max_distance, h0, hlt, hmem, cubic_diophantine_bound_for_helper_fn⟩ :=
      ih hs (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    refine ⟨m + 1, fun j => match j with | 0 => x | k + 1 => max_distance k, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hx0
      | succ k => exact h0 k (by omega)
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          show ‖max_distance k‖ < ‖x‖
          rw [hx]
          exact map_4 _ (hmem k (by omega))
        | succ i => exact hlt i k (by omega) (by omega)
    · intro j hj
      cases j with
      | zero =>
        show ‖x‖ ∈ insert a s
        rw [hx]
        exact Finset.mem_insert_self a s
      | succ k => exact Finset.mem_insert_of_mem (hmem k (by omega))
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, Nat.zero_le _, hx⟩
      · obtain ⟨j, hj, e⟩ := cubic_diophantine_bound_for_helper_fn w hw
        exact ⟨j + 1, by omega, e⟩

theorem exists_good_sequence (p : ℕ) [Fact p.Prime] (base : Set (ratfunc_over_padic_algcl p)) (T : padic_alg_cl_abbrev p → Set (ratfunc_over_padic_algcl p))
    (hb : base.Finite) (hT : ∀ b, (T b).Finite) :
    ∃ (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p), zeros_in_finite_set Z base ∧ valuation_structure_valuation_core_properties p Z T m max_distance := by
  let Z : Finset (padic_alg_cl_abbrev p) := insert 0
    (hb.toFinset.biUnion fun g => g.num.roots.toFinset ∪ g.denom.roots.toFinset)
  have morphism_evaluation_at_points : zeros_in_finite_set Z base := by
    intro g hg hg0 x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, hb.mem_toFinset.2 hg, ?_⟩)
    rcases hx with hx | hx
    · exact Finset.mem_union_left _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.num_ne_zero hg0)).2 hx))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.denom_ne_zero g)).2 hx))
  let S : Set ℝ := ((fun q : padic_alg_cl_abbrev p × padic_alg_cl_abbrev p => ‖q.1 - q.2‖) ''
      (((Z : Set (padic_alg_cl_abbrev p)) ×ˢ (Z : Set (padic_alg_cl_abbrev p))) ∩ {q | q.1 ≠ q.2})) ∪
    ⋃ b ∈ (Z : Set (padic_alg_cl_abbrev p)), ⋃ g ∈ T b, Real.exp '' degenerate_sigma_set b g
  have h_finite : S.Finite := by
    refine Set.Finite.union
      ((((Z.finite_toSet).prod Z.finite_toSet).inter_of_left _).image _) ?_
    exact Z.finite_toSet.biUnion fun b _ =>
      (hT b).biUnion fun g _ => (sigma_set_finite b g).image _
  have h_u_pos : ∀ w ∈ S, ∃ x : padic_alg_cl_abbrev p, x ≠ 0 ∧ ‖x‖ = w := by
    rintro w (⟨q, ⟨-, hq⟩, rfl⟩ | hw)
    · exact ⟨q.1 - q.2, sub_ne_zero.2 hq, rfl⟩
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, -, g, -, σ, hσ, rfl⟩ := hw
      exact exists_element_from_sigma_set b g hσ
  obtain ⟨M, hM⟩ := h_finite.bddAbove
  obtain ⟨M', hM'⟩ := (h_finite.image fun w => w⁻¹).bddAbove
  obtain ⟨eval_option_sum, hxt⟩ := NormedField.exists_lt_norm (padic_alg_cl_abbrev p) (max (max M M') 0)
  have weight_nonzero : 0 < ‖eval_option_sum‖ := lt_of_le_of_lt (le_max_right _ _) hxt
  have h_eval_sum_ne_zero : eval_option_sum ≠ 0 := norm_pos_iff.1 weight_nonzero
  have h_ne_zero_3 : ∀ w ∈ S, 0 < w := fun w hw => by
    obtain ⟨x, hx0, rfl⟩ := h_u_pos w hw
    exact norm_pos_iff.2 hx0
  have bound_monotone_exponent : ∀ w ∈ S, w < ‖eval_option_sum‖ := fun w hw =>
    lt_of_le_of_lt ((hM hw).trans ((le_max_left _ _).trans (le_max_left _ _))) hxt
  have h_equiv : ∀ w ∈ S, ‖eval_option_sum⁻¹‖ < w := fun w hw => by
    rw [norm_inv, inv_lt_comm₀ weight_nonzero (h_ne_zero_3 w hw)]
    exact lt_of_le_of_lt ((hM' ⟨w, hw, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hxt
  let W : Finset ℝ := insert ‖eval_option_sum‖ (insert ‖eval_option_sum⁻¹‖ h_finite.toFinset)
  have replace_form_fixed : ∀ w ∈ S, w ∈ W := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h_finite.mem_toFinset.2 hw))
  have hWr : ∀ w ∈ W, ∃ x : padic_alg_cl_abbrev p, x ≠ 0 ∧ ‖x‖ = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨eval_option_sum, h_eval_sum_ne_zero, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨eval_option_sum⁻¹, inv_ne_zero h_eval_sum_ne_zero, rfl⟩
    exact h_u_pos w (h_finite.mem_toFinset.1 hw)
  obtain ⟨m, max_distance, h0, hlt, -, cubic_diophantine_bound_for_helper_fn⟩ :=
    finite_norm_set_realization W ⟨_, Finset.mem_insert_self _ _⟩ hWr
  have hanti : ∀ i j, i ≤ j → j ≤ m → ‖max_distance j‖ ≤ ‖max_distance i‖ := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · exact (hlt i j h hj).le
    · exact le_rfl
  have hpos : ∀ k ≤ m, 0 < ‖max_distance k‖ := fun k hk => norm_pos_iff.2 (h0 k hk)
  obtain ⟨derivation_ideal_power, j_plus_one_le_t, cylinder_indicator⟩ := cubic_diophantine_bound_for_helper_fn _ (Finset.mem_insert_self _ _)
  obtain ⟨valuation_discriminant_bound_in_char_zero, h_j_eq_comp, matrix_dim⟩ :=
    cubic_diophantine_bound_for_helper_fn _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htop : ∀ w ∈ S, w < ‖max_distance 0‖ := fun w hw =>
    lt_of_lt_of_le (cylinder_indicator ▸ bound_monotone_exponent w hw) (hanti 0 derivation_ideal_power (Nat.zero_le _) j_plus_one_le_t)
  have hbot : ∀ w ∈ S, ‖max_distance m‖ < w := fun w hw =>
    lt_of_le_of_lt (hanti valuation_discriminant_bound_in_char_zero m h_j_eq_comp le_rfl) (matrix_dim ▸ h_equiv w hw)
  refine ⟨Z, m, max_distance, morphism_evaluation_at_points, Finset.mem_insert_self 0 _, h0,
    fun j hj => hlt j (j + 1) (Nat.lt_succ_self j) hj, ?_, ?_⟩
  · intro a ha b hb' hab
    have hw : ‖a - b‖ ∈ S := Or.inl ⟨(a, b), ⟨⟨ha, hb'⟩, hab⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := cubic_diophantine_bound_for_helper_fn _ (replace_form_fixed _ hw)
    exact ⟨hbot _ hw, htop _ hw, j, hj, e⟩
  · intro b h_in_span_3 g hg σ hσ
    have hw : Real.exp σ ∈ S := by
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨b, h_in_span_3, g, hg, σ, hσ, rfl⟩
    obtain ⟨j, hj, e⟩ := cubic_diophantine_bound_for_helper_fn _ (replace_form_fixed _ hw)
    have h_sigma_ne_zero : σ = Real.log ‖max_distance j‖ := by rw [e, Real.log_exp]
    refine ⟨(Real.log_lt_iff_lt_exp (hpos m le_rfl)).2 (hbot _ hw),
      (Real.lt_log_iff_exp_lt (hpos 0 (Nat.zero_le _))).2 (htop _ hw), ?_⟩
    rintro k hk ⟨h1, h2⟩
    rw [h_sigma_ne_zero] at h1 h2
    have h_coeff_eq_9 := (Real.log_lt_log_iff (hpos _ hk) (hpos j hj)).1 h1
    have h2' := (Real.log_lt_log_iff (hpos j hj) (hpos k hk.le)).1 h2
    rcases le_or_gt j k with hjk | hjk
    · exact absurd (hanti j k hjk hk.le) (not_le.2 h2')
    · exact absurd (hanti (k + 1) j hjk hj) (not_le.2 h_coeff_eq_9)

def nearest_element_in_finset {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (s : ℝ) (b : padic_alg_cl_abbrev p) : padic_alg_cl_abbrev p :=
  Classical.epsilon fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s

theorem lattice_hom_data {p : ℕ} [Fact p.Prime] (x y : padic_alg_cl_abbrev p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem nearest_element_properties {p : ℕ} [Fact p.Prime] {Z : Finset (padic_alg_cl_abbrev p)} (s : ℝ) {b : padic_alg_cl_abbrev p} (h : b ∈ Z) :
    nearest_element_in_finset Z s b ∈ Z ∧ ‖nearest_element_in_finset Z s b - b‖ ≤ Real.exp s :=
  Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s)
    ⟨b, h, by simpa using (Real.exp_pos s).le⟩

theorem nearest_element_coherent {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (s : ℝ) {b b' : padic_alg_cl_abbrev p}
    (h : ‖b - b'‖ ≤ Real.exp s) : nearest_element_in_finset Z s b = nearest_element_in_finset Z s b' := by
  unfold nearest_element_in_finset
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := lattice_hom_data (y - b) (b - b')
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := lattice_hom_data (y - b') (b' - b)
    rw [sub_add_sub_cancel, ← norm_neg (b' - b), neg_sub] at this
    exact this.trans (max_le h1 h)

def filtration_index_type {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p) : Type :=
  {x : ℕ × padic_alg_cl_abbrev p // x.1 ≤ m ∧ x.2 ∈ Z ∧ nearest_element_in_finset Z (Real.log ‖max_distance x.1‖) x.2 = x.2}

def filtration_root {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p) (h0 : (0 : padic_alg_cl_abbrev p) ∈ Z) :
    filtration_index_type Z m max_distance :=
  ⟨(0, nearest_element_in_finset Z (Real.log ‖max_distance 0‖) 0), Nat.zero_le _, (nearest_element_properties _ h0).1,
    nearest_element_coherent Z _ (nearest_element_properties _ h0).2⟩

def filtration_star_map (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ)
    (max_distance : ℕ → padic_alg_cl_abbrev p) (x : filtration_index_type Z m max_distance) : complex_structure_derivation_valuation_complex p (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (norm_quotient_bound p) :=
  star p l hl Z x.1.2 (max_distance x.1.1)

def successor_relation {p : ℕ} [Fact p.Prime] {Z : Finset (padic_alg_cl_abbrev p)} {m : ℕ} {max_distance : ℕ → padic_alg_cl_abbrev p} (x : filtration_index_type Z m max_distance)
    (d : ball_data_type x.1.2 (Real.log ‖max_distance x.1.1‖)) (y : filtration_index_type Z m max_distance) : Prop :=
  y.1.1 = x.1.1 + 1 ∧ ∃ z, d = some z ∧ ‖z.1 - y.1.2‖ < ‖max_distance x.1.1‖

def leaf_pair_def (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ)
    (max_distance : ℕ → padic_alg_cl_abbrev p) (e e' : Σ x : filtration_index_type Z m max_distance, (filtration_star_map p l hl Z m max_distance x).Dir) : Prop :=
  (successor_relation e.1 e.2 e'.1 ∧ e'.2 = none) ∨ (successor_relation e'.1 e'.2 e.1 ∧ e.2 = none)

theorem norm_trunc_lt_exp_bound {p : ℕ} [Fact p.Prime] (s : ℝ) (x : padic_alg_cl_abbrev p) :
    ‖epsilon_ball_pick s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem trunc_eq_when_close {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : padic_alg_cl_abbrev p}
    (h : ‖y - x‖ < Real.exp s) : epsilon_ball_pick s y = epsilon_ball_pick s x := by
  unfold epsilon_ball_pick
  congr 1
  funext w
  apply propext
  constructor
  · intro hw
    have := lattice_hom_data (w - y) (y - x)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hw h)
  · intro hw
    have := lattice_hom_data (w - x) (x - y)
    rw [sub_add_sub_cancel, ← norm_neg (x - y), neg_sub] at this
    exact lt_of_le_of_lt this (max_lt hw h)

theorem trunc_idempotent_padic_valuation_gauss_norm {p : ℕ} [Fact p.Prime] (s : ℝ) (x : padic_alg_cl_abbrev p) :
    epsilon_ball_pick s (epsilon_ball_pick s x) = epsilon_ball_pick s x :=
  trunc_eq_when_close s (norm_trunc_lt_exp_bound s x)

theorem trichotomy_or_case_analysis (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (base : Set (ratfunc_over_padic_algcl p))
    (closure_set : (ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p) → Set (ratfunc_over_padic_algcl p)) (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p)
    (hG : valuation_structure_valuation_core_properties p Z (fun b => closure_set (frobenius_lift_quotient_rule l b)) m max_distance) (hB : zeros_in_finite_set Z base) (x : filtration_index_type Z m max_distance)
    (d : (filtration_star_map p l hl Z m max_distance x).Dir) :
    (∃ e', leaf_pair_def p l hl Z m max_distance ⟨x, d⟩ e') ∨ (filtration_star_map p l hl Z m max_distance x).independent_pair_structure base d ∨
      ∃ n : ℤ, 0 ≤ n ∧ (filtration_star_map p l hl Z m max_distance x).punctured_disk_root_topology (closure_set ((filtration_star_map p l hl Z m max_distance x).δ d)) n d := by
  obtain ⟨⟨j, a⟩, hj, ha, hca⟩ := x
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖max_distance i‖) = ‖max_distance i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.mpr (hG.2.1 i hi))
  change ball_data_type a (Real.log ‖max_distance j‖) at d
  rcases d with _ | z
  · rcases j with _ | j
    · right; right
      refine ⟨2, by norm_num, ?_⟩
      exact (star_branching p l hl Z a (max_distance 0) _).1
        (fun g hg σ hσ => (hG.2.2.2.2 a ha g hg σ hσ).2.1)
    · left
      have h1 : ‖epsilon_ball_pick (Real.log ‖max_distance j‖) a - nearest_element_in_finset Z (Real.log ‖max_distance j‖) a‖ ≤
          Real.exp (Real.log ‖max_distance j‖) := by
        have := lattice_hom_data (epsilon_ball_pick (Real.log ‖max_distance j‖) a - a) (a - nearest_element_in_finset Z (Real.log ‖max_distance j‖) a)
        rw [sub_add_sub_cancel, ← norm_neg (a - _), neg_sub] at this
        exact this.trans (max_le (norm_trunc_lt_exp_bound _ a).le (nearest_element_properties _ ha).2)
      refine ⟨⟨⟨(j, nearest_element_in_finset Z (Real.log ‖max_distance j‖) a), by omega, (nearest_element_properties _ ha).1,
        nearest_element_coherent Z _ (nearest_element_properties _ ha).2⟩,
        (some ⟨epsilon_ball_pick (Real.log ‖max_distance j‖) a, h1, trunc_idempotent_padic_valuation_gauss_norm _ a⟩ :
          ball_data_type (nearest_element_in_finset Z (Real.log ‖max_distance j‖) a) (Real.log ‖max_distance j‖))⟩, ?_⟩
      refine Or.inr ⟨⟨rfl, _, rfl, ?_⟩, rfl⟩
      have := norm_trunc_lt_exp_bound (Real.log ‖max_distance j‖) a
      rwa [hr j (by omega)] at this
  · by_cases hb : ∃ y ∈ Z, ‖y - z.1‖ < Real.exp (Real.log ‖max_distance j‖)
    · obtain ⟨b, h_in_span_3, hbz⟩ := hb
      rcases lt_or_eq_of_le hj with hjm | rfl
      · left
        refine ⟨⟨⟨(j + 1, nearest_element_in_finset Z (Real.log ‖max_distance (j + 1)‖) b), hjm, (nearest_element_properties _ h_in_span_3).1,
          nearest_element_coherent Z _ (nearest_element_properties _ h_in_span_3).2⟩, none⟩, Or.inl ⟨⟨rfl, z, rfl, ?_⟩, rfl⟩⟩
        have h2 := lattice_hom_data (z.1 - b) (b - nearest_element_in_finset Z (Real.log ‖max_distance (j + 1)‖) b)
        rw [sub_add_sub_cancel] at h2
        have h3 : ‖z.1 - b‖ < ‖max_distance j‖ := by
          rw [← norm_neg, neg_sub]
          exact lt_of_lt_of_eq hbz (hr j hj)
        have h4 : ‖b - nearest_element_in_finset Z (Real.log ‖max_distance (j + 1)‖) b‖ < ‖max_distance j‖ := by
          rw [← norm_neg, neg_sub]
          have := (nearest_element_properties (Real.log ‖max_distance (j + 1)‖) h_in_span_3).2
          rw [hr (j + 1) hjm] at this
          exact lt_of_le_of_lt this (hG.2.2.1 j hjm)
        exact lt_of_le_of_lt h2 (max_lt h3 h4)
      · right; right
        refine ⟨0, le_rfl, ?_⟩
        refine (star_branching p l hl Z a (max_distance j) _).2 (some z) (by simp) ?_
        intro g hg σ hσ
        have hc : resolve_ball_data Z a (Real.log ‖max_distance j‖) (some z) ∈ Z := by
          show nearest_in_finset Z _ z.1 ∈ Z
          unfold nearest_in_finset
          rw [ite_cond_eq_true _ _ (eq_true ⟨b, h_in_span_3, hbz⟩)]
          exact (Classical.epsilon_spec
            (p := fun y => y ∈ Z ∧ ‖y - z.1‖ < Real.exp (Real.log ‖max_distance j‖)) ⟨b, h_in_span_3, hbz⟩).1
        exact (hG.2.2.2.2 _ hc g hg σ hσ).1
    · right; left
      push Not at hb
      exact star_valuation_bound p l hl Z base hB a (max_distance j) z hb

theorem mk_ne_zero_padic_valuation_gauss_norm_5 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_fst_eq_padic_valuation_gauss_norm (x : ℝ) (k : ℤ) : log_cubed_bound (mk x k) = x := by
  simp [log_cubed_bound, mk]

theorem mk_snd_eq (x : ℝ) (k : ℤ) : valuation_int_part (mk x k) = -k := by
  simp [valuation_int_part, mk]

theorem mk_le_iff_padic_valuation_gauss_norm (x x' : ℝ) (k k' : ℤ) :
    mk x k ≤ mk x' k' ↔ x < x' ∨ (x = x' ∧ k ≤ k') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem one_eq_mk_zero_zero_padic_valuation_gauss_norm_3 : (1 : Γ) = mk 0 0 := rfl

theorem mk_div_eq (x x' : ℝ) (k k' : ℤ) : mk x k / mk x' k' = mk (x - x') (k - k') := by
  unfold mk
  rw [← WithZero.coe_div]
  rfl

theorem eval_poly_eq {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (padic_alg_cl_abbrev p)[X]) : map_scalar_mult a t s k (algebraMap (padic_alg_cl_abbrev p)[X] (ratfunc_over_padic_algcl p) P) = weighted_support_sup a t s k P :=
  Classical.choose_spec (exists_valuation_ext p a t s k) P

theorem eval_rat_eq_ratio {p : ℕ} [Fact p.Prime] (a : padic_alg_cl_abbrev p) (t : Bool) (s : ℝ) (k : ℤ)
    (g : ratfunc_over_padic_algcl p) : map_scalar_mult a t s k g = weighted_support_sup a t s k g.num / weighted_support_sup a t s k g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, eval_poly_eq, eval_poly_eq]

theorem intermediate_value_linear (A B lo hi : ℝ) (hle : lo ≤ hi) (h1 : A + B * lo < 0)
    (h2 : 0 < A + B * hi) : ∃ σ, lo < σ ∧ σ < hi ∧ A + B * σ = 0 := by
  have hc : ContinuousOn (fun σ : ℝ => A + B * σ) (Set.Icc lo hi) := by fun_prop
  obtain ⟨σ, ⟨hs1, pfaffian_as_determinant_of_submatrix⟩, hs⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨σ, hs1, pfaffian_as_determinant_of_submatrix, hs⟩

theorem ex_ne_zero_padic_valuation_gauss_norm_3 {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) (hP : P ≠ 0) :
    ex b P ≠ 0 := by
  intro h
  apply hP
  have : (ex b P).comp (X - C b) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← this, h, Polynomial.zero_comp]

theorem dominant_term_at_endpoints {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (P : (padic_alg_cl_abbrev p)[X]) (hP : P ≠ 0)
    (lo hi : ℝ) (hlt : lo < hi)
    (hc : ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ) :
    ∃ n ∈ (ex b P).support,
      weighted_support_sup b true hi (-1) P = mk (Real.log ‖(ex b P).coeff n‖ + n * hi) (-1 * n) ∧
      weighted_support_sup b true lo 1 P = mk (Real.log ‖(ex b P).coeff n‖ + n * lo) (1 * n) := by
  have kernel_nonzero_3 : (ex b P).support.Nonempty :=
    Polynomial.support_nonempty.2 (ex_ne_zero_padic_valuation_gauss_norm_3 b P hP)
  set L : ℕ → ℝ := fun i => Real.log ‖(ex b P).coeff i‖ with hL
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo < mid := by rw [hmid]; linarith
  have exponential_inverse_for_level_two : mid < hi := by rw [hmid]; linarith
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i : ℕ => L i + i * mid) kernel_nonzero_3
  have hstrict : ∀ i ∈ (ex b P).support, i ≠ n → L i + i * mid < L n + n * mid := fun i hi opaque_X_property_from_group_data =>
    lt_of_le_of_ne (hmax i hi) (hc i hi n hn opaque_X_property_from_group_data mid hm1 exponential_inverse_for_level_two)
  have h_support_ne_2 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * hi < L n + n * hi ∨ (L i + i * hi = L n + n * hi ∧ n < i) := by
    intro i hi' opaque_X_property_from_group_data
    have hs := hstrict i hi' opaque_X_property_from_group_data
    rcases lt_trichotomy (L i + i * hi) (L n + n * hi) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - hi) > 0 := by nlinarith
      have h2 : (n : ℝ) - i < 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (n : ℝ) < i by linarith)
    · exfalso
      obtain ⟨σ, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩ := intermediate_value_linear (L i - L n) ((i : ℝ) - n) mid hi exponential_inverse_for_level_two.le
        (by linarith) (by linarith)
      exact hc i hi' n hn opaque_X_property_from_group_data σ (by linarith) pfaffian_as_determinant_of_submatrix (by linarith)
  have h_support_ne : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * lo < L n + n * lo ∨ (L i + i * lo = L n + n * lo ∧ i < n) := by
    intro i hi' opaque_X_property_from_group_data
    have hs := hstrict i hi' opaque_X_property_from_group_data
    rcases lt_trichotomy (L i + i * lo) (L n + n * lo) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - lo) > 0 := by nlinarith
      have h2 : (n : ℝ) - i > 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (i : ℝ) < n by linarith)
    · exfalso
      obtain ⟨σ, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation⟩ := intermediate_value_linear (L n - L i) ((n : ℝ) - i) lo mid hm1.le
        (by linarith) (by linarith)
      exact hc i hi' n hn opaque_X_property_from_group_data σ hs1 (by linarith) (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · unfold weighted_support_sup
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases opaque_X_property_from_group_data : i = n
      · rw [opaque_X_property_from_group_data]
      · rw [mk_le_iff_padic_valuation_gauss_norm]
        rcases h_support_ne_2 i hi' opaque_X_property_from_group_data with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * hi) (-1 * (i : ℤ)))
        hn
  · unfold weighted_support_sup
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases opaque_X_property_from_group_data : i = n
      · rw [opaque_X_property_from_group_data]
      · rw [mk_le_iff_padic_valuation_gauss_norm]
        rcases h_support_ne i hi' opaque_X_property_from_group_data with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * lo) (1 * (i : ℤ)))
        hn

theorem crossing_in {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (g : ratfunc_over_padic_algcl p) (P Q : (padic_alg_cl_abbrev p)[X])
    (hP : P = g.num ∨ P = g.denom) (hQ : Q = g.num ∨ Q = g.denom) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ (ex b P).support) (hj : j ∈ (ex b Q).support) (σ : ℝ)
    (h : Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ) :
    σ ∈ degenerate_sigma_set b g :=
  ⟨P, by rcases hP with rfl | rfl <;> simp, Q, by rcases hQ with rfl | rfl <;> simp, i, j, hij,
    Polynomial.mem_support_iff.1 hi, Polynomial.mem_support_iff.1 hj, h⟩

theorem interval_empty_symmetry_relations {p : ℕ} [Fact p.Prime] (b : padic_alg_cl_abbrev p) (lo hi : ℝ) (hlt : lo < hi)
    (g : ratfunc_over_padic_algcl p) (hc : ∀ σ ∈ degenerate_sigma_set b g, ¬ (lo < σ ∧ σ < hi)) :
    valuation_int_part (map_scalar_mult b true lo 1 g) = -valuation_int_part (map_scalar_mult b true hi (-1) g) ∧
    log_cubed_bound (map_scalar_mult b true lo 1 g) = log_cubed_bound (map_scalar_mult b true hi (-1) g) - (hi - lo) * valuation_int_part (map_scalar_mult b true hi (-1) g) ∧
    (map_scalar_mult b true hi (-1) g ≤ 1 ↔ map_scalar_mult b true lo 1 g ≤ 1) := by
  by_cases hg : g = 0
  · subst hg
    simp [valuation_int_part, log_cubed_bound]
  have hnum := RatFunc.num_ne_zero hg
  have hden := RatFunc.denom_ne_zero g
  have own : ∀ P : (padic_alg_cl_abbrev p)[X], (P = g.num ∨ P = g.denom) →
      ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
        Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ :=
    fun P hP i hi j hj hij σ h1 h2 h =>
      hc σ (crossing_in b g P P hP hP i j hij hi hj σ h) ⟨h1, h2⟩
  obtain ⟨n1, hn1, h_one_add_h, h_dominant_term⟩ := dominant_term_at_endpoints b g.num hnum lo hi hlt (own _ (Or.inl rfl))
  obtain ⟨norm_of_two_eq_half, hn2, endpoint_bound, h_log_product_bound_2⟩ := dominant_term_at_endpoints b g.denom hden lo hi hlt (own _ (Or.inr rfl))
  have cross : n1 ≠ norm_of_two_eq_half → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b g.num).coeff n1‖ + n1 * σ ≠ Real.log ‖(ex b g.denom).coeff norm_of_two_eq_half‖ + norm_of_two_eq_half * σ :=
    fun kernel_nonzero_3 σ h1 h2 h =>
      hc σ (crossing_in b g _ _ (Or.inl rfl) (Or.inr rfl) n1 norm_of_two_eq_half kernel_nonzero_3 hn1 hn2 σ h) ⟨h1, h2⟩
  set A1 := Real.log ‖(ex b g.num).coeff n1‖
  set A2 := Real.log ‖(ex b g.denom).coeff norm_of_two_eq_half‖
  rw [eval_rat_eq_ratio, eval_rat_eq_ratio, h_one_add_h, h_dominant_term, endpoint_bound, h_log_product_bound_2, mk_div_eq,
    mk_div_eq, mk_snd_eq, mk_snd_eq, mk_fst_eq_padic_valuation_gauss_norm, mk_fst_eq_padic_valuation_gauss_norm,
    one_eq_mk_zero_zero_padic_valuation_gauss_norm_3, mk_le_iff_padic_valuation_gauss_norm, mk_le_iff_padic_valuation_gauss_norm]
  refine ⟨by ring, by push_cast; ring, ?_⟩
  by_cases hn : n1 = norm_of_two_eq_half
  · subst hn
    constructor
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
  · have cr := cross hn
    have hlen : 0 < hi - lo := by linarith
    rcases lt_or_gt_of_ne hn with h12 | h12
    · have hB : (n1 : ℝ) < norm_of_two_eq_half := by exact_mod_cast h12
      have hd : A1 + n1 * lo - (A2 +      norm_of_two_eq_half * lo) - (A1 + n1 * hi - (A2 + norm_of_two_eq_half * hi)) =
          (hi - lo) * (norm_of_two_eq_half - n1) := by ring
      have hpos : 0 < (hi - lo) * ((norm_of_two_eq_half : ℝ) - n1) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨_, h'⟩)
        · by_cases hl : A1 + n1 * lo      - (A2 + norm_of_two_eq_half * lo) ≤ 0
          · rcases hl.lt_or_eq with hl    | hl
            · exact Or.inl hl
            · exact Or.inr ⟨hl, by omega⟩
          · exfalso
            push Not at hl
            obtain ⟨σ, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := intermediate_value_linear (A2 - A1) ((norm_of_two_eq_half : ℝ) - n1) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    · have hB : (norm_of_two_eq_half : ℝ) < n1 := by exact_mod_cast h12
      have hd : A1 + n1 * hi - (A2 +      norm_of_two_eq_half * hi) - (A1 + n1 * lo - (A2 + norm_of_two_eq_half * lo)) =
          (hi - lo) * (n1 - norm_of_two_eq_half) := by ring
      have hpos : 0 < (hi - lo) * ((n1    : ℝ) - norm_of_two_eq_half) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | ⟨_, h'⟩)
        · by_cases hh : A1 + n1 * hi      - (A2 + norm_of_two_eq_half * hi) ≤ 0
          · rcases hh.lt_or_eq with hh    | hh
            · exact Or.inl hh
            · exact Or.inr ⟨hh, by omega⟩
          · exfalso
            push Not at hh
            obtain ⟨σ, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := intermediate_value_linear (A1 - A2) ((n1 : ℝ) - norm_of_two_eq_half) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega

theorem norm_monotone_decreasing_sequence {p : ℕ} [Fact p.Prime] (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p)
    (h : ∀ j < m, ‖max_distance (j + 1)‖ < ‖max_distance j‖) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ m) :
    ‖max_distance i'‖ ≤ ‖max_distance i‖ := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).le.trans (ih (by omega))

theorem nearest_point_recovery {p : ℕ} [Fact p.Prime] (T : padic_alg_cl_abbrev p → Set (ratfunc_over_padic_algcl p)) (Z : Finset (padic_alg_cl_abbrev p))
    (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p) (hG : valuation_structure_valuation_core_properties p Z T m max_distance) (j : ℕ) (y : filtration_index_type Z m max_distance)
    (hy : y.1.1 = j + 1) (z : padic_alg_cl_abbrev p) (hz : ‖z - y.1.2‖ < ‖max_distance j‖) :
    nearest_in_finset Z (Real.log ‖max_distance j‖) z = y.1.2 := by
  have hjm : j < m := by have := y.2.1; omega
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖max_distance i‖) = ‖max_distance i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.2 (hG.2.1 i hi))
  have poly_arg_vanishes : y.1.2 ∈ Z := y.2.2.1
  have hlt : ‖max_distance (j + 1)‖ < ‖max_distance j‖ := hG.2.2.1 j hjm
  unfold nearest_in_finset
  have hex : ∃ w ∈ Z, ‖w - z‖ < Real.exp (Real.log ‖max_distance j‖) :=
    ⟨y.1.2, poly_arg_vanishes, by rw [hr j hjm.le, ← norm_neg, neg_sub]; exact hz⟩
  simp only [hex, ↓reduceIte]
  calc _ = nearest_element_in_finset Z (Real.log ‖max_distance y.1.1‖) y.1.2 := ?_
    _ = y.1.2 := y.2.2.2
  unfold nearest_element_in_finset
  congr 1
  funext w
  apply propext
  rw [hr j hjm.le, hr _ y.2.1, hy]
  constructor
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    by_cases hwy : w = y.1.2
    · rw [hwy, sub_self, norm_zero]; exact norm_nonneg _
    obtain ⟨-, -, i, hasFDeriv_im_of_hasDerivAt, hi⟩ := hG.2.2.2.1 w hw y.1.2 poly_arg_vanishes hwy
    have h2 : ‖w - y.1.2‖ < ‖max_distance j‖ := by
      have := lattice_hom_data (w - z) (z - y.1.2)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt h1 hz)
    rw [← hi] at h2 ⊢
    have hji : j < i := by
      by_contra hh
      exact absurd (norm_monotone_decreasing_sequence m max_distance hG.2.2.1 i j (by omega) hjm.le) (not_le.2 h2)
    exact norm_monotone_decreasing_sequence m max_distance hG.2.2.1 (j + 1) i (by omega) hasFDeriv_im_of_hasDerivAt
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    have := lattice_hom_data (w - y.1.2) (y.1.2 - z)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt (h1.trans_lt hlt) ?_)
    rw [← norm_neg, neg_sub]
    exact hz

theorem edge_symmetry_relations (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l)
    (closure_set : (ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p) → Set (ratfunc_over_padic_algcl p)) (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p)
    (hG : valuation_structure_valuation_core_properties p Z (fun b => closure_set (frobenius_lift_quotient_rule l b)) m max_distance) (e e' : Σ x : filtration_index_type Z m max_distance, (filtration_star_map p l hl Z m max_distance x).Dir)
    (h : leaf_pair_def p l hl Z m max_distance e e') :
    (filtration_star_map p l hl Z m max_distance e.1).δ e.2 = (filtration_star_map p l hl Z m max_distance e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
      ∀ g ∈ closure_set ((filtration_star_map p l hl Z m max_distance e.1).δ e.2),
        valuation_int_part ((filtration_star_map p l hl Z m max_distance e'.1).w e'.2 g) = -valuation_int_part ((filtration_star_map p l hl Z m max_distance e.1).w e.2 g) ∧
        log_cubed_bound ((filtration_star_map p l hl Z m max_distance e'.1).w e'.2 g) =
          log_cubed_bound ((filtration_star_map p l hl Z m max_distance e.1).w e.2 g) - len * valuation_int_part ((filtration_star_map p l hl Z m max_distance e.1).w e.2 g) ∧
        ((filtration_star_map p l hl Z m max_distance e.1).w e.2 g ≤ 1 ↔ (filtration_star_map p l hl Z m max_distance e'.1).w e'.2 g ≤ 1) := by
  rcases h with ⟨hd, coroot_commutes_with_other_e⟩ | ⟨hd, he⟩
  · obtain ⟨x, d⟩ := e
    obtain ⟨y, d'⟩ := e'
    dsimp only at hd coroot_commutes_with_other_e
    subst coroot_commutes_with_other_e
    obtain ⟨h_pos_zero_two, z, rfl, hz⟩ := hd
    have hc := nearest_point_recovery _ Z m max_distance hG x.1.1 y h_pos_zero_two z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have poly_arg_vanishes : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖max_distance (x.1.1 + 1)‖ < Real.log ‖max_distance x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖max_distance x.1.1‖ - Real.log ‖max_distance y.1.1‖, by rw [h_pos_zero_two]; linarith,
      fun g hg => ?_⟩
    · show frobenius_lift_quotient_rule l (nearest_in_finset Z (Real.log ‖max_distance x.1.1‖) z.1) = frobenius_lift_quotient_rule l y.1.2
      rw [hc]
    · change g ∈ closure_set (frobenius_lift_quotient_rule l (nearest_in_finset Z (Real.log ‖max_distance x.1.1‖) z.1)) at hg
      rw [hc] at hg
      have h_basis_ext : ∀ σ ∈ degenerate_sigma_set y.1.2 g,
          ¬ (Real.log ‖max_distance (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖max_distance x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ poly_arg_vanishes g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := interval_empty_symmetry_relations y.1.2 _ _ hlt g h_basis_ext
      rw [← h_pos_zero_two] at c1 c2 matrix_divisibility_implies_subspace_preservation
      have hw1 : (filtration_star_map p l hl Z m max_distance x).w (some z) g =
          map_scalar_mult y.1.2 true (Real.log ‖max_distance x.1.1‖) (-1) g := by
        show map_scalar_mult (nearest_in_finset Z (Real.log ‖max_distance x.1.1‖) z.1) true (Real.log ‖max_distance x.1.1‖) (-1) g = _
        rw [hc]
      have exists_lift_with_decomposition : (filtration_star_map p l hl Z m max_distance y).w none g = map_scalar_mult y.1.2 true (Real.log ‖max_distance y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, exists_lift_with_decomposition]
      exact ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩
  · obtain ⟨y, d'⟩ := e
    obtain ⟨x, d⟩ := e'
    dsimp only at hd he
    subst he
    obtain ⟨h_pos_zero_two, z, rfl, hz⟩ := hd
    have hc := nearest_point_recovery _ Z m max_distance hG x.1.1 y h_pos_zero_two z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have poly_arg_vanishes : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖max_distance (x.1.1 + 1)‖ < Real.log ‖max_distance x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖max_distance x.1.1‖ - Real.log ‖max_distance y.1.1‖, by rw [h_pos_zero_two]; linarith,
      fun g hg => ?_⟩
    · show frobenius_lift_quotient_rule l y.1.2 = frobenius_lift_quotient_rule l (nearest_in_finset Z (Real.log ‖max_distance x.1.1‖) z.1)
      rw [hc]
    · change g ∈ closure_set (frobenius_lift_quotient_rule l y.1.2) at hg
      have h_basis_ext : ∀ σ ∈ degenerate_sigma_set y.1.2 g,
          ¬ (Real.log ‖max_distance (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖max_distance x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ poly_arg_vanishes g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := interval_empty_symmetry_relations y.1.2 _ _ hlt g h_basis_ext
      rw [← h_pos_zero_two] at c1 c2 matrix_divisibility_implies_subspace_preservation
      have hw1 : (filtration_star_map p l hl Z m max_distance x).w (some z) g =
          map_scalar_mult y.1.2 true (Real.log ‖max_distance x.1.1‖) (-1) g := by
        show map_scalar_mult (nearest_in_finset Z (Real.log ‖max_distance x.1.1‖) z.1) true (Real.log ‖max_distance x.1.1‖) (-1) g = _
        rw [hc]
      have exists_lift_with_decomposition : (filtration_star_map p l hl Z m max_distance y).w none g = map_scalar_mult y.1.2 true (Real.log ‖max_distance y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, exists_lift_with_decomposition]
      refine ⟨by omega, ?_, matrix_divisibility_implies_subspace_preservation.symm⟩
      rw [c2, c1]
      push_cast
      ring


theorem exponential_map_close_to_identity {p : ℕ} [Fact p.Prime] (s : ℝ) (x : padic_alg_cl_abbrev p) :
    ‖epsilon_ball_pick s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem exponential_map_constant_on_ball {p : ℕ} [Fact p.Prime] (s : ℝ) {x x' : padic_alg_cl_abbrev p}
    (h : ‖x - x'‖ < Real.exp s) : epsilon_ball_pick s x = epsilon_ball_pick s x' := by
  unfold epsilon_ball_pick
  congr 1
  funext y
  apply propext
  constructor
  · intro h1
    have := lattice_hom_data (y - x) (x - x')
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt h1 h)
  · intro h1
    have := lattice_hom_data (y - x') (x' - x)
    rw [sub_add_sub_cancel, ← norm_neg (x' - x), neg_sub] at this
    exact this.trans_lt (max_lt h1 h)

theorem exp_log_norm_identity {p : ℕ} [Fact p.Prime] {Z : Finset (padic_alg_cl_abbrev p)} {T : padic_alg_cl_abbrev p → Set (ratfunc_over_padic_algcl p)}
    {m : ℕ} {max_distance : ℕ → padic_alg_cl_abbrev p} (hG : valuation_structure_valuation_core_properties p Z T m max_distance) {j : ℕ} (hj : j ≤ m) :
    Real.exp (Real.log ‖max_distance j‖) = ‖max_distance j‖ :=
  Real.exp_log (norm_pos_iff.mpr (hG.2.1 j hj))

theorem zero_index_unique_root {p : ℕ} [Fact p.Prime] {Z : Finset (padic_alg_cl_abbrev p)} {T : padic_alg_cl_abbrev p → Set (ratfunc_over_padic_algcl p)}
    {m : ℕ} {max_distance : ℕ → padic_alg_cl_abbrev p} (hG : valuation_structure_valuation_core_properties p Z T m max_distance) (x : filtration_index_type Z m max_distance) (hx : x.1.1 = 0) :
    x = filtration_root Z m max_distance hG.1 := by
  obtain ⟨⟨j, a⟩, hjm, ha, hc⟩ := x
  simp only at hx
  subst hx
  have hc' : nearest_element_in_finset Z (Real.log ‖max_distance 0‖) a = a := hc
  have hd : ‖a - 0‖ ≤ Real.exp (Real.log ‖max_distance 0‖) := by
    rw [exp_log_norm_identity hG (Nat.zero_le m)]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hG.2.2.2.1 a ha 0 hG.1 h0).2.1.le
  apply Subtype.ext
  show ((0 : ℕ), a) = (0, nearest_element_in_finset Z (Real.log ‖max_distance 0‖) 0)
  rw [Prod.mk.injEq]
  exact ⟨rfl, hc'.symm.trans (nearest_element_coherent Z _ hd)⟩

theorem successor_has_nontrivial_direction {p : ℕ} [Fact p.Prime] {Z : Finset (padic_alg_cl_abbrev p)} {T : padic_alg_cl_abbrev p → Set (ratfunc_over_padic_algcl p)}
    {m : ℕ} {max_distance : ℕ → padic_alg_cl_abbrev p} (hG : valuation_structure_valuation_core_properties p Z T m max_distance) (x : filtration_index_type Z m max_distance) (i : ℕ)
    (hi : x.1.1 = i + 1) :
    ∃ (y : filtration_index_type Z m max_distance) (d : ball_data_type y.1.2 (Real.log ‖max_distance y.1.1‖)),
      d ≠ none ∧ successor_relation y d x := by
  have hasFDeriv_im_of_hasDerivAt : i ≤ m := by have := x.2.1; omega
  have hcs := nearest_element_properties (Real.log ‖max_distance i‖) x.2.2.1
  have hr := exponential_map_close_to_identity (Real.log ‖max_distance i‖) x.1.2
  have h_r_le_r_prime := exponential_map_constant_on_ball (Real.log ‖max_distance i‖) hr
  have hz : ‖epsilon_ball_pick (Real.log ‖max_distance i‖) x.1.2 - nearest_element_in_finset Z (Real.log ‖max_distance i‖) x.1.2‖ ≤
      Real.exp (Real.log ‖max_distance i‖) := by
    have := lattice_hom_data (epsilon_ball_pick (Real.log ‖max_distance i‖) x.1.2 - x.1.2)
      (x.1.2 - nearest_element_in_finset Z (Real.log ‖max_distance i‖) x.1.2)
    rw [sub_add_sub_cancel] at this
    refine this.trans (max_le hr.le ?_)
    rw [← norm_neg, neg_sub]
    exact hcs.2
  refine ⟨⟨(i, nearest_element_in_finset Z (Real.log ‖max_distance i‖) x.1.2), hasFDeriv_im_of_hasDerivAt, hcs.1, nearest_element_coherent Z _ hcs.2⟩,
    some ⟨epsilon_ball_pick (Real.log ‖max_distance i‖) x.1.2, hz, h_r_le_r_prime⟩, Option.some_ne_none _, hi, _, rfl, ?_⟩
  show ‖epsilon_ball_pick (Real.log ‖max_distance i‖) x.1.2 - x.1.2‖ < ‖max_distance i‖
  exact hr.trans_eq (exp_log_norm_identity hG hasFDeriv_im_of_hasDerivAt)

theorem connectivity_and_direction_structure (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (Z : Finset (padic_alg_cl_abbrev p))
    (T : padic_alg_cl_abbrev p → Set (ratfunc_over_padic_algcl p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p) (hG : valuation_structure_valuation_core_properties p Z T m max_distance) :
    (∀ x, Relation.ReflTransGen (fun y z => ∃ d d', leaf_pair_def p l hl Z m max_distance ⟨y, d⟩ ⟨z, d'⟩)
      (filtration_root Z m max_distance hG.1) x) ∧
    (∀ x, x ≠ filtration_root Z m max_distance hG.1 → ∃ (y : filtration_index_type Z m max_distance) (d : (filtration_star_map p l hl Z m max_distance y).Dir),
      d ≠ none ∧ leaf_pair_def p l hl Z m max_distance ⟨x, none⟩ ⟨y, d⟩ ∧ m - x.1.1 < m - y.1.1) ∧
    (∀ x (d : (filtration_star_map p l hl Z m max_distance x).Dir) e', d ≠ none → leaf_pair_def p l hl Z m max_distance ⟨x, d⟩ e' →
      e'.2 = none ∧ m - e'.1.1.1 < m - x.1.1) ∧
    (∀ x e', leaf_pair_def p l hl Z m max_distance ⟨x, none⟩ e' → e'.2 ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices h : ∀ (n : ℕ) (x : filtration_index_type Z m max_distance), x.1.1 = n →
        Relation.ReflTransGen (fun y z => ∃ d d', leaf_pair_def p l hl Z m max_distance ⟨y, d⟩ ⟨z, d'⟩)
          (filtration_root Z m max_distance hG.1) x from fun x => h _ x rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl := zero_index_unique_root hG x hx
      exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro x hx
      obtain ⟨y, d, _, hd⟩ := successor_has_nontrivial_direction hG x i hx
      exact (ih y (by have := hd.1; omega)).tail ⟨d, none, Or.inl ⟨hd, rfl⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.1.1 = i + 1 := by
      rcases h : x.1.1 with _ | i
      · exact absurd (zero_index_unique_root hG x h) hx
      · exact ⟨i, rfl⟩
    obtain ⟨y, d, hdn, hd⟩ := successor_has_nontrivial_direction hG x i hi
    refine ⟨y, d, hdn, Or.inr ⟨hd, rfl⟩, ?_⟩
    have := x.2.1
    have := hd.1
    omega
  · rintro x d e' hdn (⟨hd, he⟩ | ⟨_, hd⟩)
    · refine ⟨he, ?_⟩
      have h1 : e'.1.1.1 ≤ m := e'.1.2.1
      have h2 : e'.1.1.1 = x.1.1 + 1 := hd.1
      omega
    · exact absurd hd hdn
  · rintro x e' (⟨⟨_, z, hz, _⟩, _⟩ | ⟨⟨_, z, hz, _⟩, _⟩)
    · cases hz
    · rw [hz]
      exact Option.some_ne_none _

theorem finite_indexed_family {p : ℕ} [Fact p.Prime] (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p) :
    Finite (filtration_index_type Z m max_distance) :=
  Finite.of_injective (β := Fin (m + 1) × Z)
    (fun x => (⟨x.1.1, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1.2, x.2.2.1⟩)) (by
      rintro ⟨⟨j, a⟩, h⟩ ⟨⟨j', a'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)

def complex_construction (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (base : Set (ratfunc_over_padic_algcl p))
    (closure_set : (ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p) → Set (ratfunc_over_padic_algcl p)) (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p)
    (hG : valuation_structure_valuation_core_properties p Z (fun b => closure_set (frobenius_lift_quotient_rule l b)) m max_distance) (hB : zeros_in_finite_set Z base) :
    Complex p (padic_alg_cl_abbrev p) (ratfunc_over_padic_algcl p) (norm_quotient_bound p) base closure_set where
  V := filtration_index_type Z m max_distance
  finite := finite_indexed_family Z m max_distance
  root := filtration_root Z m max_distance hG.1
  S := filtration_star_map p l hl Z m max_distance
  Edge := leaf_pair_def p l hl Z m max_distance
  symm _ _ h := h.symm
  kinds x d := trichotomy_or_case_analysis p l hl base closure_set Z m max_distance hG hB x d
  edge e e' h := edge_symmetry_relations p l hl closure_set Z m max_distance hG e e' h
  conn := (connectivity_and_direction_structure p l hl Z _ m max_distance hG).1

def weighted_tree_extension (p : ℕ) [Fact p.Prime] (l : padic_alg_cl_abbrev p → padic_alg_cl_abbrev p) (hl : near_logarithm_conditions p l) (base : Set (ratfunc_over_padic_algcl p))
    (closure_set : (ratfunc_over_padic_algcl p → ratfunc_over_padic_algcl p) → Set (ratfunc_over_padic_algcl p)) (Z : Finset (padic_alg_cl_abbrev p)) (m : ℕ) (max_distance : ℕ → padic_alg_cl_abbrev p)
    (hG : valuation_structure_valuation_core_properties p Z (fun b => closure_set (frobenius_lift_quotient_rule l b)) m max_distance) (hB : zeros_in_finite_set Z base) :
    (complex_construction p l hl base closure_set Z m max_distance hG hB).complex_height_structure (Algebra.adjoin (padic_alg_cl_abbrev p) {(RatFunc.X : ratfunc_over_padic_algcl p)}) where
  up _ := none
  height x := m - x.1.1
  bounded_degree_polynomial_representation_height_integrality_etal x := (main_compilation_theorem p l Z x.1.2 (max_distance x.1.1)).2.2.2.2.2.2.1
  top := (star_branching p l hl Z _ _ _).1 fun g hg σ hσ =>
    (hG.2.2.2.2 _ (nearest_element_properties _ hG.1).1 g hg σ hσ).2.1
  parent := (connectivity_and_direction_structure p l hl Z _ m max_distance hG).2.1
  child := (connectivity_and_direction_structure p l hl Z _ m max_distance hG).2.2.1
  no_self_loop := (connectivity_and_direction_structure p l hl Z _ m max_distance hG).2.2.2
  poly x g hg := by
    obtain ⟨h1, h2, h3⟩ := (main_compilation_theorem p l Z x.1.2 (max_distance x.1.1)).2.2.2.2.2.2.2 g hg
    refine ⟨h1, h2 _, fun d => ⟨h2 _, ?_⟩⟩
    rcases d with _ | d
    · intro h
      exact absurd rfl h
    · intro _
      exact h3 _

end main_p_prop_result

theorem main_p_prop_result : arith_definability_transfer := by
  intro hE p hp
  obtain ⟨l, hl⟩ := hE p
  refine ⟨bounded_height_framework.derivation_valuation_complex.main_p_prop_result.norm_quotient_bound p,
    (Classical.choose_spec (bounded_height_framework.derivation_valuation_complex.main_p_prop_result.exists_p_ratfunc_derivative p)).1, ?_⟩
  intro base closure_set hb ht
  obtain ⟨Z, m, max_distance, hB, hG⟩ := bounded_height_framework.derivation_valuation_complex.main_p_prop_result.exists_good_sequence p base
    (fun b => closure_set (bounded_height_framework.derivation_valuation_complex.main_p_prop_result.frobenius_lift_quotient_rule l b)) hb (fun b => ht _)
  exact ⟨bounded_height_framework.derivation_valuation_complex.main_p_prop_result.complex_construction p l hl base closure_set Z m max_distance hG hB,
    ⟨bounded_height_framework.derivation_valuation_complex.main_p_prop_result.weighted_tree_extension p l hl base closure_set Z m max_distance hG hB⟩⟩

end bounded_height_framework.derivation_valuation_complex
