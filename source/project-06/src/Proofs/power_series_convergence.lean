module
public import Proofs.qshift_modular_property
public import Proofs.laurent_derivative_rules
public import Proofs.fourier_coefficient_vanishing

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sum_range_eq_when_tail_vanishes {M : Type*} [AddCommMonoid M] {f : ℕ → M} {a b : ℕ}
    (h : ∀ i, min a b ≤ i → f i = 0) :
    ∑ i ∈ Finset.range a, f i = ∑ i ∈ Finset.range b, f i := by
  rcases le_total a b with hab | hab
  · exact Finset.sum_subset (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
      (fun i _ hi => h i (by simp only [Finset.mem_range] at hi; omega))
  · exact (Finset.sum_subset (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)
      (fun i _ hi => h i (by simp only [Finset.mem_range] at hi; omega))).symm

private lemma hahn_shift_coefficient (e : ℕ) (S : PowerSeries ℂ) (n : ℤ) :
    ((HahnSeries.single (-1 : ℤ) (1 : ℂ) : LaurentSeries ℂ) ^ e *
        HahnSeries.ofPowerSeries ℤ ℂ S).coeff n =
      if 0 ≤ n + e then PowerSeries.coeff (n + e).toNat S else 0 := by
  rw [HahnSeries.single_pow, one_pow, HahnSeries.coeff_single_mul, one_mul,
    PowerSeries.coeff_coe]
  have h1 : n - e • (-1 : ℤ) = n + e := by simp
  rw [h1]
  by_cases hn : 0 ≤ n + e
  · have h2 : ¬ (n + e < 0) := by omega
    simp only [h2, hn, ↓reduceIte]
    rw [show (n + e).natAbs = (n + e).toNat by omega]
  · have h2 : n + e < 0 := by omega
    simp only [h2, hn, ↓reduceIte]

private def power_series_converges_to_valuation_height_bounds_5 (x : ℂ) (S : PowerSeries ℂ) (v : ℂ) : Prop :=
  (Summable fun n => ‖PowerSeries.coeff n S * x ^ n‖) ∧
    HasSum (fun n => PowerSeries.coeff n S * x ^ n) v

private lemma monomial_converges (x : ℂ) {S : PowerSeries ℂ} (e : ℕ)
    (h : ∀ n, n ≠ e → PowerSeries.coeff n S = 0) :
    power_series_converges_to_valuation_height_bounds_5 x S (PowerSeries.coeff e S * x ^ e) :=
  ⟨(hasSum_single e fun n hn => by simp [h n hn]).summable,
    hasSum_single e fun n hn => by simp [h n hn]⟩

private lemma constant_converges (x r : ℂ) : power_series_converges_to_valuation_height_bounds_5 x (PowerSeries.C r) r := by
  simpa using monomial_converges x (S := PowerSeries.C r) 0
    (fun n hn => by simp [PowerSeries.coeff_C, hn])

private lemma identity_converges (x : ℂ) : power_series_converges_to_valuation_height_bounds_5 x PowerSeries.X x := by
  simpa using monomial_converges x (S := PowerSeries.X) 1
    (fun n hn => by simp [PowerSeries.coeff_X, hn])

private lemma power_series_converges_to_valuation_height_bounds_5.mul {x u v : ℂ} {S T : PowerSeries ℂ} (hS : power_series_converges_to_valuation_height_bounds_5 x S u)
    (hT : power_series_converges_to_valuation_height_bounds_5 x T v) : power_series_converges_to_valuation_height_bounds_5 x (S * T) (u * v) := by
  have key : ∀ n, PowerSeries.coeff n (S * T) * x ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (PowerSeries.coeff kl.1 S * x ^ kl.1) * (PowerSeries.coeff kl.2 T * x ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_beta => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_beta
    rw [← exists_compatible_beta, pow_add]
    ring
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hS.1 hT.1
  refine ⟨by simpa only [key] using hsum, ?_⟩
  simp only [key]
  convert hsum.of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hS.1 hT.1, hS.2.tsum_eq,
    hT.2.tsum_eq]

private lemma power_series_converges_to_valuation_height_bounds_5.pow {x v : ℂ} {S : PowerSeries ℂ} (hS : power_series_converges_to_valuation_height_bounds_5 x S v) (k : ℕ) :
    power_series_converges_to_valuation_height_bounds_5 x (S ^ k) (v ^ k) := by
  induction k with
  | zero => simpa using constant_converges x 1
  | succ k ih => simpa only [pow_succ] using ih.mul hS

private lemma power_series_converges_to_valuation_height_bounds_5.eval_finset_sum_valuation_height_bounds_5 {ι : Type*} (s : Finset ι) {x : ℂ} {S : ι → PowerSeries ℂ} {v : ι → ℂ}
    (h : ∀ i ∈ s, power_series_converges_to_valuation_height_bounds_5 x (S i) (v i)) : power_series_converges_to_valuation_height_bounds_5 x (∑ i ∈ s, S i) (∑ i ∈ s, v i) := by
  refine ⟨?_, ?_⟩
  · simp only [map_sum, Finset.sum_mul]
    exact (summable_sum fun i hi => (h i hi).1).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => norm_sum_le _ _
  · simp only [map_sum, Finset.sum_mul]
    exact hasSum_sum fun i hi => (h i hi).2

private lemma summable_modular_form_qseries {A : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : qparam_expansion_property 1 A f β) (τ : ℍ) :
    Summable fun n => ‖β n * Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ n‖ := by
  let τ' : ℍ := UpperHalfPlane.mk ((τ : ℂ) / 2) (by
    have := τ.im_pos
    simp only [Complex.div_ofNat_im, UpperHalfPlane.coe_im]
    linarith)
  set q' := Function.Periodic.qParam ((1 : ℕ) : ℝ) τ'
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) τ = q' ^ 2 := by
    simp only [q', Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    simp only [τ']
    push_cast
    ring
  have hq' : ‖q'‖ < 1 := Function.Periodic.norm_qParam_lt_one (by norm_num) τ'.im_pos
  have hlim : Filter.Tendsto (fun n => ‖β n * q' ^ n‖) Filter.atTop (nhds 0) := by
    simpa only [norm_zero] using ((h.2 τ').summable.tendsto_atTop_zero).norm
  have homogeneous_form_eval_diophantine_approximation_main_2 := hlim.eventually (Iio_mem_nhds zero_lt_one)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => ‖q'‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) hq') ?_
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with n hn
  have e1 : β n * (q' ^ 2) ^ n = (β n * q' ^ n) * q' ^ n := by ring
  rw [norm_norm, hq, e1, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (le_of_lt hn)

private lemma convolution_formula_positive {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hc : ∀ s X, s < -(A : ℤ) → c s X = 0) (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (n : ℤ) {N : ℕ} (hN : n * p + A < N) :
    convolution_sum A c g n = ∑ X, ∑ m ∈ Finset.range N, c (n * p - m) X * g m X := by
  unfold convolution_sum
  refine Finset.sum_congr rfl fun X _ => sum_range_eq_when_tail_vanishes fun m hm => ?_
  rw [hc _ _ (by omega), zero_mul]

private lemma convolution_vanishes_negative {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hc : ∀ s X, s < -(A : ℤ) → c s X = 0) (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    {n : ℤ} (hn : n * p + A < 0) : convolution_sum A c g n = 0 := by
  rw [convolution_formula_positive hc g n (N := 0) (by omega)]
  simp

private lemma coeff_mul_shifted_convolution {a : ℕ → ℤ} {A E : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : ∀ s X, s < -(A : ℤ) → c s X = 0)
    (hc' : ∀ s X, s < -((A + p : ℕ) : ℤ) → (∑ k ∈ Finset.range ((s + A + p).toNat + 1),
      (a k : ℂ) * c (s + p - p * (k : ℤ)) X) = 0)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (h_le_sup_left : A < (E + 1) * p) {S : PowerSeries ℂ}
    (hS : ∀ n : ℕ, PowerSeries.coeff n S = convolution_sum A c g ((n : ℤ) - E)) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun k => (a k : ℂ)) * S) =
      convolution_sum (A + p) (fun m X => ∑ k ∈ Finset.range ((m + A + p).toNat + 1),
        (a k : ℂ) * c (m + p - p * (k : ℤ)) X) g ((n : ℤ) - (E + 1)) := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have a_lt_bound : (A : ℤ) < (E + 1) * p := by exact_mod_cast h_le_sup_left
  set N : ℕ := n * p + A + n + 1 with hN
  have hN' : (N : ℤ) = n * p + A + n + 1 := by simp [hN]
  set R : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ → ℂ :=
    fun i X m => (a i : ℂ) * (c (((n : ℤ) - i - E) * p - m) X * g m X) with h_rho_def
  have hR : ∀ i X m, n < i → R i X m = 0 := by
    intro i X m hi
    have h1 : ((n : ℤ) - i - E) * p ≤ (-(E : ℤ) - 1) * p :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    simp only [h_rho_def]
    rw [hc _ _ (by nlinarith), zero_mul, mul_zero]
  have hL : PowerSeries.coeff n (PowerSeries.mk (fun k => (a k : ℂ)) * S) =
      ∑ i ∈ Finset.range N, ∑ X, ∑ m ∈ Finset.range N, R i X m := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Finset.sum_congr rfl fun i hi => ?_).trans (sum_range_eq_when_tail_vanishes fun i hi =>
      Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m _ => hR i X m (by omega))
    have hi' : i ≤ n := by simp only [Finset.mem_range] at hi; omega
    have e1 : (((n - i : ℕ) : ℤ) - E) = (n : ℤ) - i - E := by push_cast [Nat.cast_sub hi']; ring
    simp only [PowerSeries.coeff_mk, hS, e1]
    have h1 : ((n : ℤ) - i - E) * p ≤ n * p :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [convolution_formula_positive hc g _ (N := N) (by rw [hN']; nlinarith), Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum]
  have option_equiv_eq : convolution_sum (A + p) (fun m X => ∑ k ∈ Finset.range ((m + A + p).toNat + 1),
        (a k : ℂ) * c (m + p - p * (k : ℤ)) X) g ((n : ℤ) - (E + 1)) =
      ∑ i ∈ Finset.range N, ∑ X, ∑ m ∈ Finset.range N, R i X m := by
    have h2 : ((n : ℤ) - (E + 1)) * p + p ≤ n * p := by nlinarith
    rw [convolution_formula_positive hc' g _ (N := N) (by push_cast; rw [hN']; nlinarith)]
    calc _ = ∑ X, ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range N, R i X m := by
          refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine (Finset.sum_congr rfl fun i _ => ?_).trans (sum_range_eq_when_tail_vanishes fun i hi => ?_)
          · simp only [h_rho_def]
            rw [mul_assoc]
            congr 3
            ring
          · simp only [h_rho_def]
            have h3 : (i : ℤ) ≤ i * p := by nlinarith
            have h4 : ((n : ℤ) - (E + 1)) * p - m + A + p < i := by omega
            rw [hc _ _ (by nlinarith), zero_mul, mul_zero]
      _ = ∑ X, ∑ i ∈ Finset.range N, ∑ m ∈ Finset.range N, R i X m :=
          Finset.sum_congr rfl fun X _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hL, option_equiv_eq]

private lemma linear_functional_vanishing_on_special_set (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ)
    (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0)
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hG : rational_weak_modular_form G) {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : coefficient_structure_def G A c) :
    convolution_sum A c (linear_map_coefficient_extraction lam) 0 = 0 := by
  classical
  obtain ⟨hW, A', d, c'', hd, h_constant_bound, hz⟩ := hG
  have hcc := hc.coefficient_function_unique h_constant_bound
  choose z hz using hz
  set r : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℚ := fun s X => (z s X : ℚ) / d with h_r_def
  have hr : ∀ s X, c s X = (r s X : ℂ) := by
    intro s X
    rw [hcc, hz, h_r_def]
    push_cast
    rfl
  set P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
    ∑ X, ∑ m ∈ Finset.range (A + 1), Finsupp.single (m, X) (r (-(m : ℤ)) X) with h_p_def
  have hP : negative_index_coefficient_relation G P := by
    refine ⟨A, c, hc, fun m X => ?_⟩
    simp only [h_p_def, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Prod.mk.injEq]
    rw [Finset.sum_eq_single_of_mem X (Finset.mem_univ _)
      (fun Y _ hY => Finset.sum_eq_zero fun k _ => by simp [hY])]
    simp only [and_true, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hm
    · exact hr _ _
    · rw [Rat.cast_zero]
      exact (hc X).2.1 _ (by omega)
  have hmem : P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨G, ⟨hW, A', d, c'', hd, h_constant_bound, fun s X => ⟨z s X, hz s X⟩⟩, hP⟩)
  have hs : ∀ x (q : ℚ), lam (Finsupp.single x q) = q * lam (Finsupp.single x 1) := fun x q => by
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
  have hl : ((lam P : ℚ) : ℂ) = convolution_sum A c (linear_map_coefficient_extraction lam) 0 := by
    rw [h_p_def, map_sum, Rat.cast_sum]
    unfold convolution_sum
    simp only [zero_mul, zero_add, Int.toNat_natCast, zero_sub]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hs, Rat.cast_mul, ← hr, linear_map_coefficient_extraction]
  rw [← hl, is_homogeneous_2 P hmem, Rat.cast_zero]

theorem period_relation_via_polynomial (h_gen_membership : j_invariant_surjective_equiv) {a : ℕ → ℤ} (ha : qparam_expansion_property 1 1 modular_j_invariant_ratio (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (is_homogeneous_2 : ∀ P ∈ weak_form_relation_submodule p ⊔ determinant_relation_submodule p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hF : rational_weak_modular_form F)
    (hc : coefficient_structure_def F A c) :
    ∃ (P : Polynomial ℂ) (b : ℕ → ℂ), qparam_expansion_property 1 P.natDegree (fun τ => P.eval (modular_j_invariant_ratio τ)) b ∧
      ∀ n : ℤ, convolution_sum A c (linear_map_coefficient_extraction lam) n =
        if 0 ≤ n + P.natDegree then n * b (n + P.natDegree).toNat else 0 := by
  classical
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h_s_c_ne_zero : ∀ s X, s < -(A : ℤ) → c s X = 0 := fun s X hs => (hc X).2.1 s hs
  set complex_series : PowerSeries ℂ := PowerSeries.mk fun k => (a k : ℂ) with power_series_def
  set H : PowerSeries ℂ := PowerSeries.mk fun i => convolution_sum A c (linear_map_coefficient_extraction lam) ((i : ℤ) - A)
    with hH
  have hind : ∀ k : ℕ, ∃ (A' : ℕ) (c' : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ),
      rational_weak_modular_form (fun X τ => modular_j_invariant_ratio τ ^ k * F X τ) ∧
      coefficient_structure_def (fun X τ => modular_j_invariant_ratio τ ^ k * F X τ) A' c' ∧ A' < (k + A + 1) * p ∧
      ∀ n : ℕ, PowerSeries.coeff n (complex_series ^ k * H) =
        convolution_sum A' c' (linear_map_coefficient_extraction lam) ((n : ℤ) - ((k + A : ℕ) : ℤ)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨A, c, by simpa using hF, by simpa using hc, ?_, fun n => by simp [hH]⟩
      have h1 : A < (A + 1) * p := by nlinarith [(Fact.out : p.Prime).one_lt]
      simpa using h1
    | succ k ih =>
      obtain ⟨A', c', hr, he, hlt, co_intertwining⟩ := ih
      have hmul : (fun X τ => modular_j_invariant_ratio τ ^ (k + 1) * F X τ) =
          fun X τ => modular_j_invariant_ratio τ * (modular_j_invariant_ratio τ ^ k * F X τ) := by
        funext X τ
        ring
      have coroot_commutes_with_other_e := he.qshift_preserves_modular_property ha
      rw [← hmul] at coroot_commutes_with_other_e
      have hr' := hr.qshift_preserves_modular_property h_gen_membership ha
      rw [← hmul] at hr'
      refine ⟨A' + p, _, hr', coroot_commutes_with_other_e, by nlinarith, fun n => ?_⟩
      rw [pow_succ', mul_assoc]
      refine (coeff_mul_shifted_convolution (fun s X hs => (he X).2.1 s hs)
        (fun s X hs => (coroot_commutes_with_other_e X).2.1 s hs) _ (E := k + A) hlt co_intertwining n).trans ?_
      congr 1
      push_cast
      ring
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : LaurentSeries ℂ,
      J = HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ 1 * HahnSeries.ofPowerSeries ℤ ℂ complex_series := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : LaurentSeries ℂ,
      h = HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ A * HahnSeries.ofPowerSeries ℤ ℂ H := ⟨_, rfl⟩
  have hJ1 : J.coeff (-1) = 1 := by
    rw [left_kernel_of_one_minus_eps, hahn_shift_coefficient]
    simp [power_series_def, ha0]
  have hJ2 : ∀ n < -1, J.coeff n = 0 := by
    intro n hn
    rw [left_kernel_of_one_minus_eps, hahn_shift_coefficient]
    simp only [show ¬ (0 ≤ n + ((1 : ℕ) : ℤ)) by omega, ↓reduceIte]
  have term_bkiknc : ∀ n : ℤ, h.coeff n = convolution_sum A c (linear_map_coefficient_extraction lam) n := by
    intro n
    rw [hh, hahn_shift_coefficient]
    by_cases hn : 0 ≤ n + A
    · simp only [hn, ↓reduceIte, hH, PowerSeries.coeff_mk]
      congr 1
      omega
    · simp only [hn, ↓reduceIte]
      have h1 : n * p ≤ n * 1 := mul_le_mul_of_nonpos_left hp (by omega)
      exact (convolution_vanishes_negative h_s_c_ne_zero _ (by omega)).symm
  have hk : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0 := by
    intro k
    have e : J ^ k * h = HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ (k + A) *
        HahnSeries.ofPowerSeries ℤ ℂ (complex_series ^ k * H) := by
      rw [left_kernel_of_one_minus_eps, hh, map_mul, map_pow, pow_one, pow_add]
      ring
    obtain ⟨A', c', hr, he, -, co_intertwining⟩ := hind k
    rw [e, hahn_shift_coefficient, zero_add, Int.toNat_natCast]
    simp only [Nat.cast_nonneg, ↓reduceIte]
    rw [co_intertwining, sub_self]
    exact linear_functional_vanishing_on_special_set lam is_homogeneous_2 hr he
  obtain ⟨P, hP⟩ := exists_poly_coeff_relation hJ1 hJ2 hk
  obtain ⟨B, hB⟩ : ∃ B : PowerSeries ℂ, B = ∑ i ∈ Finset.range (P.natDegree + 1),
      PowerSeries.C (P.coeff i) * PowerSeries.X ^ (P.natDegree - i) * complex_series ^ i := ⟨_, rfl⟩
  have hPJ : Polynomial.aeval J P =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ P.natDegree * HahnSeries.ofPowerSeries ℤ ℂ B := by
    rw [Polynomial.aeval_eq_sum_range, hB, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have fiber_product_construction : i ≤ P.natDegree := by simp only [Finset.mem_range] at hi; omega
    have huw : HahnSeries.single (-1 : ℤ) (1 : ℂ) *
        HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X = 1 := by
      rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
      simp
    have key : HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ (P.natDegree - i) *
        HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X ^ (P.natDegree - i) = 1 := by
      rw [← mul_pow, huw, one_pow]
    have hC : algebraMap ℂ (LaurentSeries ℂ) (P.coeff i) = HahnSeries.C (P.coeff i) :=
      by
      simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
    rw [map_mul, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_C,
      Algebra.smul_def, hC, left_kernel_of_one_minus_eps, show HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ P.natDegree =
        HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ i * HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ (P.natDegree - i)
        by rw [← pow_add, Nat.add_sub_cancel' fiber_product_construction]]
    linear_combination (-(HahnSeries.C (P.coeff i) * HahnSeries.single (-1 : ℤ) (1 : ℂ) ^ i *
      HahnSeries.ofPowerSeries ℤ ℂ complex_series ^ i)) * key
  have hPc : ∀ n : ℤ, (Polynomial.aeval J P).coeff n = if 0 ≤ n + P.natDegree then
      PowerSeries.coeff (n + P.natDegree).toNat B else 0 := fun n => by
    rw [hPJ, hahn_shift_coefficient]
  refine ⟨P, fun k => PowerSeries.coeff k B,
    ⟨P.differentiable.comp_mdifferentiable ha.1, fun τ => ?_⟩, fun n => ?_⟩
  · have hA : power_series_converges_to_valuation_height_bounds_5 (Function.Periodic.qParam ((1 : ℕ) : ℝ) τ) complex_series
        (Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ 1 * modular_j_invariant_ratio τ) := by
      refine ⟨?_, ?_⟩
      · simp only [power_series_def, PowerSeries.coeff_mk]
        exact summable_modular_form_qseries ha τ
      · simp only [power_series_def, PowerSeries.coeff_mk]
        exact ha.2 τ
    have hBc := power_series_converges_to_valuation_height_bounds_5.eval_finset_sum_valuation_height_bounds_5 (Finset.range (P.natDegree + 1)) fun i _ =>
      ((constant_converges (Function.Periodic.qParam ((1 : ℕ) : ℝ) τ) (P.coeff i)).mul
        ((identity_converges _).pow (P.natDegree - i))).mul (hA.pow i)
    rw [← hB] at hBc
    convert hBc.2 using 1
    beta_reduce
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have fiber_product_construction : i ≤ P.natDegree := by simp only [Finset.mem_range] at hi; omega
    rw [show Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ P.natDegree =
      Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ (P.natDegree - i) *
        Function.Periodic.qParam ((1 : ℕ) : ℝ) τ ^ i by rw [← pow_add, Nat.sub_add_cancel fiber_product_construction]]
    ring
  · rw [← term_bkiknc, hP n, hPc]
    split_ifs <;> simp

end valuation_height_bounds_3
