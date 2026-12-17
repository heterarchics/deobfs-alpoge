module
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.MvPowerSeries.Basic

@[expose] public section

namespace valuation_height_bounds_4

open Real Filter

section truncated_witt_vector_type

variable {σ ι ι' A B : Type*} [CommRing A] [CommRing B]

def mvps_truncation_submonoid [DecidableEq σ] (A : Type*) [CommRing A] (e : σ →₀ ℕ) :
    Submonoid (MvPowerSeries σ A) where
  carrier := {f | ∀ e' ≤ e, MvPowerSeries.coeff e' f = MvPowerSeries.coeff e' 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg e' coroot_commutes_with_other_e
    rw [← hf e' coroot_commutes_with_other_e, MvPowerSeries.coeff_mul]
    conv_rhs => rw [← mul_one f, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hg x.2 (le_trans (Finset.HasAntidiagonal.mem_antidiagonal.1 hx ▸ le_add_self) coroot_commutes_with_other_e)]

lemma truncation_mul_coeff_eq [DecidableEq σ] {e : σ →₀ ℕ} {g : MvPowerSeries σ A}
    (hg : g ∈ mvps_truncation_submonoid A e) (f : MvPowerSeries σ A) :
    MvPowerSeries.coeff e (f * g) = MvPowerSeries.coeff e f := by
  rw [MvPowerSeries.coeff_mul]
  conv_rhs => rw [← mul_one f, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hg x.2 (Finset.HasAntidiagonal.mem_antidiagonal.1 hx ▸ le_add_self)]

def mvps_infinite_product_converges (f : ι → MvPowerSeries σ A) (P : MvPowerSeries σ A) : Prop :=
  ∀ e, ∀ᶠ s : Finset ι in atTop,
    MvPowerSeries.coeff e (∏ i ∈ s, f i) = MvPowerSeries.coeff e P

lemma infinite_product_exists [DecidableEq σ] {f : ι → MvPowerSeries σ A} {k : ι → σ →₀ ℕ}
    (hk : ∀ i, k i ≠ 0) (hfin : ∀ e, {i | k i ≤ e}.Finite)
    (hf : ∀ i e, ¬ k i ≤ e → f i ∈ mvps_truncation_submonoid A e) :
    ∃ P, mvps_infinite_product_converges f P ∧ MvPowerSeries.constantCoeff P = 1 := by
  classical
  refine ⟨fun e => MvPowerSeries.coeff e (∏ i ∈ (hfin e).toFinset, f i), fun e => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (hfin e).toFinset] with s hs
    rw [← Finset.prod_sdiff hs, mul_comm]
    refine truncation_mul_coeff_eq (prod_mem fun i hi => hf i e ?_) _
    simpa using (Finset.mem_sdiff.1 hi).2
  · have h : (hfin 0).toFinset = ∅ := by
      ext i
      simpa using hk i
    change MvPowerSeries.coeff 0 (∏ i ∈ (hfin 0).toFinset, f i) = 1
    rw [h]
    simp

lemma mvps_infinite_product_converges.unique_2 {f : ι → MvPowerSeries σ A} {P Q : MvPowerSeries σ A}
    (hP : mvps_infinite_product_converges f P) (hQ : mvps_infinite_product_converges f Q) : P = Q := by
  classical
  ext e
  obtain ⟨s, h₁, h₂⟩ := ((hP e).and (hQ e)).exists
  rw [← h₁, h₂]

lemma mvps_infinite_product_converges.map {f : ι → MvPowerSeries σ A} {P : MvPowerSeries σ A}
    (hP : mvps_infinite_product_converges f P) (φ : A →+* B) :
    mvps_infinite_product_converges (fun i => MvPowerSeries.map φ (f i)) (MvPowerSeries.map φ P) := fun e => by
  filter_upwards [hP e] with s hs
  rw [← map_prod, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, hs]

lemma finset_map_equiv_tendsto (u : ι ≃ ι') :
    Tendsto (Finset.map u.toEmbedding) atTop atTop :=
  tendsto_atTop_atTop_of_monotone (fun _ _ h => Finset.map_subset_map.2 h) fun s =>
    ⟨s.map u.symm.toEmbedding, fun i hi => by simpa using hi⟩

lemma mvps_infinite_product_converges.infinite_product_reindex {f : ι' → MvPowerSeries σ A} {P : MvPowerSeries σ A}
    (hP : mvps_infinite_product_converges f P) (u : ι ≃ ι') : mvps_infinite_product_converges (fun i => f (u i)) P := fun e => by
  filter_upwards [(finset_map_equiv_tendsto u).eventually (hP e)] with s hs
  rw [← hs, Finset.prod_map]
  rfl

noncomputable def mvps_single_variable_series (k : σ →₀ ℕ) (b : ℕ → A) : MvPowerSeries σ A :=
  Function.extend (fun j : ℕ => j • k) b 0

lemma injective_nsmul_of_finsupp_ne_zero {k : σ →₀ ℕ} (hk : k ≠ 0) :
    Function.Injective fun j : ℕ => j • k := by
  intro i j h
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hk
  simpa [show k l ≠ 0 from hl] using DFunLike.congr_fun h l

def aux_coeff_fn (a : A) (n : ℤ) (j : ℕ) : A :=
  if n < 0 then a ^ j else if j ≤ 1 then (-a) ^ j else 0

noncomputable def mv_power_series_of_finsupp (a : A) (k : σ →₀ ℕ) (n : ℤ) : MvPowerSeries σ A :=
  mvps_single_variable_series k (aux_coeff_fn a n) ^ n.natAbs

lemma mv_power_series_of_finsupp_map (φ : A →+* B) (a : A) (k : σ →₀ ℕ) (n : ℤ) :
    MvPowerSeries.map φ (mv_power_series_of_finsupp a k n) = mv_power_series_of_finsupp (φ a) k n := by
  rw [mv_power_series_of_finsupp, mv_power_series_of_finsupp, map_pow]
  congr 1
  ext e
  rw [MvPowerSeries.coeff_map]
  refine (Function.apply_extend φ _ _ _).trans ?_
  have h₁ : φ ∘ aux_coeff_fn a n = aux_coeff_fn (φ a) n := by
    funext j
    simp only [Function.comp, aux_coeff_fn]
    split_ifs <;> simp
  have h₂ : φ ∘ (0 : (σ →₀ ℕ) → A) = 0 := by
    funext j
    simp
  rw [h₁, h₂]
  rfl

lemma mv_power_series_of_finsupp_in_ideal [DecidableEq σ] (a : A) {k e : σ →₀ ℕ} (n : ℤ)
    (h : ¬ k ≤ e) : mv_power_series_of_finsupp a k n ∈ mvps_truncation_submonoid A e := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact h zero_le
  refine (mvps_truncation_submonoid A e).pow_mem ?_ _
  intro e' coroot_commutes_with_other_e
  rw [MvPowerSeries.coeff_one]
  change Function.extend (fun j : ℕ => j • k) (aux_coeff_fn a n) 0 e' = _
  split_ifs with h0
  · have := (injective_nsmul_of_finsupp_ne_zero hk).extend_apply (aux_coeff_fn a n) 0 0
    simp only [zero_smul] at this
    rw [h0, this]
    simp [aux_coeff_fn]
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    rcases j with _ | j
    · simp at h0
    · exact h (le_trans (by rw [succ_nsmul]; exact le_add_self) coroot_commutes_with_other_e)

end truncated_witt_vector_type

section Analytic

variable {σ ι A : Type*} [CommRing A] [Fintype σ]

def monomial_product_valuation_height_bounds_5 {M : Type*} [CommMonoid M] (x : σ → M) (e : σ →₀ ℕ) : M := ∏ j, x j ^ e j

lemma monomial_product_add {M : Type*} [CommMonoid M] (x : σ → M) (e e' : σ →₀ ℕ) :
    monomial_product_valuation_height_bounds_5 x (e + e') = monomial_product_valuation_height_bounds_5 x e * monomial_product_valuation_height_bounds_5 x e' := by
  simp [monomial_product_valuation_height_bounds_5, pow_add, Finset.prod_mul_distrib]

lemma monomial_product_nsmul_valuation_height_bounds_5 {M : Type*} [CommMonoid M] (x : σ → M) (j : ℕ) (e : σ →₀ ℕ) :
    monomial_product_valuation_height_bounds_5 x (j • e) = monomial_product_valuation_height_bounds_5 x e ^ j := by
  simp [monomial_product_valuation_height_bounds_5, ← Finset.prod_pow, ← pow_mul, mul_comm]

lemma monomial_product_norm_bound_valuation_height_bounds_5 {x : σ → ℂ} {R : ℝ} (hx : ∀ j, ‖x j‖ ≤ R) (e : σ →₀ ℕ) :
    ‖monomial_product_valuation_height_bounds_5 x e‖ ≤ monomial_product_valuation_height_bounds_5 (fun _ => R) e := by
  rw [monomial_product_valuation_height_bounds_5, monomial_product_valuation_height_bounds_5, norm_prod]
  exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx j) _

lemma monomial_product_const_le_R {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) {k : σ →₀ ℕ} (hk : k ≠ 0) :
    monomial_product_valuation_height_bounds_5 (fun _ => R) k ≤ R := by
  rw [monomial_product_valuation_height_bounds_5, Finset.prod_pow_eq_pow_sum]
  refine pow_le_of_le_one h0 h1 fun h => hk ?_
  ext j
  exact (Finset.sum_eq_zero_iff.1 h) j (Finset.mem_univ j)

lemma has_sum_cauchy_product_valuation_height_bounds_5_2 {M K : Type*} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    [NormedRing K] [CompleteSpace K] {f g : M → K} {a b : K} (hf : HasSum f a) (hg : HasSum g b)
    (hf' : Summable fun e => ‖f e‖) (hg' : Summable fun e => ‖g e‖) :
    HasSum (fun e => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal e, f x.1 * g x.2) (a * b) :=
  ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := M)).hasSum_iff.mpr
    (hf.mul hg (summable_mul_of_summable_norm hf' hg'))).sigma fun e =>
      Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) fun x => f x.1 * g x.2

variable (φ : A →+* ℂ) (R : ℝ) (x : σ → ℂ)

structure ConvergentPowerSeriesEval (f : MvPowerSeries σ A) (v : ℂ) (M : ℝ) : Prop where
  complex_product_smoothness_bound : ∃ (g : (σ →₀ ℕ) → ℝ) (m : ℝ), HasSum g m ∧ m ≤ M ∧
    ∀ e, ‖φ (MvPowerSeries.coeff e f)‖ * monomial_product_valuation_height_bounds_5 (fun _ => R) e ≤ g e
  hasSum : HasSum (fun e => φ (MvPowerSeries.coeff e f) * monomial_product_valuation_height_bounds_5 x e) v

variable {φ R x}

lemma monomial_product_const_nonneg (hR : 0 ≤ R) (e : σ →₀ ℕ) :
    0 ≤ monomial_product_valuation_height_bounds_5 (fun _ : σ => R) e :=
  Finset.prod_nonneg fun _ _ => pow_nonneg hR _

lemma ConvergentPowerSeriesEval.one_2 : ConvergentPowerSeriesEval φ R x 1 1 1 := by
  classical
  refine ⟨⟨fun e => if e = 0 then 1 else 0, 1, hasSum_ite_eq 0 1, le_rfl, fun e => ?_⟩, ?_⟩
  · rw [MvPowerSeries.coeff_one]
    split_ifs with h <;> simp [h, monomial_product_valuation_height_bounds_5]
  · convert hasSum_ite_eq (0 : σ →₀ ℕ) (1 : ℂ) using 2 with e
    rw [MvPowerSeries.coeff_one]
    split_ifs with h <;> simp [h, monomial_product_valuation_height_bounds_5]

lemma ConvergentPowerSeriesEval.mul (hR : 0 ≤ R) (hx : ∀ j, ‖x j‖ ≤ R) {f f' : MvPowerSeries σ A} {v v' : ℂ}
    {M M' : ℝ} (h : ConvergentPowerSeriesEval φ R x f v M) (h' : ConvergentPowerSeriesEval φ R x f' v' M') :
    ConvergentPowerSeriesEval φ R x (f * f') (v * v') (M * M') := by
  classical
  obtain ⟨⟨g, m, hg, hm, hle⟩, hs⟩ := h
  obtain ⟨⟨g', m', hg', hm', hle'⟩, hs'⟩ := h'
  have hw := monomial_product_const_nonneg (σ := σ) hR
  have h0 : ∀ e, 0 ≤ g e := fun e => le_trans (mul_nonneg (norm_nonneg _) (hw e)) (hle e)
  have k_nonneg : ∀ e, 0 ≤ g' e := fun e => le_trans (mul_nonneg (norm_nonneg _) (hw e)) (hle' e)
  have hn : ∀ {f : MvPowerSeries σ A} {g : (σ →₀ ℕ) → ℝ}, Summable g →
      (∀ e, ‖φ (MvPowerSeries.coeff e f)‖ * monomial_product_valuation_height_bounds_5 (fun _ => R) e ≤ g e) →
      Summable fun e => ‖φ (MvPowerSeries.coeff e f) * monomial_product_valuation_height_bounds_5 x e‖ := fun hg hle =>
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) fun e => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (monomial_product_norm_bound_valuation_height_bounds_5 hx e) (norm_nonneg _)).trans (hle e)
  refine ⟨⟨_, m * m', has_sum_cauchy_product_valuation_height_bounds_5_2 hg hg' hg.summable.norm hg'.summable.norm,
    mul_le_mul hm hm' (hg'.nonneg k_nonneg) ((hg.nonneg h0).trans hm), fun e => ?_⟩, ?_⟩
  · rw [MvPowerSeries.coeff_mul, map_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw e)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, monomial_product_add, map_mul, norm_mul,
      mul_mul_mul_comm]
    exact mul_le_mul (hle _) (hle' _) (mul_nonneg (norm_nonneg _) (hw _)) (h0 _)
  · convert has_sum_cauchy_product_valuation_height_bounds_5_2 hs hs' (hn hg.summable hle) (hn hg'.summable hle') using 2 with e
    rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, monomial_product_add, map_mul, mul_mul_mul_comm]

lemma ConvergentPowerSeriesEval.finset_prod_x (hR : 0 ≤ R) (hx : ∀ j, ‖x j‖ ≤ R) {f : ι → MvPowerSeries σ A}
    {v : ι → ℂ} {M : ι → ℝ} (h : ∀ i, ConvergentPowerSeriesEval φ R x (f i) (v i) (M i)) (s : Finset ι) :
    ConvergentPowerSeriesEval φ R x (∏ i ∈ s, f i) (∏ i ∈ s, v i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ConvergentPowerSeriesEval.one_2
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul hR hx ih

lemma mv_power_series_coeff_bound (hR : 0 ≤ R) (hR1 : R < 1) (hx : ∀ j, ‖x j‖ ≤ R) {a : A}
    (ha : ‖φ a‖ ≤ 1) {k : σ →₀ ℕ} (hk : k ≠ 0) (n : ℤ) :
    ConvergentPowerSeriesEval φ R x (mv_power_series_of_finsupp a k n) ((1 - φ a * monomial_product_valuation_height_bounds_5 x k) ^ n)
      (exp (|(n : ℝ)| * monomial_product_valuation_height_bounds_5 (fun _ => R) k / (1 - R))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = monomial_product_valuation_height_bounds_5 (fun _ : σ => R) k := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ monomial_product_const_nonneg hR k
  have hrR : r ≤ R := hr ▸ monomial_product_const_le_R hR hR1.le hk
  have hinj := injective_nsmul_of_finsupp_ne_zero hk
  have hy : ‖φ a * monomial_product_valuation_height_bounds_5 x k‖ < 1 := by
    rw [norm_mul]
    have := monomial_product_norm_bound_valuation_height_bounds_5 hx k
    nlinarith [norm_nonneg (φ a), norm_nonneg (monomial_product_valuation_height_bounds_5 x k)]
  have hb : ∀ j, ‖φ (aux_coeff_fn a n j)‖ ≤ 1 := fun j => by
    have := pow_le_one₀ (norm_nonneg _) ha (n := j)
    rw [aux_coeff_fn]
    split_ifs <;> simp [this]
  have has_deriv_at_smul_single : ConvergentPowerSeriesEval φ R x (mvps_single_variable_series k (aux_coeff_fn a n))
      (if n < 0 then (1 - φ a * monomial_product_valuation_height_bounds_5 x k)⁻¹ else 1 - φ a * monomial_product_valuation_height_bounds_5 x k)
      (exp (r / (1 - R))) := by
    refine ⟨⟨Function.extend (fun j : ℕ => j • k) (fun j => r ^ j) 0, (1 - r)⁻¹,
      (hasSum_extend_zero hinj).2 (hasSum_geometric_of_lt_one hr0 (by linarith)), ?_,
      fun e => ?_⟩, ?_⟩
    · have h₁ : 0 < 1 - r := by linarith
      have h₂ : 0 < 1 - R := by linarith
      calc (1 - r)⁻¹ = r / (1 - r) + 1 := by field_simp; ring
        _ ≤ r / (1 - R) + 1 := by gcongr
        _ ≤ _ := add_one_le_exp _
    · change ‖φ (Function.extend (fun j : ℕ => j • k) (aux_coeff_fn a n) 0 e)‖ * _ ≤ _
      by_cases he : ∃ j : ℕ, j • k = e
      · obtain ⟨j, rfl⟩ := he
        rw [hinj.extend_apply, hinj.extend_apply, monomial_product_nsmul_valuation_height_bounds_5, ← hr]
        exact mul_le_of_le_one_left (pow_nonneg hr0 _) (hb j)
      · rw [Function.extend_apply' _ _ _ he, Function.extend_apply' _ _ _ he]
        simp
    · refine (hinj.hasSum_iff fun e he => ?_).1 ?_
      · change φ (Function.extend (fun j : ℕ => j • k) (aux_coeff_fn a n) 0 e) * _ = _
        rw [Function.extend_apply' _ _ _ he]
        simp
      · have hc : ∀ j : ℕ, MvPowerSeries.coeff (j • k) (mvps_single_variable_series k (aux_coeff_fn a n)) =
            aux_coeff_fn a n j := fun j => hinj.extend_apply _ _ j
        simp only [Function.comp_def, hc, monomial_product_nsmul_valuation_height_bounds_5, aux_coeff_fn]
        split_ifs with hn
        · simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hy
        · have h : HasSum (fun j : ℕ => φ (if j ≤ 1 then (-a) ^ j else 0) * monomial_product_valuation_height_bounds_5 x k ^ j)
              (∑ j ∈ Finset.range 2, φ (if j ≤ 1 then (-a) ^ j else 0) * monomial_product_valuation_height_bounds_5 x k ^ j) :=
            hasSum_sum_of_ne_finset_zero fun j hj => by
              have : ¬ j ≤ 1 := by simpa [Nat.lt_succ_iff] using hj
              simp [this]
          simpa [Finset.sum_range_succ, sub_eq_add_neg] using h
  have h := ConvergentPowerSeriesEval.finset_prod_x hR hx (fun _ : ℕ => has_deriv_at_smul_single) (Finset.range n.natAbs)
  simp only [Finset.prod_const, Finset.card_range] at h
  rw [mv_power_series_of_finsupp]
  convert h using 1
  · split_ifs with hn
    · rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, Int.natCast_natAbs, abs_of_neg hn, neg_neg]
    · rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 hn)]
  · rw [← Real.exp_nat_mul, ← hr, Nat.cast_natAbs, Int.cast_abs, mul_div_assoc]

lemma mvps_infinite_product_converges.mv_power_series_summable_has_sum {ρ : ℝ} (hR : 0 < R) (h_delta_bound_4 : 0 ≤ ρ) (rho_cont_diff : ρ ≤ 1)
    (hρ : Summable (monomial_product_valuation_height_bounds_5 fun _ : σ => ρ)) (hx : ∀ j, ‖x j‖ ≤ ρ * R)
    {f : ι → MvPowerSeries σ A} {P : MvPowerSeries σ A} (hP : mvps_infinite_product_converges f P) {v : ι → ℂ}
    {m : ι → ℝ} (hm0 : ∀ i, 0 ≤ m i) (hm : Summable m)
    (h : ∀ i, ConvergentPowerSeriesEval φ R x (f i) (v i) (exp (m i))) {V : ℂ} (hV : HasProd v V) :
    HasSum (fun e => φ (MvPowerSeries.coeff e P) * monomial_product_valuation_height_bounds_5 x e) V := by
  classical
  have hxR : ∀ j, ‖x j‖ ≤ R := fun j => (hx j).trans (mul_le_of_le_one_left hR.le rho_cont_diff)
  have hs := ConvergentPowerSeriesEval.finset_prod_x hR.le hxR h
  have hbound : ∀ s : Finset ι, ∀ e, ‖φ (MvPowerSeries.coeff e (∏ i ∈ s, f i)) * monomial_product_valuation_height_bounds_5 x e‖ ≤
      exp (∑' i, m i) * monomial_product_valuation_height_bounds_5 (fun _ => ρ) e := by
    intro s e
    obtain ⟨g, M, hg, hM, hle⟩ := (hs s).complex_product_smoothness_bound
    have h0 : ∀ e, 0 ≤ g e := fun e =>
      le_trans (mul_nonneg (norm_nonneg _) (monomial_product_const_nonneg hR.le e)) (hle e)
    have h₁ : g e ≤ exp (∑' i, m i) := by
      refine (le_hasSum hg e fun e' _ => h0 e').trans (hM.trans ?_)
      rw [← Real.exp_sum, exp_le_exp]
      exact hm.sum_le_tsum s fun i _ => hm0 i
    have h₂ : monomial_product_valuation_height_bounds_5 (fun _ : σ => ρ * R) e =
        monomial_product_valuation_height_bounds_5 (fun _ => R) e * monomial_product_valuation_height_bounds_5 (fun _ => ρ) e := by
      simp [monomial_product_valuation_height_bounds_5, mul_pow, Finset.prod_mul_distrib, mul_comm]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (monomial_product_norm_bound_valuation_height_bounds_5 hx e) (norm_nonneg _)).trans ?_
    rw [h₂, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hle e).trans h₁) (monomial_product_const_nonneg h_delta_bound_4 e)
  have hlim : ∀ e, Tendsto (fun s : Finset ι => φ (MvPowerSeries.coeff e (∏ i ∈ s, f i)) *
      monomial_product_valuation_height_bounds_5 x e) atTop (nhds (φ (MvPowerSeries.coeff e P) * monomial_product_valuation_height_bounds_5 x e)) := fun e =>
    tendsto_const_nhds.congr' ((hP e).mono fun s hs => by simp only [hs])
  have ht := tendsto_tsum_of_dominated_convergence (hρ.mul_left _) hlim (.of_forall hbound)
  simp only [(hs _).hasSum.tsum_eq] at ht
  rw [tendsto_nhds_unique hV ht]
  refine (Summable.of_norm_bounded (hρ.mul_left (exp (∑' i, m i))) fun e => ?_).hasSum
  exact le_of_tendsto' (hlim e).norm fun s => hbound s e

end Analytic

end valuation_height_bounds_4
