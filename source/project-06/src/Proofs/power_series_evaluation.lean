module

public import Proofs.eisenstein_series_power
public import Proofs.eisenstein_difference_series
public import Proofs.eisenstein_theta_modular

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

section Sums

variable {R : Type*} [CommRing R] {φ : R →+* ℂ} {x y v w : ℂ} {S T : MvPowerSeries (Fin 2) R}

private def mv_power_series_has_sum (φ : R →+* ℂ) (x y : ℂ) (S : MvPowerSeries (Fin 2) R) (v : ℂ) : Prop :=
  HasSum (fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e S) * x ^ e 0 * y ^ e 1) v

private lemma has_sum_cauchy_product_valuation_height_bounds_5_3 {K : Type*} [RCLike K] {f g : (Fin 2 →₀ ℕ) → K} {a b : K}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun e => ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) (a * b) := by
  have hf' : Summable fun e => ‖f e‖ := summable_norm_iff.mpr hf.summable
  have hg' : Summable fun e => ‖g e‖ := summable_norm_iff.mpr hg.summable
  have h : Summable fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => f z.1 * g z.2 :=
    summable_mul_of_summable_norm hf' hg'
  have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := Fin 2 →₀ ℕ)).hasSum_iff.mpr
    (HasSum.mul hf hg h)
  exact h1.sigma fun e =>
    Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) (fun z => f z.1 * g z.2)

private lemma mv_power_series_has_sum.eval_monomial_valuation_height_bounds_5 (d : Fin 2 →₀ ℕ) (r : R) :
    mv_power_series_has_sum φ x y (MvPowerSeries.monomial d r) (φ r * x ^ d 0 * y ^ d 1) := by
  have h := hasSum_single (f := fun e : Fin 2 →₀ ℕ =>
    φ (MvPowerSeries.coeff e (MvPowerSeries.monomial d r)) * x ^ e 0 * y ^ e 1) d
    (fun e he => by simp [MvPowerSeries.coeff_monomial_ne he])
  simpa [mv_power_series_has_sum] using h

private lemma mv_power_series_has_sum.const (r : R) : mv_power_series_has_sum φ x y (MvPowerSeries.C r) (φ r) := by
  simpa using mv_power_series_has_sum.eval_monomial_valuation_height_bounds_5 (φ := φ) (x := x) (y := y) 0 r

private lemma mv_power_series_has_sum.one_2 : mv_power_series_has_sum φ x y 1 1 := by
  simpa using mv_power_series_has_sum.const (φ := φ) (x := x) (y := y) 1

private lemma mv_power_series_has_sum.eval_X_zero : mv_power_series_has_sum φ x y (MvPowerSeries.X 0) x := by
  simpa [← MvPowerSeries.X_def] using
    mv_power_series_has_sum.eval_monomial_valuation_height_bounds_5 (φ := φ) (x := x) (y := y) (Finsupp.single 0 1) 1

private lemma mv_power_series_has_sum.eval_X_one : mv_power_series_has_sum φ x y (MvPowerSeries.X 1) y := by
  simpa [← MvPowerSeries.X_def] using
    mv_power_series_has_sum.eval_monomial_valuation_height_bounds_5 (φ := φ) (x := x) (y := y) (Finsupp.single 1 1) 1

private lemma mv_power_series_has_sum.sub_2 (hS : mv_power_series_has_sum φ x y S v) (hT : mv_power_series_has_sum φ x y T w) :
    mv_power_series_has_sum φ x y (S - T) (v - w) := by
  simpa [mv_power_series_has_sum, sub_mul] using HasSum.sub hS hT

private lemma mv_power_series_has_sum.eval_finset_sum_valuation_height_bounds_5 {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, mv_power_series_has_sum φ x y (S i) (v i)) : mv_power_series_has_sum φ x y (∑ i ∈ s, S i) (∑ i ∈ s, v i) := by
  simpa [mv_power_series_has_sum, Finset.sum_mul] using hasSum_sum h

private lemma mv_power_series_has_sum.mul (hS : mv_power_series_has_sum φ x y S v) (hT : mv_power_series_has_sum φ x y T w) :
    mv_power_series_has_sum φ x y (S * T) (v * w) := by
  convert has_sum_cauchy_product_valuation_height_bounds_5_3 hS hT using 1
  unfold mv_power_series_has_sum
  congr! 2 with e
  rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  rw [← hz, map_mul]
  simp only [Finsupp.add_apply]
  ring

private lemma mv_power_series_has_sum.pow (hS : mv_power_series_has_sum φ x y S v) (n : ℕ) : mv_power_series_has_sum φ x y (S ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using mv_power_series_has_sum.one_2
  | succ n ih => simpa only [pow_succ] using ih.mul hS

private lemma mv_power_series_has_sum.finset_prod_x {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, mv_power_series_has_sum φ x y (S i) (v i)) : mv_power_series_has_sum φ x y (∏ i ∈ s, S i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mv_power_series_has_sum.one_2
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma mv_power_series_has_sum.eval_int_cast {S : MvPowerSeries (Fin 2) ℤ}
    (h : mv_power_series_has_sum (Int.castRingHom ℂ) x y S v) :
    mv_power_series_has_sum φ x y (MvPowerSeries.map (Int.castRingHom R) S) v := by
  simpa [mv_power_series_has_sum] using h

private noncomputable def sparse_power_series {ι : Type*} (g : ι → (Fin 2 →₀ ℕ)) (a : ι → R) :
    MvPowerSeries (Fin 2) R :=
  Function.extend g a 0

private lemma mv_power_series_has_sum.eval_sparse_power_series {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    {a : ι → R} (h : HasSum (fun i => φ (a i) * x ^ g i 0 * y ^ g i 1) v) :
    mv_power_series_has_sum φ x y (sparse_power_series g a) v := by
  refine (hg.hasSum_iff fun e he => ?_).mp ?_
  · have h0 : MvPowerSeries.coeff e (sparse_power_series g a) = 0 :=
      Function.extend_apply' _ _ _ fun h' => he h'
    simp [h0]
  · convert h using 2 with i
    have h0 : MvPowerSeries.coeff (g i) (sparse_power_series g a) = a i := hg.extend_apply _ _ _
    simp [h0]

private lemma map_sparse_power_series {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    (a : ι → R) (σ : R →+* R) :
    MvPowerSeries.map σ (sparse_power_series g a) = sparse_power_series g fun i => σ (a i) := by
  ext e
  rw [MvPowerSeries.coeff_map]
  by_cases he : ∃ i, g i = e
  · obtain ⟨i, rfl⟩ := he
    exact (congrArg σ (hg.extend_apply _ _ _)).trans
      (hg.extend_apply (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) i).symm
  · exact ((congrArg σ (Function.extend_apply' _ _ _ he)).trans (map_zero σ)).trans
      (Function.extend_apply' (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) _ he).symm

private lemma summable_convolution_bound {f g : (Fin 2 →₀ ℕ) → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) {M : ℝ} (hM : M ≤ 1 / 2) (hS : HasSum f M)
    (hrec : ∀ e, g e ≤ (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) : Summable g := by
  classical
  have height_product_bound_height_invariance_and_dependence : ∀ d : Fin 2 →₀ ℕ, ∑ e ∈ Finset.Iic d, g e ≤ 2 := by
    intro d
    obtain ⟨g', hg'⟩ : ∃ g' : (Fin 2 →₀ ℕ) → ℝ, ∀ e, g' e = if e ≤ d then g e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hg0 : ∀ e, 0 ≤ g' e := fun e => by
      rw [hg']
      split_ifs
      exacts [hg e, le_rfl]
    have hs : HasSum g' (∑ e ∈ Finset.Iic d, g' e) :=
      hasSum_sum_of_ne_finset_zero fun e he => by simp [hg', Finset.mem_Iic.not.mp he]
    rw [Finset.sum_congr rfl fun e he => show g' e = g e by simp [hg', Finset.mem_Iic.mp he]] at hs
    have hc := sum_le_hasSum (Finset.Iic d) (fun e _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hf z.1) (hg0 z.2)) (has_sum_cauchy_product_valuation_height_bounds_5_3 hS hs)
    have hc' : ∑ e ∈ Finset.Iic d, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2 ≤
        M * ∑ e ∈ Finset.Iic d, g e := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun e he =>
        Finset.sum_congr rfl fun z hz => ?_) hc
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      have hz2 : z.2 ≤ d := le_trans (hz ▸ le_add_self) (Finset.mem_Iic.mp he)
      simp [hg', hz2]
    have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.Iic d) => hrec e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
    simp only [Finset.mem_Iic, zero_le, ite_true] at h2
    have h3 : 0 ≤ ∑ e ∈ Finset.Iic d, g e := Finset.sum_nonneg fun e _ => hg e
    nlinarith
  refine summable_of_sum_le hg (c := 2) fun s => ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    fun e _ _ => hg e) (height_product_bound_height_invariance_and_dependence (s.sup id))
  exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) he)

private lemma summable_coeff_T_of_bound (hST : S * T = 1) {M : ℝ} (hM : M ≤ 1 / 2)
    (hS : HasSum (fun e : Fin 2 →₀ ℕ =>
      ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖) M) :
    Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  classical
  have hT : T = 1 + (1 - S) * T := by rw [sub_mul, hST]; ring
  refine Summable.of_norm (summable_convolution_bound (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hM hS fun e => ?_)
  have he : φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 = (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e,
        (φ (MvPowerSeries.coeff z.1 (1 - S)) * x ^ z.1 0 * y ^ z.1 1) *
          (φ (MvPowerSeries.coeff z.2 T) * x ^ z.2 0 * y ^ z.2 1) := by
    conv_lhs => rw [hT, map_add, map_add, add_mul, add_mul, MvPowerSeries.coeff_mul, map_sum,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · rw [MvPowerSeries.coeff_one]
      split_ifs with h0 <;> simp [h0]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [← hz, map_mul]
      simp only [Finsupp.add_apply]
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (le_of_eq ?_)))
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun z _ => norm_mul _ _

private lemma summable_coeff_T_near_origin (hST : S * T = 1) (h1 : MvPowerSeries.constantCoeff S = 1)
    {z : ℂ} (hz : z ≠ 0) (hS : mv_power_series_has_sum φ z z S v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw := (summable_norm_iff.mpr (mv_power_series_has_sum.one_2.sub_2 hS).summable).hasSum
  set M := ∑' e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  set ε : ℝ := 1 / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  refine ⟨ε * ‖z‖, by positivity, fun x y hx hy => ?_⟩
  have hle : ∀ e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖ ≤
      ε * ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖ := by
    intro e
    by_cases he : e = 0
    · simp [he, h1]
    have hn : e 0 + e 1 ≠ 0 := fun h => he (by
      ext i
      fin_cases i <;> simp <;> omega)
    have house_pow_le_pow_house : ε ^ (e 0 + e 1) ≤ ε := pow_le_of_le_one hε0.le epsilon_minus_one_mem hn
    simp only [norm_mul, norm_pow]
    calc _ ≤ ‖φ (MvPowerSeries.coeff e (1 - S))‖ * (ε * ‖z‖) ^ e 0 * (ε * ‖z‖) ^ e 1 := by gcongr
      _ = ε ^ (e 0 + e 1) * (‖φ (MvPowerSeries.coeff e (1 - S))‖ * ‖z‖ ^ e 0 * ‖z‖ ^ e 1) := by
        ring
      _ ≤ _ := by gcongr
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hw.mul_left ε).summable
  refine summable_coeff_T_of_bound hST ?_ hs.hasSum
  refine (hasSum_le hle hs.hasSum (hw.mul_left ε)).trans ?_
  rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Sums

private lemma qparam_one_pow_p (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qparam_tends_to_zero {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → ‖qParam 1 (τ : ℂ)‖ ≤ δ := by
  refine ⟨-Real.log δ / (2 * π), fun τ hτ => ?_⟩
  rw [norm_qParam, ← Real.exp_log hδ, Real.exp_le_exp, div_one]
  rw [div_lt_iff₀ (by positivity)] at hτ
  simp only [UpperHalfPlane.coe_im]
  linarith

private lemma exists_bounding_series_for_qparam_diff (p : ℕ) [Fact p.Prime] :
    ∃ (B : ℕ → MvPowerSeries (Fin 2) ℤ) (Y : ℝ), ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modular_j_invariant_ratio τ₁ ≠ modular_j_invariant_ratio τ₂ → ∀ a, p ∣ a → mv_power_series_has_sum (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
        ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂))) := by
  obtain ⟨u, hu1, hu⟩ := exists_eisenstein_difference_identity
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinv : u * MvPowerSeries.invOfUnit u 1 = 1 := MvPowerSeries.mul_invOfUnit u 1 hu1
  obtain ⟨v₀, hv₀, -⟩ := hu I I
  obtain ⟨δ, hδ, hsum⟩ := summable_coeff_T_near_origin (φ := Int.castRingHom ℂ) hinv hu1
    (Complex.exp_ne_zero _) hv₀
  obtain ⟨Y, hY⟩ := qparam_tends_to_zero hδ
  refine ⟨fun a => (∑ i ∈ Finset.range (a / p),
      (MvPowerSeries.X 1 ^ p) ^ i * (MvPowerSeries.X 0 ^ p) ^ (a / p - 1 - i)) *
    sparse_power_series (fun e : Fin 2 →₀ ℕ => p • e)
      (fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1)), Y,
    fun τ₁ τ₂ h₁ h₂ hj a ha => ?_⟩
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨v, boolean_component_weight, index_bound⟩ := hu τ₁ τ₂
  obtain ⟨w, hw⟩ := hsum _ _ (hY τ₁ h₁) (hY τ₂ h₂)
  have hvw : v * w = 1 := by
    have h := mv_power_series_has_sum.mul (φ := Int.castRingHom ℂ) boolean_component_weight hw
    rw [hinv] at h
    exact HasSum.unique h mv_power_series_has_sum.one_2
  rw [qparam_one_pow_p (p := p), qparam_one_pow_p (p := p)] at hw index_bound
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  generalize qParam p (τ₁ : ℂ) = x at *
  generalize qParam p (τ₂ : ℂ) = y at *
  have hW := mv_power_series_has_sum.eval_sparse_power_series (φ := Int.castRingHom ℂ) (x := x) (y := y) (v := w)
    (g := fun e : Fin 2 →₀ ℕ => p • e) (smul_right_injective _ hp)
    (a := fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1))
    (by simpa [pow_mul] using hw)
  have hG := mv_power_series_has_sum.eval_finset_sum_valuation_height_bounds_5 (φ := Int.castRingHom ℂ) (x := x) (y := y) (Finset.range k)
    fun i _ => ((mv_power_series_has_sum.eval_X_one.pow p).pow i).mul ((mv_power_series_has_sum.eval_X_zero.pow p).pow (k - 1 - i))
  simp only [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)]
  convert hG.mul hW using 1
  have kernel_nonzero : (x * y) ^ p * (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hT₁ hT₂)) (sub_ne_zero.mpr hj)
  rw [div_eq_iff kernel_nonzero, mul_pow, index_bound, pow_mul, pow_mul, ← geom_sum₂_mul]
  linear_combination
    -(∑ i ∈ Finset.range k, (y ^ p) ^ i * (x ^ p) ^ (k - 1 - i)) * (y ^ p - x ^ p) * hvw

private lemma good_coefficient_system.coefficient_nonneg (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ZMod p) : 0 ≤ cocycle_eval c ψ a b d := by
  obtain ⟨-, -, cubic_diophantine_bound_for_helper_fn⟩ := H
  obtain ⟨-, -, -, ideal_restriction_norm_bound, -, -, every_mv_polynomial_is_bounded, -⟩ := cubic_diophantine_bound_for_helper_fn ψ hψ
  unfold cocycle_eval
  rw [← Nat.cast_mul]
  rcases le_or_gt (a * d) m₀ with h | h
  · have h1 := (every_mv_polynomial_is_bounded (a * d) (matrix_entry_valuation_height_bounds_5 a b d) (Nat.mul_pos ha hd) h
      (by simp [matrix_entry_valuation_height_bounds_5, Matrix.det_fin_two])).1
    have h2 : 0 ≤ wt t.1 t.2 ψ (matrix_entry_valuation_height_bounds_5 a b d) (a * d : ℕ) := by
      unfold wt
      positivity
    have h3 : (0 : ℝ) ≤ c ψ (-((a * d : ℕ) : ℤ)) (matrix_entry_valuation_height_bounds_5 a b d) := le_trans (by positivity) h1
    exact_mod_cast h3
  · exact (ideal_restriction_norm_bound _ _ (by omega)).ge

private lemma good_coefficient_system.as_sum_2 (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) :
    quadratic_exponent_sum c ψ m₀ = ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * cocycle_eval c ψ a b d else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨-, -, cubic_diophantine_bound_for_helper_fn⟩ := H
  obtain ⟨-, -, -, ideal_restriction_norm_bound, -⟩ := cubic_diophantine_bound_for_helper_fn ψ hψ
  have h1 : ∀ a ∈ Finset.Icc 1 m₀, (∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * cocycle_eval c ψ a b d else 0) =
      if p ∣ a then 24 * c ψ (-(a : ℤ) ^ 2) 0 else 0 := by
    intro a ha
    rw [Finset.sum_eq_single_of_mem a ha fun d _ hd => by simp [hd.symm]]
    split_ifs with hpa
    · have h0 : matrix_entry_valuation_height_bounds_5 (a : ℤ) (0 : ZMod p) a = 0 := by
        have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
        ext i j
        fin_cases i <;> fin_cases j <;> simp [matrix_entry_valuation_height_bounds_5, this]
      simp [hpa, cocycle_eval, h0, sq]
    · simp [hpa]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, quadratic_exponent_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => a / p) (fun a ha _ => ?_)
    (fun a ha _ a' ha' _ h => ?_) (fun k hk transition_matrix_existence => ?_) (fun a ha _ => ?_)
  · obtain ⟨ha, k, rfl⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_Icc] at ha ⊢
    rw [Nat.mul_div_cancel_left k hp]
    refine ⟨Nat.pos_of_mul_pos_left ha.1, le_trans (Nat.le_mul_of_pos_left k hp) ha.2⟩
  · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2, h,
      Nat.mul_div_cancel' (Finset.mem_filter.mp ha').2]
  · rw [Finset.mem_Icc] at hk
    refine ⟨p * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp hk.1, ?_⟩,
      dvd_mul_right _ _⟩, transition_matrix_existence, Nat.mul_div_cancel_left k hp⟩
    by_contra hlt
    refine transition_matrix_existence ?_
    rw [ideal_restriction_norm_bound _ _ ?_, mul_zero]
    have h2 : (m₀ : ℤ) < (p * k : ℕ) := by exact_mod_cast not_le.mp hlt
    nlinarith [Int.natCast_nonneg m₀]
  · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

private lemma good_coefficient_system.kernel_conjugation_invariance (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {s : ZMod p} (hs : s ≠ 0) (a d : ℤ) (b : ZMod p) :
    cocycle_eval c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (b * s) d =
      cocycle_eval c ψ a b d := by
  obtain ⟨-, -, cubic_diophantine_bound_for_helper_fn⟩ := H
  obtain ⟨-, -, -, -, -, -, -, -, -, hconj⟩ := cubic_diophantine_bound_for_helper_fn ψ hψ
  have h1 : (!![1, 0; 0, s⁻¹] : mat2_zmod_p p) * !![1, 0; 0, s] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h2 : (!![1, 0; 0, s] : mat2_zmod_p p) * !![1, 0; 0, s⁻¹] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h := hconj ⟨_, _, h1, h2⟩ (-(a * d)) (matrix_entry_valuation_height_bounds_5 a b d)
  have h3 : (!![1, 0; 0, s⁻¹] : mat2_zmod_p p) * matrix_entry_valuation_height_bounds_5 a b d * !![1, 0; 0, s] = matrix_entry_valuation_height_bounds_5 a (b * s) d := by
    simp [matrix_entry_valuation_height_bounds_5, mul_comm (s⁻¹), hs]
  unfold cocycle_eval
  rw [← h, ← h3]
  rfl

private lemma good_coefficient_system.extended_map_conjugation_invariance (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    (card_le_pow_self k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) + ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)
      (Option.map (· * s) l) = (card_le_pow_self k c ψ + ext k ψ N₀) l := congrArg₂ (· + ·) (H.conjugation_invariance_of_weight hψ hs k l) (ext_invariance_under_diagonal_conjugation hs k l)

private lemma good_coefficient_system.conjugation_invariance_valuation_height_bounds_5_3 (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) :
    exponent_b k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀ = exponent_b k c ψ m₀ N₀ := by
  have det_bound_divisibility := hψ.conj hs
  have h1 : weighted_cocycle_sum k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ =
      weighted_cocycle_sum k c ψ m₀ := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (H.kernel_conjugation_invariance hψ hs a d b)
  have h2 : quadratic_exponent_sum c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = quadratic_exponent_sum c ψ m₀ := by
    rw [H.as_sum_2 det_bound_divisibility, H.as_sum_2 hψ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.mulRight₀_apply, H.kernel_conjugation_invariance hψ hs, mul_eq_zero, hs, or_false]
  have h3 := weight_invariant_under_index_scaling hs (H.extended_map_conjugation_invariance hψ hs k)
  rw [exponent_b, exponent_b, h1, h2, h3]

private noncomputable def product_bounding_series_def (B : ℕ → MvPowerSeries (Fin 2) ℤ) (c : cocycle_type p)
    (ψ : subgroup_type p) (m₀ : ℕ) : MvPowerSeries (Fin 2) ℤ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then B a ^ (24 * cocycle_eval c ψ a b d).toNat else 1

private lemma good_coefficient_system.product_bounding_conjugation_invariance (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {s : ZMod p} (hs : s ≠ 0) (B : ℕ → MvPowerSeries (Fin 2) ℤ) :
    product_bounding_series_def B c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = product_bounding_series_def B c ψ m₀ := by
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  rw [← Equiv.prod_comp (Equiv.mulRight₀ s hs)]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.mulRight₀_apply, H.kernel_conjugation_invariance hψ hs, mul_eq_zero, hs, or_false]

private lemma pow_sum_eq_prod_pow_valuation_height_bounds_5 {ι : Type*} (s : Finset ι) {J : ℂ} (left_kernel_of_one_minus_eps : J ≠ 0) (n : ι → ℤ) :
    J ^ (∑ i ∈ s, n i) = ∏ i ∈ s, J ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ left_kernel_of_one_minus_eps, ih]

private lemma good_coefficient_system.main_convergence_bound (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    {B : ℕ → MvPowerSeries (Fin 2) ℤ} {τ₁ τ₂ : ℍ} {J : ℂ} (left_kernel_of_one_minus_eps : J ≠ 0)
    (hB : ∀ a, p ∣ a → mv_power_series_has_sum (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
      ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) / J)) :
    mv_power_series_has_sum (teichmuller_ring p).subtype (qParam p τ₁) (qParam p τ₂)
      (eisenstein_product_def c ψ m₀ * MvPowerSeries.map (Int.castRingHom _) (product_bounding_series_def B c ψ m₀))
      (triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ ^ 24 / J ^ quadratic_exponent_sum c ψ m₀) := by
  rw [H.as_sum_2 hψ, triple_product_valuation_height_bounds_5, eisenstein_product_def, product_bounding_series_def]
  simp only [pow_sum_eq_prod_pow_valuation_height_bounds_5 _ left_kernel_of_one_minus_eps, map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  refine mv_power_series_has_sum.finset_prod_x _ fun a ha => mv_power_series_has_sum.finset_prod_x _ fun d hd => mv_power_series_has_sum.finset_prod_x _ fun b _ => ?_
  have h0 := H.coefficient_nonneg hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 b
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hn' : (24 * (n : ℤ)).toNat = n * 24 := by omega
  rw [hn, hn', zpow_natCast, ← pow_mul]
  split_ifs with h
  · obtain ⟨rfl, hpa, rfl⟩ := h
    have h1 : J ^ (24 * (n : ℤ)) = J ^ (n * 24) := by
      rw [← zpow_natCast]
      congr 1
      push_cast
      ring
    rw [one_mul, h1, ← div_pow, AddChar.map_zero_eq_one, one_mul]
    exact ((hB a hpa).pow _).eval_int_cast
  · have h1 : (teichmuller_ring p).subtype (std_add_char_instance p ^ b.val) = ZMod.stdAddChar b := by
      rw [map_pow]
      change ZMod.stdAddChar (1 : ZMod p) ^ b.val = _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [map_one, mul_one, zpow_zero, div_one, ← h1]
    exact ((mv_power_series_has_sum.eval_X_one.pow d).sub_2 ((mv_power_series_has_sum.const _).mul (mv_power_series_has_sum.eval_X_zero.pow a))).pow _

omit [Fact p.Prime] in
private lemma power_tower_rearrangement {T : ℂ} (hT : T ≠ 0) {A : ℕ} {α e o : ℤ}
    (h : 24 * α - o - p * e ≤ A) :
    T ^ (A - (24 * α - o - p * e)).toNat * T ^ (-o) =
      T ^ A * (T ^ (-α)) ^ 24 * (T ^ p) ^ e := by
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  congr 1
  push_cast
  ring

private lemma qparam_power_product_formula {A : ℕ} (hA : ∀ k, exponent_b k c ψ m₀ N₀ ≤ A) (τ₁ τ₂ : ℍ) :
    (qParam p τ₁ * qParam p τ₂) ^ A * main_formula c ψ m₀ N₀ τ₁ τ₂ =
      triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ ^ 24 /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂)) ^ quadratic_exponent_sum c ψ m₀ *
        ((p : ℂ) ^ (12 * card_le_pow_self 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
          qParam p τ₁ ^ (A - exponent_b 0 c ψ m₀ N₀).toNat *
          qParam p τ₂ ^ (A - exponent_b 1 c ψ m₀ N₀).toNat) *
        Complex.exp (24 * log_series_term c ψ τ₁ τ₂) *
        (qParam p τ₁ ^ (-weighted_level_sum (card_le_pow_self 0 c ψ + ext 0 ψ N₀)) * product_over_levels (card_le_pow_self 0 c ψ + ext 0 ψ N₀) τ₁ *
          (qParam p τ₂ ^ (-weighted_level_sum (card_le_pow_self 1 c ψ + ext 1 ψ N₀)) * product_over_levels (card_le_pow_self 1 c ψ + ext 1 ψ N₀) τ₂)) := by
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have k₁ := eq_div_of_mul_eq (zpow_ne_zero (quadratic_exponent_sum c ψ m₀) (pow_ne_zero p hT₁))
    (power_tower_rearrangement hT₁ (hA 0)).symm
  have k₂ := eq_div_of_mul_eq (zpow_ne_zero (quadratic_exponent_sum c ψ m₀) (pow_ne_zero p hT₂))
    (power_tower_rearrangement hT₂ (hA 1)).symm
  have exp_nilpotent_intertiner : Complex.exp (24 * log_series_term c ψ τ₁ τ₂) = Complex.exp (log_series_term c ψ τ₁ τ₂) ^ 24 := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat]
  rw [main_formula, main_expression_two_var, exp_nilpotent_intertiner, exponent_b, exponent_b, mul_pow (qParam p (τ₁ : ℂ)) _ p, mul_zpow,
    mul_zpow, scaled_product_term, scaled_product_term]
  simp only [mul_div_assoc, mul_pow]
  generalize (qParam p (τ₁ : ℂ) ^ p) ^ quadratic_exponent_sum c ψ m₀ = a₁ at *
  generalize (qParam p (τ₂ : ℂ) ^ p) ^ quadratic_exponent_sum c ψ m₀ = a₂ at *
  generalize (modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂) ^ quadratic_exponent_sum c ψ m₀ = a₃
  generalize product_over_levels (card_le_pow_self 0 c ψ + ext 0 ψ N₀) τ₁ = b₁
  generalize product_over_levels (card_le_pow_self 1 c ψ + ext 1 ψ N₀) τ₂ = b₂
  linear_combination ((p : ℂ) ^ (12 * card_le_pow_self 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
    triple_product_valuation_height_bounds_5 c ψ m₀ τ₁ τ₂ ^ 24 * Complex.exp (log_series_term c ψ τ₁ τ₂) ^ 24 * b₁ * b₂ / a₃) *
    congr($k₁ * $k₂)

theorem good_coefficient_system.existence_of_equivariant_power_series (H : good_coefficient_system t N₀ m₀ c F) (_ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → ∀ k, exponent_b k c ψ m₀ N₀ ≤ A) :
    ∃ G : subgroup_type p → MvPowerSeries (Fin 2) (teichmuller_ring p),
      (∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t → q_expansion_convergence A (main_formula c ψ m₀ N₀) (eisenstein_product_def c ψ m₀ * G ψ)) ∧
      ∀ (σ : teichmuller_ring p ≃+* teichmuller_ring p) (s : ZMod p), s ≠ 0 →
        σ (std_add_char_instance p) = std_add_char_instance p ^ s.val → ∀ ψ : subgroup_type p, ψ.submodule_predicate_via_naturals t →
          MvPowerSeries.map σ.toRingHom (G ψ) = G (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  obtain ⟨P, hP, h_stabilizer_comap⟩ := H.main_convergence_and_equivariance
  obtain ⟨V, hV, basis_existence⟩ := existence_of_weighted_power_series (p := p)
  obtain ⟨B, Y, hB⟩ := exists_bounding_series_for_qparam_diff p
  refine ⟨fun ψ => MvPowerSeries.map (Int.castRingHom _) (product_bounding_series_def B c ψ m₀) *
      MvPowerSeries.map (Int.castRingHom _)
        (MvPowerSeries.C ((p : ℤ) ^ (12 * card_le_pow_self 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none)) *
          MvPowerSeries.X 0 ^ (A - exponent_b 0 c ψ m₀ N₀).toNat *
          MvPowerSeries.X 1 ^ (A - exponent_b 1 c ψ m₀ N₀).toNat) * P ψ *
      (sparse_power_series (Finsupp.single 0) (fun n => PowerSeries.coeff n (V (card_le_pow_self 0 c ψ + ext 0 ψ N₀))) *
        sparse_power_series (Finsupp.single 1) (fun n => PowerSeries.coeff n (V (card_le_pow_self 1 c ψ + ext 1 ψ N₀)))),
    fun ψ hψ => ?_, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨-, Y', hY'⟩ := hP ψ hψ
    refine ⟨max Y Y', fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    rw [max_lt_iff] at h₁ h₂
    have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hj' : modular_j_invariant_ratio τ₁ - modular_j_invariant_ratio τ₂ ≠ 0 := sub_ne_zero.mpr hj
    have e₁ := H.main_convergence_bound hψ (mul_ne_zero (pow_ne_zero p (mul_ne_zero hT₁ hT₂)) hj')
      (hB τ₁ τ₂ h₁.1 h₂.1 hj)
    have e₂ := (((mv_power_series_has_sum.const (x := qParam p τ₁) (y := qParam p τ₂)
      ((p : ℤ) ^ (12 * card_le_pow_self 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none))).mul
      (mv_power_series_has_sum.eval_X_zero.pow (A - exponent_b 0 c ψ m₀ N₀).toNat)).mul
      (mv_power_series_has_sum.eval_X_one.pow (A - exponent_b 1 c ψ m₀ N₀).toNat)).eval_int_cast
      (φ := (teichmuller_ring p).subtype)
    have e₃ : mv_power_series_has_sum (teichmuller_ring p).subtype _ _ (P ψ) _ := hY' τ₁ τ₂ h₁.2 h₂.2
    have e₄ := mv_power_series_has_sum.eval_sparse_power_series (φ := (teichmuller_ring p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (0 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (card_le_pow_self 0 c ψ + ext 0 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₁)
    have e₅ := mv_power_series_has_sum.eval_sparse_power_series (φ := (teichmuller_ring p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (1 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (card_le_pow_self 1 c ψ + ext 1 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₂)
    have e := ((e₁.mul e₂).mul e₃).mul (e₄.mul e₅)
    simp only [mul_assoc (eisenstein_product_def c ψ m₀)] at e
    rw [qparam_power_product_formula (hA ψ hψ)]
    rw [map_pow (Int.castRingHom ℂ), map_natCast] at e
    exact e
  · have hint : ∀ S : MvPowerSeries (Fin 2) ℤ, MvPowerSeries.map σ.toRingHom
        (MvPowerSeries.map (Int.castRingHom (teichmuller_ring p)) S) =
        MvPowerSeries.map (Int.castRingHom (teichmuller_ring p)) S := fun S => by
      ext e
      simp
    have hVc : ∀ k, (fun n => σ.toRingHom (PowerSeries.coeff n (V (card_le_pow_self k c ψ + ext k ψ N₀)))) =
        fun n => PowerSeries.coeff n (V (card_le_pow_self k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) +
          ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)) := fun k => by
      funext n
      rw [← basis_existence σ s hs hσ _ _ (H.extended_map_conjugation_invariance hψ hs k), PowerSeries.coeff_map]
    rw [map_mul, map_mul, map_mul, hint, hint, h_stabilizer_comap σ s hs hσ ψ hψ,
      map_mul (MvPowerSeries.map σ.toRingHom),
      map_sparse_power_series (Finsupp.single_injective _), map_sparse_power_series (Finsupp.single_injective _),
      hVc, hVc]
    simp only [H.conjugation_invariance_valuation_height_bounds_5_3 hψ hs, H.product_bounding_conjugation_invariance hψ hs, show card_le_pow_self 0 c _ none = _ from H.conjugation_invariance_of_weight hψ hs 0 none,
      fun k => show ext k _ N₀ none = _ from ext_invariance_under_diagonal_conjugation (ψ := ψ) hs k none]

end modular_forms_core.E
