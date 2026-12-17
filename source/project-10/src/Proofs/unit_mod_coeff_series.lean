module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace eisenstein_q_expansion

open Complex EisensteinSeries

def is_unit_or_neg_unit_mod (M : ℕ) (c : ℤ) : Prop := c ≡ 1 [ZMOD M] ∨ c ≡ -1 [ZMOD M]

instance (M : ℕ) : DecidablePred (is_unit_or_neg_unit_mod M) := fun _ ↦ by
  unfold is_unit_or_neg_unit_mod; infer_instance

lemma is_unit_or_neg_unit_mod_neg (M : ℕ) (c : ℤ) : is_unit_or_neg_unit_mod M (-c) ↔ is_unit_or_neg_unit_mod M c := by
  unfold is_unit_or_neg_unit_mod
  constructor
  · rintro (h | h)
    · right; simpa using h.neg
    · left; simpa using h.neg
  · rintro (h | h)
    · right; simpa using h.neg
    · left; simpa using h.neg

lemma zero_not_unit_or_neg_unit_mod {M : ℕ} (hM : 2 ≤ M) : ¬ is_unit_or_neg_unit_mod M 0 := by
  unfold is_unit_or_neg_unit_mod
  rintro (h | h)
  · have := Int.ModEq.dvd h
    have h1 : (M : ℤ) ∣ 1 := by simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega
  · have := Int.ModEq.dvd h
    have h1 : (M : ℤ) ∣ 1 := by simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega

def coeff (M n : ℕ) : ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal, if is_unit_or_neg_unit_mod M x.1 then (x.2 : ℤ) ^ 3 else 0

noncomputable def term (M : ℕ) (q : ℂ) (x : ℕ+ × ℕ+) : ℂ :=
  if is_unit_or_neg_unit_mod M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ ((x.1 : ℕ) * x.2) else 0

lemma term_summable (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) : Summable (term M q) := by
  have h := (summable_prod_mul_pow 3 hq).indicator {x : ℕ+ × ℕ+ | is_unit_or_neg_unit_mod M (x.1 : ℕ)}
  refine h.congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, term]

lemma has_sum_coeff_series (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (coeff M n : ℂ) * q ^ n) (∑' x, term M q x) := by
  have h1 := sigmaAntidiagonalEquivProd.hasSum_iff.mpr (term_summable M hq).hasSum
  have h2 : HasSum (fun n : ℕ+ ↦ (coeff M n : ℂ) * q ^ (n : ℕ)) (∑' x, term M q x) := by
    refine h1.sigma fun n ↦ ?_
    convert hasSum_fintype _ using 1
    have e : ∀ b : (n : ℕ).divisorsAntidiagonal, (term M q ∘ sigmaAntidiagonalEquivProd) ⟨n, b⟩ =
        (fun x : ℕ × ℕ ↦ if is_unit_or_neg_unit_mod M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ (x.1 * x.2)
          else 0) b.1 := fun b ↦ rfl
    rw [Fintype.sum_congr _ _ e, Finset.univ_eq_attach]
    erw [Finset.sum_attach ((n : ℕ).divisorsAntidiagonal)
      (fun x : ℕ × ℕ ↦ if is_unit_or_neg_unit_mod M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ (x.1 * x.2) else 0)]
    simp only [coeff, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
    split_ifs <;> simp
  have h3 : ∀ n ∉ Set.range ((↑) : ℕ+ → ℕ), (coeff M n : ℂ) * q ^ n = 0 := by
    intro n hn
    have : n = 0 := by
      by_contra h
      exact hn ⟨⟨n, Nat.pos_of_ne_zero h⟩, rfl⟩
    subst this
    simp [coeff]
  exact (PNat.coe_injective.hasSum_iff h3).mp h2

lemma eis_summand_weight_4_sum (τ : ℍ) (c : ℕ+) :
    ∑' d : ℤ, eisSummand 4 ![((c : ℕ) : ℤ), d] τ = (-2 * π * Complex.I) ^ 4 / 6 *
      ∑' m : ℕ+, (m : ℂ) ^ 3 * Function.Periodic.qParam 1 τ ^ ((c : ℕ) * m) := by
  have H := qExpansion_identity_pnat (k := 3) (by norm_num) ⟨c * τ, by simpa using τ.2⟩
  have reduction_coordinate_height_dichotomy : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  have hq (m : ℕ) : cexp (2 * π * Complex.I * (c * τ)) ^ m = Function.Periodic.qParam 1 τ ^ ((c : ℕ) * m) := by
    rw [pow_mul, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [reduction_coordinate_height_dichotomy] at H
  convert H using 1
  · refine tsum_congr fun d ↦ ?_
    simp [eisSummand]
  · simp [hq]

noncomputable def conditional_eisenstein_summand (M : ℕ) (τ : ℍ) (c : ℤ) : ℂ :=
  if is_unit_or_neg_unit_mod M c then ∑' d : ℤ, eisSummand 4 ![c, d] τ else 0

lemma weight4_eisenstein_series_q_expansion {M : ℕ} (hM : 2 ≤ M) (τ : ℍ) :
    weight4_eisenstein_series M τ = 2 * ((-2 * π * Complex.I) ^ 4 / 6) *
      ∑' x, term M (Function.Periodic.qParam 1 τ) x := by
  set S : Set (ℤ × ℤ) := {x | is_unit_or_neg_unit_mod M x.1}
  have hs : Summable fun x : ℤ × ℤ ↦ S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) x := by
    simpa using (summable_prod_eisSummand (k := 4) (by norm_num) τ).indicator S
  have height_bound_bilinear (c : ℤ) : ∑' d : ℤ, S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) (c, d) =
      conditional_eisenstein_summand M τ c := by
    by_cases hc : is_unit_or_neg_unit_mod M c <;> simp [S, conditional_eisenstein_summand, hc]
  have h1 : weight4_eisenstein_series M τ =
      ∑' x : ℤ × ℤ, S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) x := by
    rw [← tsum_subtype S (fun y ↦ eisSummand 4 ![y.1, y.2] τ)]
    let e : {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]} ≃ S :=
      (finTwoArrowEquiv ℤ).subtypeEquiv (q := (· ∈ S)) fun v ↦ Iff.rfl
    rw [← e.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    change eisSummand 4 v.1 τ = eisSummand 4 ![v.1 0, v.1 1] τ
    congr 1
    funext i
    fin_cases i <;> rfl
  have heven : Function.Even (conditional_eisenstein_summand M τ) := by
    intro c
    simp only [conditional_eisenstein_summand, is_unit_or_neg_unit_mod_neg]
    split_ifs
    · rw [← tsum_comp_neg]
      refine tsum_congr fun d ↦ ?_
      simp [eisSummand, ← neg_add, -neg_add_rev, Even.neg_zpow (by decide : Even (-4 : ℤ))]
    · rfl
  rw [h1, hs.tsum_prod, tsum_congr height_bound_bilinear,
    tsum_int_eq_zero_add_two_mul_tsum_pnat heven (hs.prod.congr height_bound_bilinear)]
  have h0 : conditional_eisenstein_summand M τ 0 = 0 := by simp [conditional_eisenstein_summand, zero_not_unit_or_neg_unit_mod hM]
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos (by simpa using τ.im_pos)
  rw [h0, zero_add, nsmul_eq_mul, (term_summable M hq).tsum_prod]
  push_cast
  rw [mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  by_cases hc : is_unit_or_neg_unit_mod M ((c : ℕ) : ℤ)
  · simp [conditional_eisenstein_summand, hc, eis_summand_weight_4_sum, term]
  · simp [conditional_eisenstein_summand, hc, term]

end eisenstein_q_expansion

open eisenstein_q_expansion in
theorem main_theorem_eisenstein_q_expansion : eisenstein_q_expansion := by
  refine ⟨(2 * ((-2 * π * Complex.I) ^ 4 / 6))⁻¹, by simp, fun M hM ↦ ⟨coeff M, fun τ ↦ ?_⟩⟩
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos (by simpa using τ.im_pos)
  convert has_sum_coeff_series M hq using 1
  rw [weight4_eisenstein_series_q_expansion (by omega) τ, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]

end valuation_height_bounds_4
