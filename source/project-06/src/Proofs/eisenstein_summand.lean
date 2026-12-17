module
public import Proofs.restricted_eisenstein_series

public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open Real UpperHalfPlane

private noncomputable def eisenstein_term (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) : ℂ :=
  (-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial) * (r : ℂ) ^ (k - 1) *
    ZMod.stdAddChar (b * (r : ZMod p)) * Function.Periodic.qParam p τ ^ (d * r)

private noncomputable def lattice_sum_by_residue (p k : ℕ) (b : ZMod p) (τ : ℍ) (d : ℕ) : ℂ :=
  ∑' n : ℤ, if (n : ZMod p) = b then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0

private noncomputable def eisenstein_summand (p k : ℕ) [NeZero p] (a : Fin 2 → ZMod p) (τ : ℍ) (x : ℕ × ℕ) : ℂ :=
  if x.1 = 0 then 0 else ((2 * π * Complex.I) ^ k)⁻¹ *
    ((if (x.1 : ZMod p) = a 0 then eisenstein_term p k (a 1) τ x.1 x.2 else 0) +
      (-1) ^ k * if (x.1 : ZMod p) = -a 0 then eisenstein_term p k (-a 1) τ x.1 x.2 else 0)

private lemma neg_two_pi_i_pow_decomp (k : ℕ) :
    (-2 * π * Complex.I : ℂ) ^ k = (-1) ^ k * (2 * π * Complex.I) ^ k := by
  rw [show (-2 * π * Complex.I : ℂ) = -(2 * π * Complex.I) by ring, neg_pow]

private lemma two_pi_i_pow_ne_zero (k : ℕ) : (2 * π * Complex.I : ℂ) ^ k ≠ 0 :=
  pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])

private lemma eisenstein_term_norm (p k : ℕ) [NeZero p] (b : ZMod p) (τ : ℍ) (d r : ℕ) :
    ‖eisenstein_term p k b τ d r‖ = ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ (d * r)) := by
  simp only [eisenstein_term, norm_mul, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, Complex.norm_natCast]
  ring

private lemma eisenstein_term_norm_bound_valuation_height_bounds_5 (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (b : ZMod p) (τ : ℍ) {d : ℕ}
    (hd : d ≠ 0) (r : ℕ) :
    ‖eisenstein_term p k b τ d r‖ ≤ ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖ *
      (‖Function.Periodic.qParam p τ‖ ^ (d - 1) *
        ((r : ℝ) ^ (k - 1) * ‖Function.Periodic.qParam p τ‖ ^ r)) := by
  rw [eisenstein_term_norm]
  gcongr ?_ * ?_
  set t := ‖Function.Periodic.qParam p τ‖
  have height_of_finite_family_nonneg : 0 ≤ t := norm_nonneg _
  have height_eq_one_when_in_ring : t ≤ 1 := (UpperHalfPlane.norm_qParam_lt_one p τ).le
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [zero_pow (by omega : k - 1 ≠ 0)]
  · have h : d - 1 + r ≤ d * r := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    calc (r : ℝ) ^ (k - 1) * t ^ (d * r) ≤ (r : ℝ) ^ (k - 1) * t ^ (d - 1 + r) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one height_of_finite_family_nonneg height_eq_one_when_in_ring h) (by positivity)
      _ = t ^ (d - 1) * ((r : ℝ) ^ (k - 1) * t ^ r) := by rw [pow_add]; ring

private lemma eisenstein_summand_summable (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ) :
    Summable (eisenstein_summand p k a τ) := by
  set t := ‖Function.Periodic.qParam p τ‖
  set K := ‖(-2 * π * Complex.I) ^ k / ((p : ℂ) ^ k * (k - 1).factorial)‖
  have ht : t < 1 := UpperHalfPlane.norm_qParam_lt_one p τ
  have height_of_finite_family_nonneg : 0 ≤ t := norm_nonneg _
  have hg : Summable fun d : ℕ => t ^ (d - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using summable_geometric_of_lt_one height_of_finite_family_nonneg ht
  have hf : Summable fun r : ℕ => (r : ℝ) ^ (k - 1) * t ^ r :=
    summable_pow_mul_geometric_of_norm_lt_one (k - 1) (by rwa [Real.norm_of_nonneg height_of_finite_family_nonneg])
  have hgf := (hg.mul_of_nonneg hf (fun _ => by positivity) (fun _ => by positivity)).mul_left
    (‖((2 * π * Complex.I) ^ k)⁻¹‖ * (K + K))
  refine hgf.of_norm_bounded fun x => ?_
  obtain ⟨d, r⟩ := x
  by_cases hd : d = 0
  · simp only [eisenstein_summand, hd, ↓reduceIte, norm_zero]; positivity
  · simp only [eisenstein_summand, hd, ↓reduceIte]
    rw [norm_mul, mul_assoc _ (K + K)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    gcongr
    · split_ifs
      · exact eisenstein_term_norm_bound_valuation_height_bounds_5 p k hk _ τ hd r
      · simp only [norm_zero]; positivity
    · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      split_ifs
      · exact eisenstein_term_norm_bound_valuation_height_bounds_5 p k hk _ τ hd r
      · simp only [norm_zero]; positivity

private lemma hasSum_divisors_antidiagonal {F : ℕ × ℕ → ℂ} {T : ℂ} (hF : HasSum F T)
    (h0 : ∀ x : ℕ × ℕ, x.1 * x.2 = 0 → F x = 0) :
    HasSum (fun m : ℕ => ∑ x ∈ m.divisorsAntidiagonal, F x) T := by
  let e : (Σ m : ℕ, m.divisorsAntidiagonal) → ℕ × ℕ := fun y => y.2.1
  have he : Function.Injective e := by
    rintro ⟨m, x, hx⟩ ⟨n, y, hy⟩ h
    simp only [e] at h
    subst h
    rw [Nat.mem_divisorsAntidiagonal] at hx hy
    obtain rfl : m = n := hx.1.symm.trans hy.1
    rfl
  have factorization_eq_2 : HasSum (F ∘ e) T := (he.hasSum_iff fun x hx => h0 x (by
    by_contra kernel_nonzero
    exact hx ⟨⟨x.1 * x.2, x, Nat.mem_divisorsAntidiagonal.2 ⟨rfl, kernel_nonzero⟩⟩, rfl⟩)).2 hF
  exact factorization_eq_2.sigma fun m => Finset.hasSum _ F

private lemma eisenstein_summand_vanishes_on_axes (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (a : Fin 2 → ZMod p) (τ : ℍ)
    (x : ℕ × ℕ) (hx : x.1 * x.2 = 0) : eisenstein_summand p k a τ x = 0 := by
  rcases mul_eq_zero.1 hx with h | h
  · simp [eisenstein_summand, h]
  · have h0 : ∀ b d, eisenstein_term p k b τ d x.2 = 0 := fun b d => by
      simp [eisenstein_term, h, zero_pow (by omega : k - 1 ≠ 0)]
    simp [eisenstein_summand, h0]

private lemma eisenstein_inner_sum_hasSum (hL : linear_fractional_map_properties) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) {d : ℕ} (hd : d ≠ 0) :
    HasSum (fun r => eisenstein_summand p k a τ (d, r)) (((2 * π * Complex.I) ^ k)⁻¹ *
      ((if (d : ZMod p) = a 0 then lattice_sum_by_residue p k (a 1) τ d else 0) +
        (-1) ^ k * if (d : ZMod p) = -a 0 then lattice_sum_by_residue p k (-a 1) τ d else 0)) := by
  simp only [eisenstein_summand, hd, ↓reduceIte]
  refine (HasSum.add ?_ (HasSum.mul_left _ ?_)).mul_left _
  · split_ifs
    · exact hL p k d (a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero
  · split_ifs
    · exact hL p k d (-a 1) τ hk (Nat.pos_of_ne_zero hd)
    · exact hasSum_zero

private lemma eisenstein_divisor_sum (p k : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) (τ : ℍ) {m : ℕ}
    (hm : m ≠ 0) : ∑ x ∈ m.divisorsAntidiagonal, eisenstein_summand p k a τ x =
      eis_cocoefficient p k a m * Function.Periodic.qParam p τ ^ m := by
  have hs := Nat.sum_divisorsAntidiagonal (n := m) (fun d r => eisenstein_summand p k a τ (d, r))
  simp only [Prod.mk.eta] at hs
  rw [hs, eis_cocoefficient]
  simp only [hm, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have moller_character_formula : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have h2 := two_pi_i_pow_ne_zero k
  simp only [eisenstein_summand, moller_character_formula, ↓reduceIte, eisenstein_term, hdm]
  rw [neg_two_pi_i_pow_decomp, neg_mul (a 1)]
  rcases neg_one_pow_eq_or ℂ k with h | h <;> simp only [h] <;> split_ifs <;> field_simp <;> ring

private noncomputable def eisSummand_residue_form (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j : ℤ) : ℂ :=
  if (j : ZMod p) = a 0 then
    ∑' n : ℤ, (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0

private lemma eisSummand_expansion (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (j n : ℤ) :
    (if (fun i => ((![j, n] i : ℤ) : ZMod p)) = a then
        EisensteinSeries.eisSummand k ![j, n] τ else 0) =
      if (j : ZMod p) = a 0 then
        (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 := by
  have hc : ((fun i => ((![j, n] i : ℤ) : ZMod p)) = a) ↔
      ((j : ZMod p) = a 0 ∧ (n : ZMod p) = a 1) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  simp only [hc, ite_and, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  simp

private lemma eis_summand_has_sum_congruence (p k : ℕ) [Fact p.Prime] (hk : 3 ≤ k) (a : Fin 2 → ZMod p)
    (τ : ℍ) : HasSum (eisSummand_residue_form p k a τ) (∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) := by
  set f : (Fin 2 → ℤ) → ℂ := fun v =>
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  have hf : Summable f := by
    refine (EisensteinSeries.summable_norm_eisSummand (k := k) (by exact_mod_cast hk) τ).of_norm_bounded
      fun v => ?_
    simp only [f]
    split_ifs <;> simp
  have he : HasSum (f ∘ (finTwoArrowEquiv ℤ).symm) (∑' v, f v) :=
    ((finTwoArrowEquiv ℤ).symm.hasSum_iff).2 hf.hasSum
  refine he.prod_fiberwise fun j => ?_
  have hs := ((finTwoArrowEquiv ℤ).symm.summable_iff.2 hf).prod_factor j
  have log_height_bound_2 : ∀ n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) = if (j : ZMod p) = a 0 then
      (if (n : ZMod p) = a 1 then (((j : ℂ) * τ + n) ^ k)⁻¹ else 0) else 0 :=
    fun n => eisSummand_expansion p k a τ j n
  have height_bound_bilinear : eisSummand_residue_form p k a τ j = ∑' n : ℤ, (f ∘ (finTwoArrowEquiv ℤ).symm) (j, n) := by
    simp only [log_height_bound_2, eisSummand_residue_form]
    split_ifs <;> simp
  rw [height_bound_bilinear]
  exact hs.hasSum

private lemma eis_summand_nonneg_index (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    eisSummand_residue_form p k a τ d = if (d : ZMod p) = a 0 then lattice_sum_by_residue p k (a 1) τ d else 0 := by
  simp [eisSummand_residue_form, lattice_sum_by_residue]

private lemma eis_summand_neg_index (p k : ℕ) (a : Fin 2 → ZMod p) (τ : ℍ) (d : ℕ) :
    eisSummand_residue_form p k a τ (-d) =
      (-1) ^ k * if (d : ZMod p) = -a 0 then lattice_sum_by_residue p k (-a 1) τ d else 0 := by
  have hsum : ∑' n : ℤ, (if (n : ZMod p) = a 1 then ((((-d : ℤ) : ℂ) * τ + n) ^ k)⁻¹ else 0) =
      (-1) ^ k * lattice_sum_by_residue p k (-a 1) τ d := by
    rw [lattice_sum_by_residue, ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ =>
      if (n : ZMod p) = -a 1 then (((d : ℂ) * τ + n) ^ k)⁻¹ else 0), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_natCast, neg_inj]
    split_ifs
    · rw [show -(d : ℂ) * τ + n = -((d : ℂ) * τ + -n) by ring, neg_pow, mul_inv, ← inv_pow,
        inv_neg_one]
    · rw [mul_zero]
  rw [eisSummand_residue_form, hsum]
  simp only [Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg]
  split_ifs <;> simp

private lemma eis_summand_zero_term (hC : restricted_eisenstein_constant_term_formula) (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    eis_cocoefficient p k a 0 = ((2 * π * Complex.I) ^ k)⁻¹ * eisSummand_residue_form p k a τ 0 := by
  simp only [eis_cocoefficient, eisSummand_residue_form, ↓reduceIte, Int.cast_zero, zero_mul, zero_add]
  by_cases h : a 0 = 0
  · simp only [h, ↓reduceIte, hC p k (a 1) hk]
    rw [inv_mul_cancel_left₀ (two_pi_i_pow_ne_zero k)]
  · simp [h, Ne.symm h]

theorem restricted_eisenstein_modularity_result : restricted_eisenstein_modularity_chain := by
  intro hC hL p k _ a τ hk
  have transfer_prop_a : 2 ≤ k := by omega
  set c : ℂ := ((2 * π * Complex.I) ^ k)⁻¹
  set S := ∑' v : Fin 2 → ℤ,
    if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0
  set R := eisSummand_residue_form p k a τ
  have hRS : HasSum R S := eis_summand_has_sum_congruence p k hk a τ
  obtain ⟨T, hT⟩ := eisenstein_summand_summable p k transfer_prop_a a τ
  have height_bound_bilinear : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d))) T := by
    refine hT.prod_fiberwise fun d => ?_
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte]
      simp [eisenstein_summand]
    · simp only [hd, ↓reduceIte, R, eis_summand_nonneg_index, eis_summand_neg_index]
      exact eisenstein_inner_sum_hasSum hL p k transfer_prop_a a τ hd
  have h_off_diag_zero : HasSum (fun d : ℕ => if d = 0 then 0 else c * (R d + R (-d)))
      (c * (S + R 0) - 2 * c * R 0) := by
    convert (hRS.nat_add_neg.mul_left c).sub (hasSum_ite_eq (0 : ℕ) (2 * c * R 0)) using 1
    funext d
    by_cases hd : d = 0
    · simp only [hd, ↓reduceIte, Nat.cast_zero, neg_zero]
      ring
    · simp [hd]
  have h_moller_condition := height_bound_bilinear.unique h_off_diag_zero
  have hm := hasSum_divisors_antidiagonal hT (eisenstein_summand_vanishes_on_axes p k transfer_prop_a a τ)
  convert hm.add (hasSum_ite_eq (0 : ℕ) (c * R 0)) using 1
  · funext m
    by_cases hm0 : m = 0
    · simp [hm0, eis_summand_zero_term hC p k transfer_prop_a a τ, R, c]
    · simp [hm0, eisenstein_divisor_sum p k a τ hm0]
  · rw [h_moller_condition]
    ring

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
