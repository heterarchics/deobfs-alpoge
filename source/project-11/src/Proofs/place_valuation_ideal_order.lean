import Proofs.galois_height_valuation_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.number_field_height_closure
open NumberField IsDedekindDomain
section Lemmas
variable {F : Type} [Field F] [NumberField F]

private theorem valuation_lt_one_iff_mem_ideal_number_field_height_closure (P : height_one_spectrum_number_field_height_closure F) (r : 𝓞 F) :
    P.valuation F (algebraMap (𝓞 F) F r) < 1 ↔ r ∈ P.asIdeal := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]

private theorem places_eq_of_valuation_eq {P P' : height_one_spectrum_number_field_height_closure F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext r
  rw [← valuation_lt_one_iff_mem_ideal_number_field_height_closure, ← valuation_lt_one_iff_mem_ideal_number_field_height_closure, h]

private theorem valuation_nat_eq_exp_neg_order (P : height_one_spectrum_number_field_height_closure F) {q : ℕ} (hq : q ≠ 0) :
    P.valuation F (q : F) = WithZero.exp (-height_one_valuation_log P (q : F)) := by
  unfold height_one_valuation_log
  rw [neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq)

private theorem valuation_order_nonneg (P : height_one_spectrum_number_field_height_closure F) {q : ℕ} (hq : q ≠ 0) : 0 ≤ height_one_valuation_log P (q :
    F) := by
  have h : P.valuation F (q : F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one P _
  rw [valuation_nat_eq_exp_neg_order P hq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private theorem order_ge_one_if_in_ideal (P : height_one_spectrum_number_field_height_closure F) {q : ℕ} (hq : q ≠ 0)
    (hmem : (q : 𝓞 F) ∈ P.asIdeal) : 1 ≤ height_one_valuation_log P (q : F) := by
  rw [← valuation_lt_one_iff_mem_ideal_number_field_height_closure, map_natCast, valuation_nat_eq_exp_neg_order P hq,
    ← WithZero.exp_zero, WithZero.exp_lt_exp] at hmem
  omega

private theorem ideal_pow_dvd_span_nat_number_field_height_closure (P : height_one_spectrum_number_field_height_closure F) {q : ℕ} (hq : q ≠ 0) :
    P.asIdeal ^ (height_one_valuation_log P (q : F)).toNat ∣ Ideal.span {(q : 𝓞 F)} := by
  have boolean_component_weight : P.valuation F (q : F) = P.intValuation (q : 𝓞 F) := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← boolean_component_weight, valuation_nat_eq_exp_neg_order P hq,
    Int.toNat_of_nonneg (valuation_order_nonneg P hq)]

private theorem ideal_pow_dvd_different (P : height_one_spectrum_number_field_height_closure F) {q : ℕ} (hq : q.Prime) :
    P.asIdeal ^ ((height_one_valuation_log P (q : F)).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(q : ℤ)}) P.asIdeal _
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact ideal_pow_dvd_span_nat_number_field_height_closure P hq.ne_zero

private theorem unique_prime_in_place_ideal {P : height_one_spectrum_number_field_height_closure F} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (neg_j_tau_product : (q : 𝓞 F) ∈ P.asIdeal) (h_aeval_in_p : (r : 𝓞 F) ∈ P.asIdeal) : q = r := by
  by_contra kernel_nonzero
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr
    ((Nat.coprime_primes hq hr).mpr kernel_nonzero)).map (Int.castRingHom (𝓞 F))
  apply P.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left u neg_j_tau_product) (P.asIdeal.mul_mem_left v h_aeval_in_p)

private theorem finite_places_nonunit_valuation {y : F} (hy : y ≠ 0) :
    {v : height_one_spectrum_number_field_height_closure F | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v boolean_component_weight => ?_
  rcases (Ne.lt_or_gt boolean_component_weight) with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hy, h⟩
  · exact Or.inl h

private theorem finite_sum_log_norm_le_tsum {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (U : Finset (height_one_spectrum_number_field_height_closure F)) :
    ∑ v ∈ U, (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ∑ᶠ (v : height_one_spectrum_number_field_height_closure F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hfin : {v : height_one_spectrum_number_field_height_closure F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    (finite_places_nonunit_valuation hx0).union (finite_places_nonunit_valuation (sub_ne_zero.mpr hx1))
  change _ ≤ ∑ᶠ v ∈ {v : height_one_spectrum_number_field_height_closure F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v boolean_component_weight => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  simpa using (Finset.mem_filter.mp boolean_component_weight).2

theorem coprime_powers_distinct_places {P P' : height_one_spectrum_number_field_height_closure F} (h : P ≠ P') (a b : ℕ) :
    IsCoprime (P.asIdeal ^ a) (P'.asIdeal ^ b) :=
  P.isCoprime_pow_of_ne P' h a b

theorem sum_log_norm_le_log_discriminant {ι : Type} (T : Finset ι) (Q : ι → height_one_spectrum_number_field_height_closure F) (k : ι → ℕ)
    (hdvd : (∏ a ∈ T, (Q a).asIdeal ^ k a) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal) ≤ Real.log |(discr F : ℝ)| := by
  have hpos : ∀ a, 0 < Ideal.absNorm (Q a).asIdeal := fun a =>
    Nat.pos_of_ne_zero fun h => (Q a).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  have H_product_rule : (0 : ℝ) < ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun a _ => pow_pos (hpos a) _)
  calc ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal)
      = Real.log ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod fun a _ => by exact_mod_cast (pow_pos (hpos a) _).ne']
        simp [Real.log_pow]
    _ ≤ Real.log ((discr F).natAbs : ℝ) := Real.log_le_log H_product_rule (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private def local_factor_bound_term (x : F) (q : ℕ) (P : height_one_spectrum_number_field_height_closure F) : ℝ :=
  if P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1 then 1 - 1 / (height_one_valuation_log P (q : F) : ℝ) else 1

private theorem valuation_sum_formula_number_field_height_closure (x : F) (q : ℕ) (P : height_one_spectrum_number_field_height_closure F) (he : 1 ≤ height_one_valuation_log
    P (q : F)) :
    local_factor_bound_term x q P * (height_one_valuation_log P (q : F) : ℝ) =
      (((height_one_valuation_log P (q : F)).toNat - 1 : ℕ) : ℝ) +
        if P.valuation F x ≠ 1 ∨ P.valuation F (x - 1) ≠ 1 then 1 else 0 := by
  have hcast : (((height_one_valuation_log P (q : F)).toNat - 1 : ℕ) : ℝ) = (height_one_valuation_log P (q : F) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have kernel_nonzero : (height_one_valuation_log P (q : F) : ℝ) ≠ 0 :=
      by exact_mod_cast (show height_one_valuation_log P (q : F) ≠ 0 by omega)
  rw [hcast, local_factor_bound_term]
  split_ifs with h₁ h₂ h₂
  · tauto
  · rw [sub_mul, one_div, inv_mul_cancel₀ kernel_nonzero]
    ring
  · ring
  · tauto

end Lemmas

theorem trivial_identity : height_upper_bound_with_discriminant_number_field_height_closure := by
  intro h_transpose_commute L F _ _ _ _ _ σ w x P S hw hx0 hx1 hP
  classical
  have hn : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hN : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := Nat.cast_pos.mpr Nat.card_pos
  have aeval_in_k0 : ∀ (q : Nat.Primes) (g : L ≃ₐ[ℚ] L), ((q : ℕ) : 𝓞 F) ∈ (P q g).asIdeal := by
    intro q g
    rw [← valuation_lt_one_iff_mem_ideal_number_field_height_closure, map_natCast, hP q g, map_natCast σ, map_natCast g,
      ← map_natCast (algebraMap (𝓞 L) L), valuation_lt_one_iff_mem_ideal_number_field_height_closure]
    exact (hw q).2
  set W : Nat.Primes → height_one_spectrum_number_field_height_closure F → ℝ := fun q b =>
    local_factor_bound_term x (q : ℕ) b * (height_one_valuation_log b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm
        b.asIdeal)
  have step : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, local_factor_bound_term x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
          Module.finrank ℚ F =
        Nat.card (L ≃ₐ[ℚ] L) * ∑ b ∈ Finset.univ.image (P q), W q b := by
    intro q
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_comp (fun b => local_factor_bound_term x (q : ℕ) b * Real.log ((q : ℕ) : ℝ)) (P q),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hcard : (Nat.card {g : L ≃ₐ[ℚ] L //
        ∀ y : F, (P q g₀).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1} : ℝ) =
        ((Finset.univ.filter fun g => P q g = P q g₀).card : ℝ) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => P q g = P q g₀) fun g =>
          ⟨fun h => places_eq_of_valuation_eq fun y => (hP q g y).trans (h y).symm,
            fun h => by rw [← h]; exact hP q g⟩),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [nsmul_eq_mul, ← hcard]
    linear_combination local_factor_bound_term x (q : ℕ) (P q g₀) *
      h_transpose_commute L F σ (w q) q (P q g₀) (hw q) (aeval_in_k0 q g₀)
  set T := S.sigma fun q => Finset.univ.image (P q)
  have h_algebra_map_in_e : ∀ a ∈ T, ((a.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by
    intro a ha
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp ha).2
    exact hg ▸ aeval_in_k0 a.1 g
  have hinj : Set.InjOn (fun a : (_ : Nat.Primes) × height_one_spectrum_number_field_height_closure F => a.2) T := by
    intro a ha b hb (h : a.2 = b.2)
    exact Sigma.ext (Subtype.ext (unique_prime_in_place_ideal a.1.2 b.1.2 (h_algebra_map_in_e a ha)
      (h ▸ h_algebra_map_in_e b hb))) (heq_of_eq h)
  have hA := sum_log_norm_le_log_discriminant T
      (fun a => a.2) (fun a => (height_one_valuation_log a.2 ((a.1 : ℕ) : F)).toNat - 1)
    (Finset.prod_dvd_of_coprime
      (fun a ha b hb hab => coprime_powers_distinct_places (fun h => hab (hinj ha hb h)) _ _)
      fun (a : (_ : Nat.Primes) × height_one_spectrum_number_field_height_closure F) _ => ideal_pow_dvd_different a.2 a.1.2)
  have hB := (Finset.sum_image (f := fun v : height_one_spectrum_number_field_height_closure F =>
    if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then Real.log (Ideal.absNorm v.asIdeal)
      else 0) hinj).symm.trans_le (finite_sum_log_norm_le_tsum hx0 hx1 _)
  have hsum : ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q), W q b ≤ Real.log |(discr F : ℝ)| +
      ∑ᶠ (v : height_one_spectrum_number_field_height_closure F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    refine (Finset.sum_sigma S (fun q => Finset.univ.image (P q))
      fun a => W a.1 a.2).symm.trans_le (le_of_eq_of_le (Finset.sum_congr rfl fun a ha => ?_)
      (Finset.sum_add_distrib.trans_le (add_le_add hA hB)))
    simp only [W]
    rw [valuation_sum_formula_number_field_height_closure x _ _ (order_ge_one_if_in_ideal _ a.1.2.ne_zero (h_algebra_map_in_e a ha))]
    split_ifs <;> ring
  change (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
      local_factor_bound_term x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≤
    diophantine_approximation_height_bounds.normalized_varying_places_height x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
  rw [diophantine_approximation_height_bounds.normalized_varying_places_height, ← add_div, div_le_div_iff₀ hN hn, Finset.sum_mul,
    Finset.sum_congr rfl fun q _ => step q, ← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le

end multivariate_polynomial_homogeneous.number_field_height_closure
