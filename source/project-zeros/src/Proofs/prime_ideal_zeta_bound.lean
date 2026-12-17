import Mathlib
import Proofs.hecke_character_lseries
import Proofs.dedekind_zeta_formula
import Proofs.coprime_split_primes
import Proofs.dedekind_zeta_convergence
import Proofs.hecke_lseries_bounds
import Proofs.finite_units_characters
import Proofs.coprime_ideal_quotient

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private lemma lseries_summable_log_divided {L : Type} [Field L] [NumberField L]
    (c : HeckeCharacter L) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ c.ideal_power_sum_complex n / (Real.log n : ℂ)) s := by
  have h := HeckeCharacter.lservice_summable_for_coeff c hs
  unfold LSeriesSummable at *
  have h_last_bound_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded
    (g := fun n ↦ ‖LSeries.term c.ideal_power_sum_complex s n‖ / Real.log 2)
    ((summable_norm_iff.mpr h).div_const _) ?_
  intro n
  rcases n with _ | _ | n
  · simp [LSeries.term_def]
  · simp [LSeries.term_def]
    positivity
  · have hn : (2:ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hl : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hn
    rw [LSeries.term_def, LSeries.term_def, if_neg (by omega), if_neg (by omega), div_right_comm,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le h_last_bound_3 hl)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) h_last_bound_3 hl

open scoped Classical in
private lemma card_ideal_norm_lower_bound (hm : m ≠ ⊥) [Finite (coprime_ideal_quotient_type K M m)]
    [Fintype (coprime_ideal_quotient_type K M m →* ℂˣ)] (n : ℕ) :
    (Nat.card (coprime_ideal_quotient_type K M m) : ℝ) *
        ({v ∈ coprime_split_primes K M m | Ideal.absNorm v.asIdeal = n}.ncard : ℝ) ≤
      (∑ χ : coprime_ideal_quotient_type K M m →* ℂˣ, (def_char_from_hom hm χ).ideal_power_sum_complex n / (Real.log n : ℂ)).re := by
  set h : ℝ := (Nat.card (coprime_ideal_quotient_type K M m) : ℝ) with hh
  have h0 : 0 ≤ h := Nat.cast_nonneg _
  rw [← Finset.sum_div, ← finsum_eq_sum_of_fintype, dedekind_zeta_function_explicit_formula hm n]
  set G : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        equiv_ideal_relation K M m (v.asIdeal ^ k) ⊤ then h * Real.log (Ideal.absNorm v.asIdeal) else 0
    with h_zero_2
  have hG : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
        equiv_ideal_relation K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (coprime_ideal_quotient_type K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
        ((G v : ℝ) : ℂ) := by
    intro v
    simp only [h_zero_2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [hh]
  rw [finsum_congr hG]
  have h_height_nonneg_2 : ∀ v, 0 ≤ G v := fun v ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
    · exact le_rfl
  have h_measure_bound : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 0 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hne1 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal ≠ 1 :=
    fun v ↦ by rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  rcases lt_or_ge n 2 with hn | hn
  · have h_set_eq_singleton : {v ∈ coprime_split_primes K M m | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ boolean_component_weight
      have := h_measure_bound v
      have := hne1 v
      omega
    have nonvanishing_log_representation : Real.log (n : ℝ) = 0 := by
      interval_cases n <;> simp
    rw [h_set_eq_singleton, Set.ncard_empty, nonvanishing_log_representation]
    simp
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage fun a _ b _ hab ↦
      IsDedekindDomain.HeightOneSpectrum.ext hab
  set T := hfin.toFinset with hT
  have hsupp : Function.support (fun v ↦ ((G v : ℝ) : ℂ)) ⊆ (T : Set _) := by
    intro v boolean_component_weight
    rw [Function.mem_support] at boolean_component_weight
    rw [hT, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra v_none_eq_x
    apply boolean_component_weight
    rw [Complex.ofReal_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ if_neg ?_
    rintro ⟨h1, -⟩
    apply v_none_eq_x
    rw [← h1]
    exact Nat.le_self_pow (by rw [Finset.mem_Icc] at hk; omega) _
  have h_log_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Complex.ofReal_sum, ← Complex.ofReal_div,
    Complex.ofReal_re, le_div_iff₀ h_log_pos]
  set P := T.filter (fun v ↦ v ∈ coprime_split_primes K M m ∧ Ideal.absNorm v.asIdeal = n) with hP
  have h_norm_filter : {v ∈ coprime_split_primes K M m | Ideal.absNorm v.asIdeal = n} = (P : Set _) := by
    ext v
    simp only [hP, hT, Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.le, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [h_norm_filter, Set.ncard_coe_finset]
  calc h * (P.card : ℝ) * Real.log n = ∑ _v ∈ P, h * Real.log n := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ P, G v := by
        refine Finset.sum_le_sum fun v boolean_component_weight ↦ ?_
        rw [hP, Finset.mem_filter] at boolean_component_weight
        obtain ⟨-, ⟨hv1, global_presentation_existence_conjecture_trivial⟩, h_projection_2⟩ := boolean_component_weight
        have hk : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ if Ideal.absNorm v.asIdeal ^ k = n ∧
          IsCoprime v.asIdeal m ∧ equiv_ideal_relation K M m (v.asIdeal ^ k) ⊤ then
            h * Real.log (Ideal.absNorm v.asIdeal) else 0) (fun k _ ↦ ?_) hk)
        · simp only [pow_one]
          rw [if_pos ⟨h_projection_2, hv1, global_presentation_existence_conjecture_trivial⟩, h_projection_2]
        · split_ifs
          · exact mul_nonneg h0 (Real.log_natCast_nonneg _)
          · exact le_rfl
    _ ≤ ∑ v ∈ T, G v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ ↦ h_height_nonneg_2 v

theorem prime_ideal_zeta_sum_log_bound_sign_maps_zeta_bounds (hm : m ≠ ⊥) [Finite (coprime_ideal_quotient_type K M m)] (s : ℝ) (hs : 1 < s) :
    (Nat.card (coprime_ideal_quotient_type K M m) : ℝ) * (coprime_split_primes K M m).primeIdealZetaSum s ≤
      ∑ᶠ χ : coprime_ideal_quotient_type K M m →* ℂˣ, Real.log ‖(def_char_from_hom hm χ).LSeries_2 s‖ := by
  have := coprime_ideal_quotient_cancel_mul K M m
  have : Finite (coprime_ideal_quotient_type K M m →* ℂˣ) := characters_finite
  let := Fintype.ofFinite (coprime_ideal_quotient_type K M m →* ℂˣ)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have nonvanishing_log_representation : ∀ χ : coprime_ideal_quotient_type K M m →* ℂˣ, Real.log ‖(def_char_from_hom hm χ).LSeries_2 s‖ =
      (LSeries (fun n ↦ (def_char_from_hom hm χ).ideal_power_sum_complex n / (Real.log n : ℂ)) s).re := by
    intro χ
    rw [HeckeCharacter.log_derivative_Lseries_identity _ hs', Complex.norm_exp, Real.log_exp]
  have h_summable_2 : ∀ χ ∈ (Finset.univ : Finset (coprime_ideal_quotient_type K M m →* ℂˣ)),
      LSeriesSummable (fun n ↦ (def_char_from_hom hm χ).ideal_power_sum_complex n / (Real.log n : ℂ)) s :=
    fun χ _ ↦ lseries_summable_log_divided _ hs'
  rw [finsum_congr nonvanishing_log_representation, finsum_eq_sum_of_fintype, ← Complex.re_sum, ← LSeries_sum h_summable_2]
  have hsum := LSeriesSummable.sum h_summable_2
  unfold LSeries
  rw [Complex.re_tsum hsum, ← (prime_ideal_zeta_sum_has_sum (coprime_split_primes K M m) hs).tsum_eq,
    ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((prime_ideal_zeta_sum_has_sum (coprime_split_primes K M m) hs).summable.mul_left _)
    (Complex.reCLM.summable hsum)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_def, Real.zero_rpow (by linarith : -s ≠ 0)]
  · have hc : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
      norm_cast
    rw [LSeries.term_def, if_neg hn.ne', hc, Complex.div_ofReal_re, Finset.sum_apply,
      Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (card_ideal_norm_lower_bound hm n) (by positivity)

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
