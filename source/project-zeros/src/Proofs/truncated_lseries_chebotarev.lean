import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.good_factorization_zeta
import Proofs.ideal_agreement_property
import Proofs.hecke_gamma_factor_differentiability
import Proofs.ideal_norm_lseries
import Proofs.hecke_character_identities
import Proofs.hecke_character_norm_decomp
import Proofs.coprime_ideal_character
import Proofs.artin_l_function_characters
import Proofs.dirichlet_l_dedekind_zeta
import Proofs.ramification_ideal_bounds
import Proofs.hecke_lseries_bounds

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private def truncated_lseries_coefficient {F : Type} [Field F] [NumberField F] (c : HeckeCharacter F) (T : Finset ℕ)
    (n : ℕ) : ℂ :=
  if ∀ ℓ ∈ T, ¬ ℓ ∣ n then c.ideal_power_sum_complex n / (Real.log n : ℂ) else 0

private lemma norm_div_log_bound (x : ℂ) (n : ℕ) :
    ‖x / (Real.log n : ℂ)‖ ≤ (Real.log 2)⁻¹ * ‖x‖ := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp <;> positivity
  · have nonvanishing_log_representation : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h2.trans_le nonvanishing_log_representation),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg x) h2 nonvanishing_log_representation

private lemma lseries_summable_comparison {f g : ℕ → ℂ} {s : ℂ} (hg : LSeriesSummable g s) (C : ℝ)
    (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : LSeriesSummable f s := by
  unfold LSeriesSummable at *
  refine Summable.of_norm_bounded (hg.norm.mul_left C) fun n => ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · rw [← mul_div_assoc]
    gcongr
    exact h n

private lemma truncated_lseries_summable {F : Type} [Field F] [NumberField F] (c : HeckeCharacter F)
    (T : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (truncated_lseries_coefficient c T) s := by
  refine lseries_summable_comparison (c.lservice_summable_for_coeff hs) (Real.log 2)⁻¹ fun n => ?_
  unfold truncated_lseries_coefficient
  split_ifs
  · exact norm_div_log_bound _ _
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [norm_zero]
    positivity

private lemma prime_ideal_contains_prime_factor {F : Type} [Field F] [NumberField F] (p : Ideal (𝓞 F))
    (hp : p.IsMaximal) : ∃ ℓ ∈ (Ideal.absNorm p).primeFactors, (ℓ : 𝓞 F) ∈ p := by
  have kernel_nonzero_2 : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ideal.IsMaximal.ne_bot_of_isIntegral_int p
  have hmem : ((Ideal.absNorm p : ℕ) : 𝓞 F) ∈ p := Ideal.absNorm_mem p
  have hprime : p.IsPrime := hp.isPrime
  rw [← Nat.prod_factorization_pow_eq_self kernel_nonzero_2, Finsupp.prod, Nat.cast_prod] at hmem
  obtain ⟨ℓ, hℓ, tau_maps_into_o⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  refine ⟨ℓ, by simpa using hℓ, ?_⟩
  rw [Nat.cast_pow] at tau_maps_into_o
  exact hprime.mem_of_pow_mem _ tau_maps_into_o

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem chebotarev_property_transfer (hr : Artin_from_Hecke) (hhk : Hecke_functional_equation_and_growth)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    {M : Type} [Field M] [NumberField M] (h : has_good_factorization c' M) : has_good_factorization c M := by
  classical
  choose d h_bilinear_bound hd using fun χ : Gal(K'/K) →* ℂˣ => hecke_character_multiplication c (smooth_sum_bound_property.choose_artin_l_function hr χ)
  obtain ⟨R, hR⟩ := artin_l_frobenius.congruence_subgroups_units.ramified_primes_finset (K := K) (M := K')
  let T : Finset ℕ := R.biUnion fun p => (Ideal.absNorm p).primeFactors
  have h_cd_positive : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hℓ
    exact Nat.prime_of_mem_primeFactors hp
  have hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → artin_l_frobenius.has_ramification_above K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p := by
    intro p hp h_diff_det_hyp
    obtain ⟨ℓ, hℓ, hmem⟩ := prime_ideal_contains_prime_factor p hp
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, (hR p).2 ⟨hp, h_diff_det_hyp⟩, hℓ⟩, hmem⟩
  obtain ⟨A', h_exists_a_prime, h_decode_nonzero, homogeneous_comp⟩ := existence_nonvanishing_analytic_factor c' T h_cd_positive
  choose A normalized_cross_term h_poly_coeff_nonneg submatrix_from_rows using fun χ : Gal(K'/K) →* ℂˣ => existence_nonvanishing_analytic_factor (d χ) T h_cd_positive
  obtain ⟨f', -, diff_factorization⟩ := existence_differentiable_factorization hhk c'
  choose F h_exists_f_2 factorization_eq_2 using fun χ : Gal(K'/K) →* ℂˣ => existence_differentiable_factorization hhk (d χ)
  obtain ⟨f, E, g, -, disc_formula, hgd, hfe, h_e_eq_zero, hfg⟩ := h
  have hsum : truncated_lseries_coefficient c' T = ∑ χ ∈ smooth_sum_bound_property.all_characters_finset K K', truncated_lseries_coefficient (d χ) T := by
    funext n
    rw [Finset.sum_apply]
    unfold truncated_lseries_coefficient
    by_cases hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n
    · rw [if_pos hn, character_sum_decomposition hr hab c c' hc' d hd T hT n hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ => (if_pos hn).symm
    · rw [if_neg hn]
      exact (Finset.sum_eq_zero fun χ _ => if_neg hn).symm
  have hcard := filter_card_eq_indicator hr hhk hab c c' hc' d hd
  have v_le_bound_expr : ∀ s : ℂ, 1 < s.re →
      A' s * f' s = ∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', (A χ s * F χ s) := by
    intro s hs
    have h1 : ∀ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ s * F χ s =
        (if (d χ).is_trivial then s - 1 else 1) * exp (LSeries (truncated_lseries_coefficient (d χ) T) s) := by
      intro χ _
      have e : A χ s * (d χ).LSeries_2 s = exp (LSeries (truncated_lseries_coefficient (d χ) T) s) := submatrix_from_rows χ s hs
      rw [factorization_eq_2 χ s hs, ← e]
      ring
    have e' : A' s * c'.LSeries_2 s = exp (LSeries (truncated_lseries_coefficient c' T) s) := homogeneous_comp s hs
    have hL : ∑ χ ∈ smooth_sum_bound_property.all_characters_finset K K', LSeries (truncated_lseries_coefficient (d χ) T) s =
        LSeries (truncated_lseries_coefficient c' T) s := by
      rw [hsum]
      exact (LSeries_sum fun χ _ => truncated_lseries_summable (d χ) T hs).symm
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum, hL, ← e',
      diff_factorization s hs, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
    split_ifs <;> ring
  have one_in_ideal : (1 : Gal(K'/K) →* ℂˣ) ∈ smooth_sum_bound_property.all_characters_finset K K' := by simp [smooth_sum_bound_property.all_characters_finset]
  have h_log_height_bound_7 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (⊤ : Ideal (𝓞 K)) ≤ p →
      c.toFun p = (d 1).toFun p := by
    intro p hp _
    have boolean_component_weight := smooth_sum_bound_property.dirichlet_character_trivial_on_ideals (K := K) (L := K') hr
      ⟨p, hp.isPrime, Ideal.IsMaximal.ne_bot_of_isIntegral_int p⟩
    rw [hd 1 p, show (smooth_sum_bound_property.choose_artin_l_function hr (1 : Gal(K'/K) →* ℂˣ)).toFun p = 1 from boolean_component_weight, mul_one]
  refine ideal_function_agreement_implies_property hhk ⊤ top_ne_bot h_log_height_bound_7 ?_
  refine ⟨F 1, fun s => A' s * E s,
    fun s => (∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ s) * (∏ χ ∈ (smooth_sum_bound_property.all_characters_finset K K').erase 1, F χ s) * g s,
    h_exists_f_2 1, h_exists_a_prime.mul disc_formula, ?_, factorization_eq_2 1, fun s hs => mul_ne_zero (h_decode_nonzero s hs) (h_e_eq_zero s hs), ?_⟩
  · have shift_span_pair_third : Differentiable ℂ (∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ) :=
      Differentiable.finsetProd fun χ _ => normalized_cross_term χ
    have h_intro_var_26 : Differentiable ℂ (∏ χ ∈ (smooth_sum_bound_property.all_characters_finset K K').erase 1, F χ) :=
      Differentiable.finsetProd fun χ _ => h_exists_f_2 χ
    rw [Finset.prod_fn] at shift_span_pair_third h_intro_var_26
    exact (shift_span_pair_third.mul h_intro_var_26).mul hgd
  · intro s hs
    have hff : f' s = f s := by rw [diff_factorization s hs, hfe s hs]
    have H_product_rule := v_le_bound_expr s hs
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ (fun χ => F χ s) one_in_ideal, hff] at H_product_rule
    calc F 1 s * ((∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ s) *
          (∏ χ ∈ (smooth_sum_bound_property.all_characters_finset K K').erase 1, F χ s) * g s)
        = ((∏ χ ∈ smooth_sum_bound_property.all_characters_finset K K', A χ s) *
          (F 1 s * ∏ χ ∈ (smooth_sum_bound_property.all_characters_finset K K').erase 1, F χ s)) * g s := by ring
      _ = A' s * f s * g s := by rw [H_product_rule]
      _ = A' s * E s * ((s - 1) * dedekindZeta M s) := by rw [mul_assoc, hfg s hs]; ring

end

end invariant_function_structure.hecke_characters_and_lseries
