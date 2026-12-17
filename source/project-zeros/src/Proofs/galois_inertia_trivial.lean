import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.congruence_unit_subgroup
import Proofs.kummer_subgroup_structure

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped Pointwise
open IsDedekindDomain Polynomial

private lemma galois_stabilizer_trivial {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : kummer_generating_set K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k)
    (Q : Ideal (𝓞 L)) (hQ : Q.IsMaximal) (hQp : Q.under (𝓞 K) = p)
    (σ : Gal(L/K)) (hσ : σ • Q = Q) : σ = 1 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have := hp.isPrime
  have := hQ.isPrime
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hw
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨g₁, g₂, hg₁, hg₂, h_z_pow_mem, hgk⟩ := (artin_l_frobenius.congruence_subgroups_units.unit_membership_in_congruence_subgroup p k z).mp hz
  obtain ⟨α, hα⟩ := h.1 w (Set.mem_singleton w)
  have h_mem_l : IsPrimitiveRoot (algebraMap K L ζ) (n' + 1) :=
    hζ.map_of_injective (algebraMap K L).injective
  have hw0 : (w : K) ≠ 0 := w.ne_zero
  have h_alpha_pow_ne_zero : α ^ (n' + 1) ≠ 0 := by
    rw [hα]; exact (_root_.map_ne_zero _).mpr hw0
  have hα0 : α ≠ 0 := fun h0 => h_alpha_pow_ne_zero (by rw [h0, zero_pow (Nat.succ_ne_zero n')])
  have nonunit_preservation : (σ α / α) ^ (n' + 1) = 1 := by
    rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, ← hα, div_self h_alpha_pow_ne_zero]
  obtain ⟨c, -, hc⟩ := h_mem_l.eq_pow_of_pow_eq_one nonunit_preservation
  have h_sigma_ne_zero_2 : σ α = algebraMap K L ζ ^ c * α := by rw [hc, div_mul_cancel₀ _ hα0]
  suffices hc1 : algebraMap K L ζ ^ c = 1 by
    apply h.2 σ
    rintro α' ⟨u, hu, hα'⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have h' : (α' / α) ^ (n' + 1) = 1 := by rw [div_pow, hα', ← hα, div_self h_alpha_pow_ne_zero]
    obtain ⟨j, -, hj⟩ := h_mem_l.eq_pow_of_pow_eq_one h'
    have h_alpha_eq_2 : α' = algebraMap K L ζ ^ j * α := by rw [hj, div_mul_cancel₀ _ hα0]
    rw [h_alpha_eq_2, map_mul, map_pow, h_sigma_ne_zero_2, hc1, one_mul, AlgEquiv.commutes]
  have hx0 : (x : K) ≠ 0 := x.ne_zero
  have hwx : (w : K) = (x : K) ^ (n' + 1) * z := by
    rw [← hyz, Units.val_mul, powMonoidHom_apply, Units.val_pow_eq_pow_val]
  have beta_prime_bound : (algebraMap K L ((g₂ : K) / x) * α) ^ (n' + 1) =
      algebraMap K L (((g₂ ^ n' * g₁ : 𝓞 K)) : K) := by
    rw [mul_pow, hα, ← map_pow, ← map_mul, hwx]
    congr 1
    have e : ((g₂ ^ n' * g₁ : 𝓞 K) : K) = (g₂ : K) ^ n' * (g₁ : K) := by
      push_cast; ring
    rw [e, ← h_z_pow_mem, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hx0)]
    ring
  have hint : IsIntegral ℤ (algebraMap K L ((g₂ : K) / x) * α) := by
    refine IsIntegral.of_pow (Nat.succ_pos n') ?_
    rw [beta_prime_bound]
    exact IsIntegral.algebraMap (RingOfIntegers.isIntegral_coe _)
  let B : 𝓞 L := ⟨_, hint⟩
  let Z : 𝓞 L := ⟨_, h_mem_l.isIntegral (Nat.succ_pos n')⟩
  let G : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) g₂
  have one_point_weighted_sum_probabilistic_independence_bounds : IsPrimitiveRoot Z (n' + 1) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 L) L) h_mem_l RingOfIntegers.coe_injective
  have h_polarization : B ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * g₁) := by
    apply RingOfIntegers.ext
    exact (map_pow (algebraMap (𝓞 L) L) B (n' + 1)).trans (beta_prime_bound.trans rfl)
  have hpne : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h_q_ne_bot : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  let option_elim_selector : HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpne⟩
  let shifted_polynomial_power : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ.isPrime, h_q_ne_bot⟩
  have h_lies_over_5 : shifted_polynomial_power.asIdeal.LiesOver option_elim_selector.asIdeal := ⟨hQp.symm⟩
  have hV1 : ∀ t : 𝓞 L, t ∉ Q → shifted_polynomial_power.intValuation t = 1 :=
    fun t ht => (shifted_polynomial_power.intValuation_eq_one_iff_mem_primeCompl t).mpr ht
  have h_homogeneous_aeval : ∀ t : 𝓞 K, algebraMap (𝓞 K) (𝓞 L) t ∈ Q → t ∈ p := by
    intro t ht; rw [← hQp]; exact ht
  have h_intro_3 : shifted_polynomial_power.intValuation G = 1 := hV1 G (fun hG => hg₂ (h_homogeneous_aeval _ hG))
  have v_measurable_wrt_z : shifted_polynomial_power.intValuation Z = 1 := by
    refine hV1 Z (fun h_ey_le_n3 => hQ.ne_top ?_)
    have := Q.pow_mem_of_mem h_ey_le_n3 (n' + 1) (Nat.succ_pos _)
    rw [one_point_weighted_sum_probabilistic_independence_bounds.pow_eq_one] at this
    exact (Ideal.eq_top_iff_one _).mpr this
  have bounded_analytic : shifted_polynomial_power.intValuation B = 1 := by
    refine hV1 B (fun h_common_denom_2 => ?_)
    have h1 := Q.pow_mem_of_mem h_common_denom_2 (n' + 1) (Nat.succ_pos _)
    rw [h_polarization] at h1
    have h2 := h_homogeneous_aeval _ h1
    rcases hp.isPrime.mem_or_mem h2 with h3 | h3
    · exact hg₂ (hp.isPrime.mem_of_pow_mem _ h3)
    · exact hg₁ h3
  obtain ⟨j₀, -, sieve_bound⟩ := Finset.exists_min_image (Finset.range (n' + 1))
    (fun j => shifted_polynomial_power.intValuation (B - Z ^ j * G)) ⟨0, by simp⟩
  have exists_orthogonal_nilpotent_element : ∀ j : ℕ, shifted_polynomial_power.intValuation (B - Z ^ j₀ * G) ≤ shifted_polynomial_power.intValuation (B - Z ^ j * G) := by
    intro j
    have hj : Z ^ j = Z ^ (j % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div j (n' + 1), pow_add, pow_mul, one_point_weighted_sum_probabilistic_independence_bounds.pow_eq_one, one_pow, mul_one]
    rw [hj]
    exact sieve_bound _ (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  set γ := B - Z ^ j₀ * G with hγ
  have H_product_rule : B ^ (n' + 1) - G ^ (n' + 1) =
      (∏ i ∈ Finset.range n', (B - Z ^ (i + 1) * (Z ^ j₀ * G))) * γ := by
    have e : (Z ^ j₀ * G) ^ (n' + 1) = G ^ (n' + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm j₀, pow_mul, one_point_weighted_sum_probabilistic_independence_bounds.pow_eq_one, one_pow, one_mul]
    have := congrArg (Polynomial.eval B) (X_pow_sub_C_eq_prod one_point_weighted_sum_probabilistic_independence_bounds (Nat.succ_pos n') e)
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod] at this
    rw [this, Finset.prod_range_succ', pow_zero, one_mul]
  have hfac : ∀ i, shifted_polynomial_power.intValuation (1 - Z ^ (i + 1)) ≤
      shifted_polynomial_power.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    intro i
    have e : (1 - Z ^ (i + 1)) * (Z ^ j₀ * G) = (B - Z ^ (i + 1) * (Z ^ j₀ * G)) - γ := by
      rw [hγ]; ring
    have h1 : shifted_polynomial_power.intValuation ((1 - Z ^ (i + 1)) * (Z ^ j₀ * G)) = shifted_polynomial_power.intValuation (1 - Z ^ (i + 1)) := by
      rw [map_mul, map_mul, map_pow, v_measurable_wrt_z, h_intro_3, one_pow, mul_one, mul_one]
    rw [← h1, e]
    refine (Valuation.map_sub _ _ _).trans (max_le le_rfl ?_)
    have := exists_orthogonal_nilpotent_element (i + 1 + j₀)
    rwa [pow_add, mul_assoc] at this
  have h_n1_prod : ((n' + 1 : ℕ) : 𝓞 L) = ∏ i ∈ Finset.range n', (1 - Z ^ (i + 1)) := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds.prod_one_sub_pow_eq_order]; push_cast; ring
  have quadratic_form_real_part_nonnegativity : ((n' + 1 : ℕ) : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
  have h_int_valuation : shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤
      ∏ i ∈ Finset.range n', shifted_polynomial_power.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
    rw [h_n1_prod, map_prod]; exact Finset.prod_le_prod (fun i _ => hfac i)
  have hlt : shifted_polynomial_power.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) <
      shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) ^ 2 := by
    have h_bound_ge : B ^ (n' + 1) - G ^ (n' + 1) = algebraMap (𝓞 K) (𝓞 L) (g₂ ^ n' * (g₁ - g₂)) := by
      rw [h_polarization, ← map_pow, ← map_sub]; congr 1; ring
    have n_cast_ne_zero : ((n' + 1 : ℕ) : 𝓞 L) = algebraMap (𝓞 K) (𝓞 L) ((n' + 1 : ℕ) : 𝓞 K) :=
      (map_natCast _ _).symm
    have he0 : option_elim_selector.asIdeal.ramificationIdx' shifted_polynomial_power.asIdeal ≠ 0 :=
      Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver shifted_polynomial_power.asIdeal hpne
    have hc : option_elim_selector.intValuation (g₂ ^ n' * (g₁ - g₂)) ≤ WithZero.exp (-(k : ℤ)) :=
      (option_elim_selector.intValuation_le_pow_iff_mem _ k).mpr (Ideal.mul_mem_left _ _ hgk)
    have norm_sq_le_bound : WithZero.exp (-((artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p : ℕ) : ℤ)) ≤
        option_elim_selector.intValuation ((n' + 1 : ℕ) : 𝓞 K) := by
      rw [option_elim_selector.exp_le_intValuation_iff_emultiplicity_le]
      have homogeneous_submodule_as_span : Ideal.span {((n' + 1 : ℕ) : 𝓞 K)} ≠ 0 := by
        rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors option_elim_selector.irreducible homogeneous_submodule_as_span,
        normalize_eq]
      exact le_rfl
    rw [h_bound_ge, n_cast_ne_zero, ← HeightOneSpectrum.intValuation_liesOver option_elim_selector shifted_polynomial_power,
      ← HeightOneSpectrum.intValuation_liesOver option_elim_selector shifted_polynomial_power]
    set e := option_elim_selector.asIdeal.ramificationIdx' shifted_polynomial_power.asIdeal with he
    set v := artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {((n' + 1 : ℕ) : 𝓞 K)}) p with boolean_component_weight
    calc option_elim_selector.intValuation (g₂ ^ n' * (g₁ - g₂)) ^ e ≤ WithZero.exp (-(k : ℤ)) ^ e :=
          pow_le_pow_left' hc e
      _ < (WithZero.exp (-(v : ℤ)) ^ e) ^ 2 := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_lt_exp]
        have h1 : 2 * v * e < k * e := Nat.mul_lt_mul_of_pos_right hk (Nat.pos_of_ne_zero he0)
        have h2 : ((2 * v * e : ℕ) : ℤ) < ((k * e : ℕ) : ℤ) := by exact_mod_cast h1
        simp only [smul_neg, nsmul_eq_mul]
        push_cast at h2 ⊢
        nlinarith
      _ ≤ (option_elim_selector.intValuation ((n' + 1 : ℕ) : 𝓞 K) ^ e) ^ 2 :=
          pow_le_pow_left' (pow_le_pow_left' norm_sq_le_bound e) 2
  have h_expansion_lt : shifted_polynomial_power.intValuation γ < shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    by_contra independent_on_Z
    rw [not_lt] at independent_on_Z
    have e2 : shifted_polynomial_power.intValuation (B ^ (n' + 1) - G ^ (n' + 1)) =
        shifted_polynomial_power.intValuation γ * ∏ i ∈ Finset.range n', shifted_polynomial_power.intValuation (B - Z ^ (i + 1) * (Z ^ j₀ * G)) := by
      rw [H_product_rule, map_mul, map_prod, mul_comm]
    have h3 := mul_le_mul' independent_on_Z h_int_valuation
    rw [← e2, ← sq] at h3
    exact absurd hlt (not_lt.mpr h3)
  set m := multiplicity Q (Ideal.span {((n' + 1 : ℕ) : 𝓞 L)}) with hm
  have hVn : shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) = WithZero.exp (-(m : ℤ)) :=
    shifted_polynomial_power.intValuation_eq_exp_neg_multiplicity quadratic_form_real_part_nonnegativity
  have h_valuation_lt : ∀ t : 𝓞 L, shifted_polynomial_power.intValuation t < shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) →
      t ∈ Q ^ (m + 1) := by
    intro t ht
    rw [hVn] at ht
    have h1 : ¬ (WithZero.exp (-(m : ℤ)) ≤ shifted_polynomial_power.intValuation t) := not_le.mpr ht
    rw [shifted_polynomial_power.exp_le_intValuation_iff_emultiplicity_le] at h1
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤ emultiplicity shifted_polynomial_power.asIdeal (Ideal.span {t}) := by
      push_cast; exact Order.add_one_le_of_lt (not_le.mp h1)
    exact (shifted_polynomial_power.intValuation_le_pow_iff_mem t (m + 1)).mp
      ((shifted_polynomial_power.intValuation_le_exp_iff_le_emultiplicity).mpr h2)
  have h_in_power_ideal : ∀ t : 𝓞 L, t ∈ Q ^ (m + 1) →
      shifted_polynomial_power.intValuation t < shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    intro t ht
    have := (shifted_polynomial_power.intValuation_le_pow_iff_mem t (m + 1)).mpr ht
    rw [hVn]
    refine lt_of_le_of_lt this ?_
    rw [WithZero.exp_lt_exp]; push_cast; omega
  have mul_le_mul_2 : σ • γ ∈ Q ^ (m + 1) := by
    have := Ideal.smul_mem_pointwise_smul σ γ _ (h_valuation_lt γ h_expansion_lt)
    rwa [smul_pow', hσ] at this
  have sigma_b_ne_zero : σ • B = Z ^ c * B := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ((g₂ : K) / x) * α) = algebraMap (𝓞 L) L (Z ^ c * B)
    rw [map_mul (algebraMap (𝓞 L) L), map_pow (algebraMap (𝓞 L) L)]
    change σ (algebraMap K L ((g₂ : K) / x) * α) =
      (algebraMap K L ζ) ^ c * (algebraMap K L ((g₂ : K) / x) * α)
    rw [map_mul, AlgEquiv.commutes, h_sigma_ne_zero_2]; ring
  have h_sigma_diff_supported : σ • G = G := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L (g₂ : K)) = algebraMap K L (g₂ : K)
    exact AlgEquiv.commutes _ _
  have map_homogeneous_eq : σ • Z = Z := by
    apply RingOfIntegers.ext
    change σ (algebraMap K L ζ) = algebraMap K L ζ
    exact AlgEquiv.commutes _ _
  have h_sigma_eq_2 : σ • γ = Z ^ c * B - Z ^ j₀ * G := by
    rw [hγ, smul_sub, smul_mul', smul_pow', sigma_b_ne_zero, map_homogeneous_eq, h_sigma_diff_supported]
  have hdiff : (Z ^ c - 1) * B = σ • γ - γ := by rw [h_sigma_eq_2, hγ]; ring
  have hVc : shifted_polynomial_power.intValuation (Z ^ c - 1) < shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) := by
    have h1 : shifted_polynomial_power.intValuation ((Z ^ c - 1) * B) = shifted_polynomial_power.intValuation (Z ^ c - 1) := by
      rw [map_mul, bounded_analytic, mul_one]
    rw [← h1, hdiff]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h_in_power_ideal _ mul_le_mul_2) h_expansion_lt)
  have hZc : Z ^ c = 1 := by
    by_contra kernel_nonzero_2
    have hr : Z ^ c = Z ^ (c % (n' + 1)) := by
      conv_lhs => rw [← Nat.mod_add_div c (n' + 1), pow_add, pow_mul, one_point_weighted_sum_probabilistic_independence_bounds.pow_eq_one, one_pow, mul_one]
    have hr0 : c % (n' + 1) ≠ 0 := fun h0 => kernel_nonzero_2 (by rw [hr, h0, pow_zero])
    obtain ⟨s, hs⟩ : ∃ s, c % (n' + 1) = s + 1 := ⟨c % (n' + 1) - 1, by omega⟩
    have hs' : s < n' := by have := Nat.mod_lt c (by omega : 0 < n' + 1); omega
    have hdvd : (1 - Z ^ (s + 1)) ∣ ((n' + 1 : ℕ) : 𝓞 L) := by
      rw [h_n1_prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hs')
    obtain ⟨y', hy'⟩ := hdvd
    have h1 : shifted_polynomial_power.intValuation ((n' + 1 : ℕ) : 𝓞 L) ≤ shifted_polynomial_power.intValuation (Z ^ c - 1) := by
      rw [hy', map_mul, hr, hs, ← Valuation.map_neg, neg_sub]
      exact mul_le_of_le_one_right' (shifted_polynomial_power.intValuation_le_one y')
    exact absurd hVc (not_lt.mpr h1)
  have := congrArg (algebraMap (𝓞 L) L) hZc
  rw [map_pow, map_one] at this
  exact this

theorem inertia_degree_one {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {w : Kˣ} (h : kummer_generating_set K n L {w}) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : 2 * artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p < k)
    (hw : w ∈ nth_power_subgroup K n ⊔ artin_l_frobenius.congruence_subgroups_units.congruence_unit_subgroup K p k) :
    ¬ artin_l_frobenius.has_ramification_above K L p ∧ artin_l_frobenius.up_one_order_equiv K L p = 1 := by
  have key : ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∀ σ : Gal(L/K), σ • Q = Q → σ = 1 :=
    fun Q hQ hQp σ hσ => galois_stabilizer_trivial hn hζ h p hp k hk hw Q hQ hQp σ hσ
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hQp, kernel_nonzero_2⟩
    apply kernel_nonzero_2
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    exact key Q hQ hQp σ (MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer Q hσ))
  · unfold artin_l_frobenius.up_one_order_equiv
    split_ifs with hex
    · obtain ⟨Q, hQ, hQp, hfr⟩ := hex.choose_spec
      have := hQ.isPrime
      exact key Q hQ hQp _ (MulAction.mem_stabilizer_iff.mp hfr.mem_stabilizer)
    · rfl

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology
