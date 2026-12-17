module
public import Proofs.isogeny_height_bound
public import Proofs.polynomial_vanishing_coeffs
public import Proofs.valuation_weighted_inequality

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma valuation_comap_scaling {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (x : F) :
    valuation_log_at w (algebraMap F E x) = w.asIdeal.ramificationIdx (𝓞 F) * valuation_log_at v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [valuation_log_at, valuation_log_at, ← HeightOneSpectrum.valuation_liesOver E v w, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul, mul_neg]

private lemma valuation_eq_one_of_indicator_zero {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : valuation_log_at v x = 0) : v.valuation F x = 1 := by
  unfold valuation_log_at at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma map_commutes_aeval_shift {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 2 → R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P) =
      MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (f (a k))) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add,
      MvPolynomial.map_C]

private lemma aeval_shift_coeff_valuation_bound {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (P : MvPolynomial (Fin 2) M)
    (hP : ∀ s, w'.valuation M (P.coeff s) ≤ 1) (a : Fin 2 → M) (ha : ∀ k, w'.valuation M (a k) ≤ 1)
    (s : Fin 2 →₀ ℕ) :
    w'.valuation M
      ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P).coeff s) ≤ 1 := by
  obtain ⟨P', rfl⟩ : P ∈ Set.range (MvPolynomial.map (w'.valuation M).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP n⟩, rfl⟩
  have h := map_commutes_aeval_shift (w'.valuation M).integer.subtype (fun k => ⟨a k, ha k⟩) P'
  rw [show (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) = fun k =>
    MvPolynomial.X k + MvPolynomial.C ((w'.valuation M).integer.subtype ⟨a k, ha k⟩) from rfl, ← h,
    MvPolynomial.coeff_map]
  exact (((MvPolynomial.aeval fun k => MvPolynomial.X k +
    MvPolynomial.C (⟨a k, ha k⟩ : (w'.valuation M).integer)) P').coeff s).2

private lemma eval2_aeval_commute_valuation_height_bounds_5_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (v : Fin 2 → S)
    (g : Fin 2) (c : Polynomial R) :
    MvPolynomial.eval₂ f v (Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) R) c) =
      (c.map f).eval (v g) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma valuation_bound_aeval_coeff {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (g : Fin 2) (c : Polynomial M)
    (hc : ∀ k, w'.valuation M (c.coeff k) ≤ 1) (s : Fin 2 →₀ ℕ) :
    w'.valuation M ((Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M) c).coeff s) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
  refine Valuation.map_sum_le _ fun n _ => ?_
  rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, smul_eq_mul]
  split_ifs <;> simp [hc]

open Classical in
theorem valuation_lower_bound_main_valuation_height_bounds_5_3 (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, period_pair_matches_invariants ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_q_pow_le_rho : ρ ≠ 0) (l : ℕ) (hl : l.Prime)
    (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (incl_mem : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = std_add_char_zmod p)
    (preservation : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → perm_preserves_agreement_sets A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_j_invariant_ratio τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ : valuation_log_at q ϖ = 1)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : j_invariant_variant (W s) = 0 ∨ j_invariant_variant (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (h_tendsto_5 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (h_perm_preserves_agr : perm_preserves_agreement_sets A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (sieve_bound : ιM j₀ = modular_j_invariant_ratio (τ₀ g))
    (h_indexed_bound : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (weber_function_value k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_x_nonneg : perm_preserves_agreement_sets X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_lattice_approx_conclusion : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀))
    (hgen : j_invariant_variant (W g) ≠ 0 ∧ j_invariant_variant (W g) ≠ 1728 ∧ valuation_log_at q (j_invariant_variant (W g)) = 0 ∧
      valuation_log_at q (j_invariant_variant (W g) - 1728) = 0)
    (h_approx_bound_6 : w'.valuation M ((algebraMap L M (algebraMap K L (j_invariant_variant (W g))) - j₀) ^ 2) ≤
      w'.valuation M (algebraMap L M (algebraMap K L ϖ))) :
    (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ valuation_log_at w ρ := by
  have hwq : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have q_expansion_remainder : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have aeval_lift_eq_cons_derivations : ∀ x : K, w'.valuation M (algebraMap L M (algebraMap K L x)) =
      (q.valuation K x ^ q.asIdeal.ramificationIdx' w.asIdeal) ^ w.asIdeal.ramificationIdx' w'.asIdeal := by
    intro x
    rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w]
  have hunit : ∀ x : K, x ≠ 0 → valuation_log_at q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := by
    intro x hx h
    rw [aeval_lift_eq_cons_derivations, valuation_eq_one_of_indicator_zero hx h, one_pow, one_pow]
  set product_over_columns_group_permutation_cost_bounds := algebraMap L M (algebraMap K L (j_invariant_variant (W g))) with hxg
  have hxu : w'.valuation M product_over_columns_group_permutation_cost_bounds = 1 := hunit _ hgen.1 hgen.2.2.1
  have h_valuation_eq_one : w'.valuation M (product_over_columns_group_permutation_cost_bounds - 1728) = 1 := by
    have h := hunit _ (sub_ne_zero.2 hgen.2.1) hgen.2.2.2
    rwa [map_sub, map_sub, map_ofNat, map_ofNat] at h
  have h_varpi_ne_zero : ϖ ≠ 0 := by
    rintro rfl
    simp [valuation_log_at] at hϖ
  have max_image_witness : q.valuation K ϖ = WithZero.exp (-1) := by
    have h0 : q.valuation K ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 h_varpi_ne_zero
    rw [← WithZero.exp_log h0]
    unfold valuation_log_at at hϖ
    congr 1
    omega
  have h_val_lt_one_10 : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
    rw [aeval_lift_eq_cons_derivations, max_image_witness]
    have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have hdiff : w'.valuation M (product_over_columns_group_permutation_cost_bounds - j₀) < 1 := by
    have h2 : w'.valuation M (product_over_columns_group_permutation_cost_bounds - j₀) ^ 2 < 1 := by
      rw [← map_pow]
      exact h_approx_bound_6.trans_lt h_val_lt_one_10
    by_contra independent_on_Z
    exact absurd h2 (not_lt.2 (one_le_pow₀ (not_lt.1 independent_on_Z)))
  have h_val_j0_eq_one : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1 := by
    have e₁ : j₀ = product_over_columns_group_permutation_cost_bounds - (product_over_columns_group_permutation_cost_bounds - j₀) := by ring
    have e₂ : j₀ - 1728 = (product_over_columns_group_permutation_cost_bounds - 1728) - (product_over_columns_group_permutation_cost_bounds - j₀) := by ring
    constructor
    · rw [e₁, Valuation.map_sub_eq_of_lt_left _ (by rw [hxu]; exact hdiff), hxu]
    · rw [e₂, Valuation.map_sub_eq_of_lt_left _ (by rw [h_valuation_eq_one]; exact hdiff), h_valuation_eq_one]
  obtain ⟨Q, eval_zero_iff, h_witness_exists, h_val_le_one, htP, bounded_integral_power_and_root, hbound⟩ := isogeny_height_bound_main_valuation_height_bounds_5_3 hT ι p hp W hΔ e he τ hτ
    hR ψ hψ ρ hρ l hl h_norm_bound_5 ring_equiv_mul_div_identity ιM incl_mem hζ preservation q hq w hw w' hw' s g hsg hjs τ₀ h_tendsto_5 A₀ hA₀ h_perm_preserves_agr j₀ sieve_bound
    h_indexed_bound X₀ h_x_nonneg K₀ h_lattice_approx_conclusion h_val_j0_eq_one
  have h_tau0_nonneg : ∀ _ : Fin 2, modular_j_invariant_ratio (τ₀ g) ≠ 0 ∧ modular_j_invariant_ratio (τ₀ g) ≠ 1728 := by
    intro _
    rw [← sieve_bound]
    have a₀ : j₀ ≠ 0 := fun h => by
      have h' := h_val_j0_eq_one.1
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    have a₁ : j₀ - 1728 ≠ 0 := fun h => by
      have h' := h_val_j0_eq_one.2
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    refine ⟨(map_ne_zero ιM).2 a₀, fun h => a₁ (ιM.injective ?_)⟩
    rw [map_sub, h, map_ofNat, sub_self, map_zero]
  set φ : Polynomial M →+* MvPolynomial (Fin 2) M :=
    (Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M)).toRingHom with hφ
  set Q' := Q.map φ with hQ'
  have h_nat_degree_4 : Q'.Monic := h_witness_exists.map φ
  have total_coeff_degree : Q'.natDegree = Q.natDegree := h_witness_exists.natDegree_map φ
  have hcoeff : ∀ i, Q'.coeff i = Polynomial.aeval (MvPolynomial.X g : MvPolynomial (Fin 2) M) (Q.coeff i) :=
    fun i => Polynomial.coeff_map _ _
  set x : Fin 2 → M := fun k => if k = g then product_over_columns_group_permutation_cost_bounds else j₀ with hx
  have ideal_restriction_norm_bound : ∀ i (t : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C ((fun _ => j₀) k)) (Q'.coeff i)).coeff t ≠ 0 →
        (Q'.natDegree - i) * (N * K₀) ≤ t 0 + t 1 := by
    intro i t ht
    by_contra hlt
    apply ht
    apply ιM.injective
    rw [map_zero, ← MvPolynomial.coeff_map, map_commutes_aeval_shift]
    simp only [sieve_bound]
    refine aeval_shift_vanishing_coeffs hT _ (fun _ => τ₀ g) h_tau0_nonneg _ ?_ t (not_le.1 hlt)
    obtain ⟨C, δ, hδ, hb⟩ := hbound i
    refine ⟨C, δ, hδ, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    rw [hcoeff, MvPolynomial.eval_map, eval2_aeval_commute_valuation_height_bounds_5_2, total_coeff_degree]
    obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
    · exact hb z₁ ε hε h₁
    · exact hb z₂ ε hε h₂
  have h_eval_zero : (Q'.map (MvPolynomial.eval x)).eval (algebraMap L M ρ * eval_zero_iff) = 0 := by
    rw [hQ', Polynomial.map_map]
    convert bounded_integral_power_and_root using 3
    ext c
    · simp [φ, MvPolynomial.eval]
    · simp only [φ, MvPolynomial.eval]
      simp
      rw [hx]
      exact (ite_eq_left_iff.2 fun h => absurd rfl h).trans hxg
  have h_eval_bound_2 : algebraMap L M ρ ≠ 0 := (map_ne_zero _).2 h_q_pow_le_rho
  have eval_nonzero_5 : eval_zero_iff ≠ 0 := by
    rintro rfl
    simp at htP
  have h_map_ne_zero_4 : algebraMap L M (algebraMap K L ϖ) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 h_varpi_ne_zero)
  have key := valuation_weighted_inequality_valuation_height_bounds_5 hT.root_bound_axiom w' (N * K₀) (fun _ => j₀) x Q' (algebraMap L M ρ * eval_zero_iff) h_nat_degree_4
    (fun k => ⟨h_val_j0_eq_one.1.le, by simp only [hx]; split_ifs <;> simp [hxu, h_val_j0_eq_one.1]⟩)
    (fun i t => aeval_shift_coeff_valuation_bound w' (Q'.coeff i)
      (fun t' => by rw [hcoeff]; exact valuation_bound_aeval_coeff w' g _ (h_val_le_one i) t')
      (fun _ => j₀) (fun _ => h_val_j0_eq_one.1.le) t)
    ideal_restriction_norm_bound h_eval_zero _ h_map_ne_zero_4
    (fun k => by
      simp only [hx]
      split_ifs
      · exact h_approx_bound_6
      · simp)
    (mul_ne_zero h_eval_bound_2 eval_nonzero_5)
  have hy : valuation_log_at w' (algebraMap L M ρ * eval_zero_iff) = valuation_log_at w' (algebraMap L M ρ) := by
    simp only [valuation_log_at, Valuation.map_mul, htP, mul_one]
  rw [hy, valuation_comap_scaling w w' hw' (algebraMap K L ϖ), valuation_comap_scaling w w' hw' ρ,
    valuation_comap_scaling q w hw ϖ, hϖ] at key
  have he₂ : (0 : ℝ) < w'.asIdeal.ramificationIdx (𝓞 L) := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal w'.asIdeal w.ne_bot]
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  push_cast at key
  have h₂ : (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) ≤ 2 * valuation_log_at w ρ := by
    refine le_of_mul_le_mul_left ?_ he₂
    linarith
  have h₀ : 0 ≤ (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) := by positivity
  linarith

end valuation_height_bounds_4
