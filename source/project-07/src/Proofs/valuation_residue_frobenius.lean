module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups WithZero

private lemma residue_is_zero_iff_val_lt_one {R : Type} [Field R] (v : Valuation R ℤᵐ⁰)
    (a : v.valuationSubring) :
    IsLocalRing.residue v.valuationSubring a = 0 ↔ v a < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private lemma residue_field_char_p_valuation_height_bounds_5 {R : Type} [Field R] (v : Valuation R ℤᵐ⁰) {l : ℕ} (hl : l.Prime)
    (v_eval_ratio_eq : v (l : R) < 1) : CharP (IsLocalRing.ResidueField v.valuationSubring) l := by
  rw [CharP.charP_iff_prime_eq_zero hl]
  have h := (residue_is_zero_iff_val_lt_one v (l : v.valuationSubring)).2 (by simpa using v_eval_ratio_eq)
  simpa using h

private lemma polynomial_map_preservation {k : Type} [CommRing k] {l : ℕ} [CharP k l] (F : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2) :
    F.map (Int.castRingHom k) = -(X ^ l - X) ^ 2 := by
  have : Int.castRingHom k = (ZMod.castHom (dvd_refl l) k).comp (Int.castRingHom (ZMod l)) :=
    RingHom.ext_int _ _
  rw [this, ← Polynomial.map_map, hF]
  simp

private lemma valuation_root_approximation_valuation_height_bounds_5_2 {R : Type} [Field R] (v : Valuation R ℤᵐ⁰) {l : ℕ} (hl : l.Prime)
    (v_eval_ratio_eq : v (l : R) < 1) (F : ℤ[X]) (hF : F.map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2)
    (S : Multiset v.valuationSubring) (hS0 : S ≠ 0)
    (hS : F.map (Int.castRingHom v.valuationSubring) = -(S.map fun s => X - C s).prod)
    (x : v.valuationSubring) :
    ∃ s ∈ S, v ((x - s : v.valuationSubring) : R) ^ 2 ≤
      v (((F.map (Int.castRingHom v.valuationSubring)).eval x : v.valuationSubring) : R) := by
  classical
  have := residue_field_char_p_valuation_height_bounds_5 v hl v_eval_ratio_eq
  set res := IsLocalRing.residue v.valuationSubring with hres
  have h_main_bound : ((S.map res).map fun a => X - C a).prod = (X ^ l - X) ^ 2 := by
    have h1 := congrArg (Polynomial.map res) hS
    rw [Polynomial.map_map,
      (RingHom.ext_int _ _ : res.comp (Int.castRingHom v.valuationSubring) = Int.castRingHom _),
      polynomial_map_preservation F hF, Polynomial.map_neg, Polynomial.map_multiset_prod, Multiset.map_map,
      neg_inj] at h1
    rw [h1, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ => ?_
    simp
  have h_factorization_8 : (S.filter fun a => res x = res a).card ≤ 2 := by
    rw [← Multiset.count_map (⇑res) S (res x), ← Polynomial.roots_multiset_prod_X_sub_C (S.map res),
      h_main_bound, Polynomial.count_roots]
    have hsep : (X ^ l - X : Polynomial (IsLocalRing.ResidueField v.valuationSubring)).Separable :=
      galois_poly_separable l l dvd_rfl
    rw [pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero hsep.ne_zero hsep.ne_zero)]
    have := Polynomial.rootMultiplicity_le_one_of_separable hsep (res x)
    omega
  set f : v.valuationSubring → ℤᵐ⁰ := fun s => v ((x - s : v.valuationSubring) : R) with hf
  have H_product_rule : v (((F.map (Int.castRingHom v.valuationSubring)).eval x : v.valuationSubring) : R) =
      (S.map f).prod := by
    rw [hS, eval_neg, eval_multiset_prod, Multiset.map_map]
    have : (((-(S.map (eval x ∘ fun s => X - C s)).prod : v.valuationSubring)) : R) =
        -(v.valuationSubring.subtype (S.map (eval x ∘ fun s => X - C s)).prod) := rfl
    rw [this, Valuation.map_neg, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun s _ => by simp [hf]
  obtain ⟨s₀, hs₀, exists_orthogonal_nilpotent_element⟩ := S.toFinset.exists_min_image f (by simpa using hS0)
  rw [Multiset.mem_toFinset] at hs₀
  refine ⟨s₀, hs₀, ?_⟩
  rw [H_product_rule, ← Multiset.filter_add_not (fun a => res x = res a) S, Multiset.map_add,
    Multiset.prod_add]
  have padic_val_bound : f s₀ ≤ 1 := (x - s₀).2
  have house_one_le_one_house_function_and_theta_polynomials : ((S.filter fun a => ¬ res x = res a).map f).prod = 1 := by
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    rw [Multiset.mem_filter] at ha
    refine le_antisymm (x - a).2 (not_lt.1 fun hlt => ha.2 ?_)
    have := (residue_is_zero_iff_val_lt_one v (x - a)).2 hlt
    rw [map_sub, sub_eq_zero] at this
    exact this
  rw [house_one_le_one_house_function_and_theta_polynomials, mul_one]
  calc f s₀ ^ 2 ≤ f s₀ ^ (S.filter fun a => res x = res a).card :=
        pow_le_pow_right_of_le_one' padic_val_bound h_factorization_8
    _ = f s₀ ^ ((S.filter fun a => res x = res a).map f).card := by rw [Multiset.card_map]
    _ ≤ _ := Multiset.pow_card_le_prod fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
        exact exists_orthogonal_nilpotent_element a (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_filter ha))

private lemma valuation_composition_exponent {K L M : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field M] [NumberField M] [Algebra L M]
    (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M))
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x : K,
      w'.valuation M (algebraMap L M (algebraMap K L x)) = q.valuation K x ^ e := by
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  refine ⟨q.asIdeal.ramificationIdx' w.asIdeal * w.asIdeal.ramificationIdx' w'.asIdeal,
    mul_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ q.ne_bot)
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ w.ne_bot), fun x => ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w,
    pow_mul]

private lemma residue_field_frobenius {K : Type} [Field K] [NumberField K] {l : ℕ} (hl : l.Prime)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (x : (q.valuation K).valuationSubring) :
    IsLocalRing.residue _ x ^ l = IsLocalRing.residue _ x := by
  obtain ⟨a, ha⟩ := q.exists_valuation_sub_lt_of_integer (K := K) x.2 1
  let b : (q.valuation K).valuationSubring := ⟨algebraMap (𝓞 K) K a, q.valuation_le_one a⟩
  have h1 : IsLocalRing.residue _ b = IsLocalRing.residue _ x := by
    rw [← sub_eq_zero, ← map_sub, residue_is_zero_iff_val_lt_one]
    simpa using ha
  have : q.asIdeal.IsMaximal := q.isMaximal
  have hfin : Nat.card (𝓞 K ⧸ q.asIdeal) = l := by
    rw [← hq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ q.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hfin]; exact hl.ne_zero)
  have : Fintype (𝓞 K ⧸ q.asIdeal) := Fintype.ofFinite _
  have house_pow_le_pow_house : Ideal.Quotient.mk q.asIdeal (a ^ l) = Ideal.Quotient.mk q.asIdeal a := by
    rw [map_pow, ← hfin, Nat.card_eq_fintype_card]
    let := Ideal.Quotient.field q.asIdeal
    exact FiniteField.pow_card (Ideal.Quotient.mk q.asIdeal a)
  have hmem : a ^ l - a ∈ q.asIdeal := Ideal.Quotient.eq.1 house_pow_le_pow_house
  have h2 : IsLocalRing.residue _ b ^ l = IsLocalRing.residue _ b := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, residue_is_zero_iff_val_lt_one]
    have := (q.valuation_lt_one_iff_mem (K := K) (a ^ l - a)).2 hmem
    simpa [b] using this
  rw [← h1, h2]

private lemma ring_hom_eval_commute {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (F : ℤ[X])
    (a : A) : g ((F.map (Int.castRingHom A)).eval a) = (F.map (Int.castRingHom B)).eval (g a) := by
  rw [eval_map, eval_map, hom_eval₂, RingHom.ext_int (g.comp _) (Int.castRingHom B)]

private lemma prime_has_valuation_lt_one {K : Type} [Field K] [NumberField K] {l : ℕ}
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l) :
    q.valuation K (l : K) < 1 := by
  have := (q.valuation_lt_one_iff_mem (K := K) (l : 𝓞 K)).2
    (by simpa [hq] using Ideal.absNorm_mem q.asIdeal)
  simpa using this

private lemma valuation_of_special_poly_lt_one {K : Type} [Field K] [NumberField K] {l : ℕ} (hl : l.Prime)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l) (F : ℤ[X])
    (hF : F.map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2) (j : K) (hj : q.valuation K j ≤ 1) :
    q.valuation K ((F.map (Int.castRingHom K)).eval j) < 1 := by
  have := residue_field_char_p_valuation_height_bounds_5 _ hl (prime_has_valuation_lt_one q hq)
  let x : (q.valuation K).valuationSubring := ⟨j, hj⟩
  have hres : IsLocalRing.residue _ ((F.map (Int.castRingHom _)).eval x) = 0 := by
    rw [ring_hom_eval_commute, polynomial_map_preservation F hF]
    simp [residue_field_frobenius hl q hq x]
  have e : (((F.map (Int.castRingHom _)).eval x : (q.valuation K).valuationSubring) : K) =
      (F.map (Int.castRingHom K)).eval j :=
    ring_hom_eval_commute (q.valuation K).valuationSubring.subtype F x
  rw [← e]
  exact (residue_is_zero_iff_val_lt_one _ _).1 hres

private lemma valuation_bounded_by_uniformizer {K : Type} [Field K] [NumberField K]
    (q : HeightOneSpectrum (𝓞 K)) {ϖ : K} (hϖ : valuation_log_at q ϖ = 1) {y : K}
    (hy : q.valuation K y < 1) : q.valuation K y ≤ q.valuation K ϖ := by
  unfold valuation_log_at at hϖ
  have h0 : q.valuation K ϖ ≠ 0 := by
    intro h
    rw [h, WithZero.log_zero] at hϖ
    simp at hϖ
  have h_valuation_eq : q.valuation K ϖ = WithZero.exp (-1) := by
    rw [← WithZero.exp_log h0]
    congr 1
    omega
  rcases eq_or_ne (q.valuation K y) 0 with h | h
  · rw [h]
    exact zero_le
  rw [h_valuation_eq, ← WithZero.exp_log h, WithZero.exp_le_exp]
  have : WithZero.log (q.valuation K y) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log h]
    simpa using hy
  omega

private lemma root_of_modular_polynomial_is_j_invariant (last_component_2 : j_invariant_surjective_equiv) {l : ℕ} (hl : l.Prime) (F : ℤ[X])
    (hF : ∀ (τ : ℍ) (pt : ℕ × ℕ × ℕ → ℍ),
      (∀ x ∈ factorization_triples l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) →
      (F.map (Int.castRingHom ℂ)).eval (modular_j_invariant_ratio τ) = ∏ x ∈ factorization_triples l, (modular_j_invariant_ratio τ - modular_j_invariant_ratio (pt x)))
    (z : ℂ) (hz : (F.map (Int.castRingHom ℂ)).eval z = 0) :
    ∃ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l ∧ perm_preserves_agreement_sets A τ₀ τ₀ ∧ modular_j_invariant_ratio τ₀ = z := by
  obtain ⟨τ, rfl⟩ := last_component_2.1 z
  let pt : ℕ × ℕ × ℕ → ℍ := fun x => ofComplex ((x.1 * τ + x.2.1) / x.2.2)
  have hpos : ∀ x ∈ factorization_triples l, 0 < x.1 ∧ 0 < x.2.2 ∧ x.1 * x.2.2 = l := by
    intro x hx
    simp only [factorization_triples, Finset.mem_filter] at hx
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, by omega, hx.2.1⟩
    rw [h, zero_mul] at hx
    exact hl.ne_zero hx.2.1.symm
  have existence_special_eigenvector : ∀ x ∈ factorization_triples l, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2 := by
    intro x hx
    obtain ⟨ha, hd, -⟩ := hpos x hx
    have hasFDeriv_im_of_hasDerivAt : 0 < (((x.1 : ℂ) * τ + x.2.1) / x.2.2).im := by
      simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re, coe_im,
        Complex.natCast_im, coe_re, zero_mul, add_zero]
      positivity
    simp only [pt]
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
  rw [hF τ pt existence_special_eigenvector] at hz
  obtain ⟨x, hx, hx0⟩ := Finset.prod_eq_zero_iff.1 hz
  obtain ⟨g, hg⟩ := (last_component_2.2 τ (pt x)).1 (sub_eq_zero.1 hx0)
  obtain ⟨ha, hd, block_sign_matrix⟩ := hpos x hx
  have det_bound_divisibility : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  have hden : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp only [Fin.isValue, Complex.add_im, Complex.mul_im, Complex.intCast_re, coe_im,
      Complex.intCast_im, coe_re, zero_mul, add_zero, Complex.zero_im, mul_eq_zero,
      Int.cast_eq_zero, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at h1 h2
    rcases h1 with h1 | h1
    · rw [h1] at h2 det_bound_divisibility
      have h3 : g.1 1 1 = 0 := by simpa using h2
      rw [h3] at det_bound_divisibility
      simp at det_bound_divisibility
    · exact τ.im_pos.ne' h1
  have hσ : ((pt x : ℍ) : ℂ) * ((g.1 1 0 : ℂ) * τ + g.1 1 1) = g.1 0 0 * τ + g.1 0 1 := by
    have den_le_n : (τ : ℂ) * g.1 1 0 + g.1 1 1 ≠ 0 := by rwa [mul_comm]
    rw [← hg, coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    field_simp
  have card_bound_8 : (x.2.2 : ℂ) * (pt x : ℂ) = x.1 * τ + x.2.1 := by
    have moller_character_formula : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [existence_special_eigenvector x hx]
    field_simp
  refine ⟨pt x, !![(x.1 : ℤ) * g.1 1 1 - x.2.1 * g.1 1 0, x.2.1 * g.1 0 0 - x.1 * g.1 0 1;
    -(x.2.2 * g.1 1 0), x.2.2 * g.1 0 0], ?_, ⟨?_, ?_⟩, (sub_eq_zero.1 hx0).symm⟩
  · rw [Matrix.det_fin_two_of]
    have : ((x.1 : ℤ) * x.2.2) = l := by exact_mod_cast block_sign_matrix
    linear_combination ((x.1 : ℤ) * x.2.2) * det_bound_divisibility + this
  · rw [Matrix.det_fin_two_of]
    have : ((x.1 : ℤ) * x.2.2) = l := by exact_mod_cast block_sign_matrix
    have : (0 : ℤ) < l := by exact_mod_cast hl.pos
    nlinarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination (x.1 : ℂ) * hσ - ((g.1 0 0 : ℂ) - g.1 1 0 * (pt x : ℂ)) * card_bound_8

theorem valuation_bound_for_j_invariant_difference (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (l : ℕ) (hl : l.Prime)
    (h_norm_bound_5 : 5 ≤ l) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (incl_mem : ιM.comp (algebraMap L M) = ι)
    (preservation : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → perm_preserves_agreement_sets A τ₀ τ₀ →
      ∃ x : M, ιM x = modular_j_invariant_ratio τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ : valuation_log_at q ϖ = 1) (j : K)
    (hj : j = 0 ∨ j = 1728 ∨ (valuation_log_at q j = 0 ∧ valuation_log_at q (j - 1728) = 0)) :
    ∃ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A.det = l ∧ perm_preserves_agreement_sets A τ₀ τ₀ ∧
      ιM j₀ = modular_j_invariant_ratio τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L j) - j₀) ^ 2) ≤ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) := by
  classical
  obtain ⟨F, total_coeff_degree, hlead, infimum_related_value, h_dual_compat⟩ := hT.pocklington_condition l hl
  obtain ⟨e, he, complex_sign_to_zmod2⟩ := valuation_composition_exponent q w hw w' hw'
  set v := w'.valuation M with boolean_component_weight
  set ψ : K →+* M := (algebraMap L M).comp (algebraMap K L) with hψ
  have hj1 : q.valuation K j ≤ 1 := by
    rcases hj with rfl | rfl | ⟨hj0, -⟩
    · simp
    · have := q.valuation_le_one (K := K) (1728 : 𝓞 K)
      exact_mod_cast this
    · unfold valuation_log_at at hj0
      rcases eq_or_ne (q.valuation K j) 0 with h | h
      · rw [h]
        exact zero_le
      rw [← WithZero.exp_log h, neg_eq_zero.1 hj0, WithZero.exp_zero]
  have h_scaled_product_cont := valuation_bounded_by_uniformizer q hϖ (valuation_of_special_poly_lt_one hl q hq F infimum_related_value j hj1)
  have v_eval_ratio_eq : v (l : M) < 1 := by
    have h := complex_sign_to_zmod2 (l : K)
    simp only [map_natCast] at h
    rw [boolean_component_weight, h]
    have hlt := prime_has_valuation_lt_one q hq
    exact lt_of_le_of_lt (pow_le_pow_right_of_le_one' hlt.le (Nat.one_le_iff_ne_zero.2 he))
      (by simpa using hlt)
  have h_j_bound : v (ψ j) ≤ 1 := by
    rw [boolean_component_weight, hψ, RingHom.comp_apply, complex_sign_to_zmod2]
    exact pow_le_one' hj1 e
  have h_boolean_weight : v ((F.map (Int.castRingHom M)).eval (ψ j)) ≤ v (ψ ϖ) := by
    rw [← ring_hom_eval_commute ψ F j, boolean_component_weight, hψ, RingHom.comp_apply, RingHom.comp_apply, complex_sign_to_zmod2, complex_sign_to_zmod2]
    exact pow_le_pow_left' h_scaled_product_cont e
  set type_d := F.map (Int.castRingHom ℂ) with hFc
  have leading_coeff_eq_3 : type_d.leadingCoeff = -1 := by
    rw [hFc, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by simp [hlead]), hlead]
    simp
  have nat_degree_eq_2 : type_d.natDegree = 2 * l := by
    rw [hFc, natDegree_map_of_leadingCoeff_ne_zero _ (by simp [hlead]), total_coeff_degree]
  have h_proj_ne_zero : type_d ≠ 0 := fun h => by simp [h] at leading_coeff_eq_3
  have bounded_integral_power_and_root : ∀ z ∈ type_d.roots, ∃ y : v.valuationSubring, ιM y = z := by
    intro z hz
    rw [mem_roots h_proj_ne_zero, IsRoot.def] at hz
    obtain ⟨τ₀, A, hA, hC, hτ⟩ := root_of_modular_polynomial_is_j_invariant hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding hl F h_dual_compat z hz
    obtain ⟨m, hm⟩ := preservation τ₀ A hA hC
    have hm0 : (F.map (Int.castRingHom M)).eval m = 0 := by
      apply ιM.injective
      rw [ring_hom_eval_commute, hm, hτ, map_zero, ← hz]
    have hint : IsIntegral ℤ m := by
      refine ⟨-F, ?_, ?_⟩
      · rw [Monic, leadingCoeff_neg, hlead, neg_neg]
      · rw [eval₂_neg, algebraMap_int_eq, ← eval_map, hm0, neg_zero]
    have hm1 : v m ≤ 1 := w'.valuation_le_one (K := M) (⟨m, hint⟩ : 𝓞 M)
    exact ⟨⟨m, hm1⟩, hm.trans hτ⟩
  let g : ℂ → v.valuationSubring := fun z =>
    if h : ∃ y : v.valuationSubring, ιM y = z then h.choose else 0
  have hg : ∀ z ∈ type_d.roots, ιM (g z) = z := fun z hz => by
    have h := bounded_integral_power_and_root z hz
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec
  set S := type_d.roots.map g with h_s_def_3
  have h_map_eq_roots : S.map (fun s : v.valuationSubring => ιM (s : M)) = type_d.roots := by
    rw [h_s_def_3, Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id type_d.roots]
    exact Multiset.map_congr rfl fun z hz => hg z hz
  have hS : F.map (Int.castRingHom v.valuationSubring) = -(S.map fun s => X - C s).prod := by
    apply Polynomial.map_injective (ιM.comp v.valuationSubring.subtype)
      (ιM.injective.comp Subtype.val_injective)
    rw [Polynomial.map_map, RingHom.ext_int
        ((ιM.comp v.valuationSubring.subtype).comp (Int.castRingHom _)) (Int.castRingHom ℂ), ← hFc,
      Polynomial.map_neg, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := type_d)
      IsAlgClosed.card_roots_eq_natDegree, leading_coeff_eq_3, ← h_map_eq_roots, Multiset.map_map]
    rw [map_neg, map_one, neg_one_mul]
    congr 2
    exact Multiset.map_congr rfl fun s _ => by simp
  have hS0 : S ≠ 0 := by
    intro h
    have := congrArg Multiset.card h
    rw [h_s_def_3, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, nat_degree_eq_2] at this
    simp only [Multiset.card_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      at this
    exact hl.ne_zero this
  obtain ⟨s, hs, hle⟩ := valuation_root_approximation_valuation_height_bounds_5_2 v hl v_eval_ratio_eq F infimum_related_value S hS0 hS ⟨ψ j, h_j_bound⟩
  have eval_idem_proj_zero : type_d.eval (ιM s) = 0 := by
    have : ιM s ∈ type_d.roots :=
      h_map_eq_roots ▸ Multiset.mem_map_of_mem (fun s : v.valuationSubring => ιM (s : M)) hs
    exact (mem_roots h_proj_ne_zero).1 this
  obtain ⟨τ₀, A, hA, hC, hτ⟩ := root_of_modular_polynomial_is_j_invariant hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding hl F h_dual_compat (ιM s) eval_idem_proj_zero
  refine ⟨τ₀, A, s, hA, hC, hτ.symm, ?_⟩
  have e1 : (((F.map (Int.castRingHom _)).eval (⟨ψ j, h_j_bound⟩ : v.valuationSubring) :
      v.valuationSubring) : M) = (F.map (Int.castRingHom M)).eval (ψ j) :=
    ring_hom_eval_commute v.valuationSubring.subtype F _
  rw [e1] at hle
  rw [map_pow]
  exact hle.trans h_boolean_weight

end valuation_height_bounds_4
