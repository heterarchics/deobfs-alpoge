import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace transcendental_rational_function_valuation
open Polynomial IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def valuation_tight_bound_equiv (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : RatFunc k ≃ₐ[k] L :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq htop).trans topEquiv)

theorem rational_function_equiv_sends_X_to_t (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    valuation_tight_bound_equiv t ht htop RatFunc.X = t := by
  simp [valuation_tight_bound_equiv, RatFunc.algEquivOfTranscendental_X]

theorem eval_map_eq_aeval_transcendental_rational_function_valuation (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (q : k[X]) :
    valuation_tight_bound_equiv t ht htop (algebraMap k[X] (RatFunc k) q) = aeval t q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := (Polynomial.aeval_algHom_apply (valuation_tight_bound_equiv t ht htop).toAlgHom RatFunc.X q).symm
  simpa [rational_function_equiv_sends_X_to_t] using h

theorem aeval_ne_zero_of_transcendental {t : L} (ht : Transcendental k t) {q : k[X]} (hq : q ≠ 0) :
    aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩

def triv_sq_zero_ext_pair (t : L) : TrivSqZeroExt L L := TrivSqZeroExt.inl t + TrivSqZeroExt.inr t

theorem fst_aeval_triv_sq_zero_ext_pair (t : L) (q : k[X]) : (aeval (triv_sq_zero_ext_pair t) q).fst = aeval t q := by
  have h := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom k L L) (triv_sq_zero_ext_pair t) q
  simpa [triv_sq_zero_ext_pair] using h.symm

theorem isUnit_aeval_triv_sq_zero_ext_pair {t : L} (ht : Transcendental k t) (y : nonZeroDivisors k[X]) :
    IsUnit (aeval (triv_sq_zero_ext_pair t) (y : k[X])) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_aeval_triv_sq_zero_ext_pair, isUnit_iff_ne_zero]
  exact aeval_ne_zero_of_transcendental ht (nonZeroDivisors.coe_ne_zero y)

def teichmuller_product (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : L →ₐ[k] TrivSqZeroExt L L :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (isUnit_aeval_triv_sq_zero_ext_pair ht)).comp (valuation_tight_bound_equiv t ht htop).symm.toAlgHom

theorem fst_alg_hom_to_triv_sq_zero_ext (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : L) :
    (teichmuller_product t ht htop x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k L L).comp (IsLocalization.liftAlgHom
      (M := nonZeroDivisors k[X]) (S := RatFunc k) (isUnit_aeval_triv_sq_zero_ext_pair ht)) =
      (valuation_tight_bound_equiv t ht htop).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors k[X])
    apply Polynomial.algHom_ext
    change (IsLocalization.lift (isUnit_aeval_triv_sq_zero_ext_pair ht) (algebraMap k[X] (RatFunc k) X)).fst =
      valuation_tight_bound_equiv t ht htop (algebraMap k[X] (RatFunc k) X)
    rw [IsLocalization.lift_eq, eval_map_eq_aeval_transcendental_rational_function_valuation]
    exact fst_aeval_triv_sq_zero_ext_pair (k := k) t X
  have h2 := congrArg (fun φ : RatFunc k →ₐ[k] L => φ ((valuation_tight_bound_equiv t ht htop).symm x)) h
  simpa [teichmuller_product] using h2

theorem alg_hom_maps_t_to_pair (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    teichmuller_product t ht htop t = triv_sq_zero_ext_pair t := by
  have h : (valuation_tight_bound_equiv t ht htop).symm t = algebraMap k[X] (RatFunc k) X := by
    rw [AlgEquiv.symm_apply_eq, eval_map_eq_aeval_transcendental_rational_function_valuation, aeval_X]
  change IsLocalization.lift (isUnit_aeval_triv_sq_zero_ext_pair ht) ((valuation_tight_bound_equiv t ht htop).symm t) = _
  rw [h, IsLocalization.lift_eq]
  exact aeval_X _

def shift_deriv (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : Derivation k L L :=
  Derivation.mk' (((TrivSqZeroExt.sndHom L L).restrictScalars k).comp
    (teichmuller_product t ht htop).toLinearMap) (by
      intro a b
      simp [TrivSqZeroExt.snd_mul, fst_alg_hom_to_triv_sq_zero_ext, mul_comm])

theorem derivation_sends_t_to_t (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : shift_deriv t ht htop t = t := by
  simp [shift_deriv, alg_hom_maps_t_to_pair, triv_sq_zero_ext_pair]

end transcendental_rational_function_valuation

namespace transcendental_rational_function_valuation
open Polynomial IntermediateField bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem gamma_eq_one_of_val_eq_zero {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, not_false_eq_true, dif_neg, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem valuation_embedding_unit {u : Valuation L Γ} (hu : theory_with_continuous_lub k u) {c : k} (hc : c ≠ 0) :
    u (algebraMap k L c) = 1 :=
  gamma_eq_one_of_val_eq_zero (by simpa using hc) (hu.1 _) (hu.2 c)

theorem valuation_of_scalar_le_one_transcendental_rational_function_valuation {u : Valuation L Γ} (hu : theory_with_continuous_lub k u) (c : k) :
    u (algebraMap k L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_embedding_unit hu hc).le

theorem valuation_aeval_le_one_transcendental_rational_function_valuation {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) (q : k[X]) : u (aeval z q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hk _) (pow_le_one' hz i)

theorem valuation_aeval_le_power {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : 1 ≤ u z) {q : k[X]} {m : ℕ} (hq : q.natDegree ≤ m) :
    u (aeval z q) ≤ u z ^ m := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  calc u (algebraMap k L (q.coeff i)) * u z ^ i ≤ 1 * u z ^ m :=
        mul_le_mul' (hk _) (pow_le_pow_right₀ hz (by omega))
    _ = u z ^ m := one_mul _

theorem valuation_aeval_eq_power_of_degree {u : Valuation L Γ} (hu : theory_with_continuous_lub k u) {z : L} (hz : 1 < u z)
    {q : k[X]} (hq : q ≠ 0) : u (aeval z q) = u z ^ q.natDegree := by
  have hk := valuation_of_scalar_le_one_transcendental_rational_function_valuation (k := k) hu
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have htop : u (aeval z (C q.leadingCoeff * X ^ q.natDegree)) = u z ^ q.natDegree := by
    rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, valuation_embedding_unit hu hlc, one_mul]
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · rw [← htop, ← eraseLead_add_C_mul_X_pow q]
    rw [eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_left (by omega)]
    simp [h]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    rw [map_add, u.map_add_eq_of_lt_right, htop]
    rw [htop]
    calc u (aeval z q.eraseLead) ≤ u z ^ (q.natDegree - 1) :=
          valuation_aeval_le_power hk hz.le (eraseLead_natDegree_le q)
      _ < u z ^ q.natDegree := pow_lt_pow_right₀ hz (by omega)

theorem valuation_coprime_bound {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) {a b : k[X]} (hab : IsCoprime a b)
    (hle : u (aeval z a) ≤ u (aeval z b)) : u (aeval z b) = 1 := by
  obtain ⟨r, s, h⟩ := hab
  have h1 : aeval z r * aeval z a + aeval z s * aeval z b = 1 := by
    simpa using congrArg (aeval z) h
  refine le_antisymm (valuation_aeval_le_one_transcendental_rational_function_valuation hk hz b) ?_
  by_contra hlt
  push_neg at hlt
  have : u (1 : L) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one_transcendental_rational_function_valuation hk hz r))
        (lt_of_le_of_lt hle hlt)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one_transcendental_rational_function_valuation hk hz s)) hlt
  simp at this

end transcendental_rational_function_valuation

namespace transcendental_rational_function_valuation
open Polynomial IntermediateField bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem rep {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) (g : L) :
    ∃ a b : k[X], IsCoprime a b ∧ b ≠ 0 ∧ g = aeval z a / aeval z b := by
  have hg : g ∈ k⟮z⟯ := by rw [htop]; trivial
  set r := (RatFunc.algEquivOfTranscendental z hz).symm ⟨g, hg⟩
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom _, RatFunc.denom_ne_zero _, ?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply z hz, AlgEquiv.apply_symm_apply]

theorem irreducible_poly_derivative_nonzero {p : k[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_contra kernel_nonzero_3
  have h1 := natDegree_le_of_dvd h kernel_nonzero_3
  have h2 : p.natDegree ≠ 0 := by
    intro h0
    exact kernel_nonzero_3 (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  exact absurd (natDegree_derivative_lt h2) (not_lt.mpr h1)

theorem derivation_valuation_bound_transcendental_rational_function_valuation (D : Derivation k L L) {u : Valuation L Γ}
    (hk : ∀ c : k, u (algebraMap k L c) ≤ 1) {z : L} (hzt : Transcendental k z)
    (h_integrally_bounded : k⟮z⟯ = ⊤) (hz : u z ≤ 1) (g : L) (hg : u g ≤ 1) : u (D g) ≤ u (D z) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := rep hzt h_integrally_bounded g
  have corollary_Q : aeval z b ≠ 0 := aeval_ne_zero_of_transcendental hzt hb
  have hle : u (aeval z a) ≤ u (aeval z b) := by
    have e : aeval z a = (aeval z a / aeval z b) * aeval z b := by field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hg
  have hb1 := valuation_coprime_bound hk hz hab hle
  have imaginary_part_inequality : u (aeval z a) ≤ 1 := hb1 ▸ hle
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  rw [map_mul, map_pow, map_inv₀, hb1, inv_one, one_pow, one_mul]
  refine le_trans (u.map_sub _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, hb1, one_mul]
    exact mul_le_of_le_one_left' (valuation_aeval_le_one_transcendental_rational_function_valuation hk hz _)
  · rw [map_mul, map_mul]
    calc u (aeval z a) * (u (aeval z (derivative b)) * u (D z)) ≤ 1 * (1 * u (D z)) :=
          mul_le_mul' imaginary_part_inequality (mul_le_mul' (valuation_aeval_le_one_transcendental_rational_function_valuation hk hz _) le_rfl)
      _ = u (D z) := by rw [one_mul, one_mul]

def int_to_lex_embedding_transcendental_rational_function_valuation : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex (0, n)
  map_zero' := rfl
  map_add' a b := by
    apply ofLex.injective
    ext <;> simp

def int_valuation_map : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative int_to_lex_embedding_transcendental_rational_function_valuation)

theorem int_valuation_strict_mono : StrictMono int_valuation_map := by
  apply WithZero.map'_strictMono
  intro x y h
  change toLex ((0 : ℝ), Multiplicative.toAdd x) < toLex (0, Multiplicative.toAdd y)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem int_valuation_zero (y : WithZero (Multiplicative ℤ)) : log_cubed_bound (int_valuation_map y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [log_cubed_bound, int_valuation_map]
  | coe n => simp [log_cubed_bound, int_valuation_map, int_to_lex_embedding_transcendental_rational_function_valuation] <;> rfl

theorem irreducible_poly_valuation_existence {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) {π : k[X]}
    (hπ : Irreducible π) : ∃ u : Valuation L Γ, theory_with_continuous_lub k u ∧ (∀ q : k[X], u (aeval z q) ≤ 1) ∧
      u (aeval z π) < 1 ∧ ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
  let v : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime,
      by simpa using hπ.ne_zero⟩
  let u : Valuation L Γ := ((v.valuation (RatFunc k)).comap
    (valuation_tight_bound_equiv z hz htop).symm.toAlgHom.toRingHom).map int_valuation_map int_valuation_strict_mono.monotone
  have complex_sign_to_zmod2 : ∀ q, u (aeval z q) = int_valuation_map (v.intValuation q) := by
    intro q
    have h : (valuation_tight_bound_equiv z hz htop).symm (aeval z q) = algebraMap k[X] (RatFunc k) q := by
      rw [AlgEquiv.symm_apply_eq, eval_map_eq_aeval_transcendental_rational_function_valuation]
    simp only [u, Valuation.map_apply, Valuation.comap_apply]
    erw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hcop : ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
    intro q hq
    rw [complex_sign_to_zmod2, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr, map_one]
    intro hmem
    exact hπ.not_isUnit (hq.isUnit_of_dvd' (Ideal.mem_span_singleton.mp hmem) dvd_rfl)
  refine ⟨u, ⟨fun g => ?_, fun c => ?_⟩, fun q => ?_, ?_, hcop⟩
  · simp only [u, Valuation.map_apply]
    exact int_valuation_zero _
  · by_cases hc : c = 0
    · simp [hc, valuation_int_part]
    · have h := hcop (C c) ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
      rw [aeval_C] at h
      rw [h]
      simp [valuation_int_part] <;> rfl
  · rw [complex_sign_to_zmod2, ← map_one int_valuation_map]
    exact int_valuation_strict_mono.monotone (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
  · rw [complex_sign_to_zmod2, ← map_one int_valuation_map]
    apply int_valuation_strict_mono
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self π

end transcendental_rational_function_valuation

namespace transcendental_rational_function_valuation
open Polynomial IntermediateField bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem dense_subring_implies_transcendental {t : L} (hc : transcendental_degree_one_with_rational_algebraic k L) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t := by
  intro halg
  obtain ⟨⟨s, hs, _⟩, hk⟩ := hc
  obtain ⟨c, hc⟩ := hk t halg
  have hbot : k⟮t⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have quadratic_form_bound_by_rank : s ∈ (⊥ : IntermediateField k L) := by rw [← hbot, htop]; trivial
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp quadratic_form_bound_by_rank
  exact hs (hc' ▸ isAlgebraic_algebraMap c')

theorem inverse_transcendental_generator {t : L} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t⁻¹ ∧ k⟮t⁻¹⟯ = ⊤ := by
  refine ⟨fun h => ht (IsAlgebraic.inv_iff.mp h), ?_⟩
  rw [eq_top_iff, ← htop, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem main_result_special_solution (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L)
    (hc : transcendental_degree_one_with_rational_algebraic k L) (htop : k⟮t⟯ = ⊤) : ∃ (D : Derivation k L L) (u : Valuation L Γ),
      derivation_kernel_condition D ∧ theory_with_continuous_lub k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1 := by
  have ht := dense_subring_implies_transcendental hc htop
  have height_of_finite_family_nonneg : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨hs, hstop⟩ := inverse_transcendental_generator ht htop
  set D := shift_deriv t ht htop with hD
  have h_diff_det : D t = t := derivation_sends_t_to_t t ht htop
  have hDs : D t⁻¹ = -t⁻¹ := by
    rw [Derivation.leibniz_inv, h_diff_det, smul_eq_mul]
    field_simp
  obtain ⟨u0, hu0, -, h_construction_2, -⟩ := irreducible_poly_valuation_existence ht htop irreducible_X
  rw [aeval_X] at h_construction_2
  refine ⟨D, u0, ⟨?_, ?_, ?_⟩, hu0, fun g hg => ?_⟩
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have corollary_Q := aeval_ne_zero_of_transcendental ht hb
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, h_diff_det] at hg
    simp only [smul_eq_mul] at hg
    have h0 : (aeval t b * aeval t (derivative a) - aeval t a * aeval t (derivative b)) * t
        = 0 := by
      rcases mul_eq_zero.mp hg with h | h
      · simp [corollary_Q] at h
      · linear_combination h
    have h1 : aeval t (b * derivative a - a * derivative b) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (mul_eq_zero.mp h0).resolve_right height_of_finite_family_nonneg
    have h2 : b * derivative a - a * derivative b = 0 := by
      by_contra kernel_nonzero_3
      exact aeval_ne_zero_of_transcendental ht kernel_nonzero_3 h1
    have hda : derivative a = 0 := irreducible_poly_derivative_nonzero
      (hab.dvd_of_dvd_mul_left ⟨derivative b, by linear_combination h2⟩)
    have hdb : derivative b = 0 := irreducible_poly_derivative_nonzero
      (hab.symm.dvd_of_dvd_mul_left ⟨derivative a, by linear_combination -h2⟩)
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hda),
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdb)]
    exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
  · intro u hu g hg
    have hk := valuation_of_scalar_le_one_transcendental_rational_function_valuation (k := k) hu
    rcases le_or_gt (u t) 1 with h | h
    · have h' := derivation_valuation_bound_transcendental_rational_function_valuation D hk ht htop h g hg
      rw [h_diff_det] at h'
      exact le_trans h' h
    · have hs1 : u t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h.le
      have h' := derivation_valuation_bound_transcendental_rational_function_valuation D hk hs hstop hs1 g hg
      rw [hDs, Valuation.map_neg] at h'
      exact le_trans h' hs1
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have corollary_Q := aeval_ne_zero_of_transcendental ht hb
    have e : aeval t a = (aeval t a / aeval t b) * aeval t b := by field_simp
    by_cases homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b.natDegree = 0
    · by_cases block_sign_matrix : a.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero block_sign_matrix, eq_C_of_natDegree_eq_zero homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
        exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
      · exfalso
        obtain ⟨u, hu, -, hus, -⟩ := irreducible_poly_valuation_existence hs hstop irreducible_X
        rw [aeval_X] at hus
        have hut : 1 < u t := by
          by_contra hle
          push_neg at hle
          have h3 : u (t * t⁻¹) < 1 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hus
          simp [height_of_finite_family_nonneg] at h3
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at block_sign_matrix
        have hua := valuation_aeval_eq_power_of_degree hu hut ha0
        have hb1 : b.coeff 0 ≠ 0 := fun h3 => hb (by rw [eq_C_of_natDegree_eq_zero homogeneous_poly_eval_bound_galois_valuation_analytic_structure, h3, C_0])
        have select_local_pick_structure : u (aeval t b) = 1 := by
          rw [eq_C_of_natDegree_eq_zero homogeneous_poly_eval_bound_galois_valuation_analytic_structure, aeval_C]
          exact valuation_embedding_unit hu hb1
        have h4 : u (aeval t a) ≤ 1 := by
          rw [e, map_mul, select_local_pick_structure, mul_one]
          exact hg u hu
        rw [hua] at h4
        exact absurd h4 (not_le.mpr (one_lt_pow₀ hut block_sign_matrix))
    · exfalso
      have hbu : ¬ IsUnit b := fun h3 => homogeneous_poly_eval_bound_galois_valuation_analytic_structure (natDegree_eq_zero_of_isUnit h3)
      obtain ⟨π, hπ, h_monic_poly⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
      obtain ⟨u, hu, hle, h_level_bound, hcop⟩ := irreducible_poly_valuation_existence ht htop hπ
      have hua : u (aeval t a) = 1 := hcop a (hab.of_isCoprime_of_dvd_right h_monic_poly)
      have select_local_pick_structure : u (aeval t b) < 1 := by
        obtain ⟨c, hc⟩ := h_monic_poly
        rw [hc, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle c)) h_level_bound
      have h1 : u (aeval t a) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg u hu)) select_local_pick_structure
      rw [hua] at h1
      exact lt_irrefl _ h1
  · have hk := valuation_of_scalar_le_one_transcendental_rational_function_valuation (k := k) hu0
    have h' := derivation_valuation_bound_transcendental_rational_function_valuation D hk ht htop h_construction_2.le g hg
    rw [h_diff_det] at h'
    exact lt_of_le_of_lt h' h_construction_2

end transcendental_rational_function_valuation

theorem transcendental_rational_function_valuation : derivation_valuation_existence_valuation_family_main_theorem := by
  intro k L _ _ _ _ t hc htop
  exact bounded_height_framework.valuation_family_main_theorem.transcendental_rational_function_valuation.main_result_special_solution k L t hc htop

end bounded_height_framework.valuation_family_main_theorem
