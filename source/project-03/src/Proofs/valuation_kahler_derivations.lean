module
public import Proofs.iterated_derivation_integrality
public import Proofs.uniformizer_existence
public import Proofs.valuation_trdeg_transfer
public import Proofs.transcendental_valuation_trdeg
public import Proofs.transcendental_adjoin_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
namespace discrete_valuation_derivations

open Polynomial IntermediateField
open bounded_height_framework.valuation_transcendence_main (is_uniformizer_valuation_transcendence_main type_extension_compatible valuation_subring_contains_base kaehler_differential_ratio_valuation_transcendence_main main_result_66
  main_result_valuation_transcendence_main_3)
open scoped IntermediateField.algebraAdjoinAdjoin

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem discrete_valuation_generator_exists_discrete_valuation_derivations [CharZero F] {s : K} (hs : Transcendental F s)
    [FiniteDimensional F⟮s⟯ K] {O : ValuationSubring K} (hO : valuation_subring_contains_base F K O) (h_remainder_10 : s ∈ O)
    (hx : ∃ x : K, x ∉ O) : ∃ π : K, is_uniformizer_valuation_transcendence_main K O π ∧
      ∀ x : K, x ≠ 0 → ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let A := Algebra.adjoin F ({s} : Set K)
  have : IsPrincipalIdealRing A := bounded_height_framework.valuation_transcendence_main.integral_closure_module_basis.adjoin_singleton_is_principal hs
  let C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain (A := A) (K := F⟮s⟯) (L := K)
  have : IsFractionRing C K :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := F⟮s⟯) (L := K)
  have h_param_scheme : ∀ c : C, (c : K) ∈ O := fun c ↦
    (bounded_height_framework.valuation_transcendence_main.integral_closure_module_basis.integral_closure_characterization_transcendental_adjoin_structure s c).2 c.2 O hO h_remainder_10
  let φ : C →+* O := (algebraMap C K).codRestrict O h_param_scheme
  let p : Ideal C := (IsLocalRing.maximalIdeal O).comap φ
  have hunit : ∀ c : C, c ∉ p → O.valuation (c : K) = 1 := fun c hc ↦ by
    have : IsUnit (φ c) := by
      simpa [p, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    exact (O.valuation_eq_one_iff (φ c)).1 this
  have hp : p ≠ ⊥ := by
    intro hp
    obtain ⟨x, h_x_ne_zero⟩ := hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    apply h_x_ne_zero
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have uniform_height_bound_for_large_k : b ∉ p := by rw [hp, Ideal.mem_bot]; exact corollary_Q
    rw [← O.valuation_le_one_iff, map_div₀,
      show O.valuation (algebraMap C K b) = 1 from hunit b uniform_height_bound_for_large_k, div_one]
    exact (O.valuation_le_one_iff _).2 (h_param_scheme a)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hp R
  have hψ : ∀ y : p.primeCompl, IsUnit (φ y) := fun y ↦
    not_not.1 fun hn ↦ y.2 ((IsLocalRing.mem_maximalIdeal _).2 hn)
  let ψ : R →+* O := IsLocalization.lift hψ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have house_pow_le_pow_house : ∀ c : C, c ≠ 0 → ∃ n : ℕ, O.valuation (c : K) = O.valuation ((ψ ϖ : O) : K) ^ n := by
    intro c hc
    have hc' : algebraMap C R c ≠ 0 := fun h ↦ hc (IsLocalization.injective R
      p.primeCompl_le_nonZeroDivisors (by rw [h, map_zero]))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hϖ
    have hφ : φ c = ψ (algebraMap C R c) := (IsLocalization.lift_eq hψ c).symm
    have hK : (c : K) = ((ψ u : O) : K) * ((ψ ϖ : O) : K) ^ n := by
      change ((φ c : O) : K) = _
      rw [hφ, hu, map_mul, map_pow]
      rfl
    refine ⟨n, ?_⟩
    rw [hK, map_mul, map_pow, (O.valuation_eq_one_iff _).1 ((u.isUnit).map ψ), one_mul]
  set π : K := ((ψ ϖ : O) : K)
  have fraction_surj : ∀ x : K, x ≠ 0 →
      ∃ a b : ℕ, O.valuation x * O.valuation π ^ b = O.valuation π ^ a := by
    intro x hx0
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) x
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (by rw [map_zero, zero_div])
    obtain ⟨m, hm⟩ := house_pow_le_pow_house a ha0
    obtain ⟨n, hn⟩ := house_pow_le_pow_house b corollary_Q
    have hvb : O.valuation (algebraMap C K b) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C K)).2 corollary_Q)
    refine ⟨m, n, ?_⟩
    rw [map_div₀, ← show O.valuation (algebraMap C K b) = _ from hn, div_mul_cancel₀ _ hvb]
    exact hm
  obtain ⟨c, hcp, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  have h_val_lt_one_4 : O.valuation (c : K) < 1 := (O.valuation_lt_one_iff (φ c)).1 hcp
  obtain ⟨n, hn⟩ := house_pow_le_pow_house c hc0
  have h_gamma_bound_4 : O.valuation π ≤ 1 := (O.valuation_le_one_iff π).2 (ψ ϖ).2
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at h_val_lt_one_4; exact lt_irrefl _ h_val_lt_one_4
  have h_diag_bound : O.valuation π ≠ 0 := by
    intro h
    have h_c0_ne_zero : (c : K) ≠ 0 := fun h' ↦ hc0 (Subtype.ext h')
    rw [h, zero_pow quadratic_form_real_part_nonnegativity] at hn
    exact h_c0_ne_zero ((map_eq_zero _).1 hn)
  have hlt : O.valuation π < 1 := lt_of_le_of_ne h_gamma_bound_4 fun h ↦ by
    rw [hn, h, one_pow] at h_val_lt_one_4; exact lt_irrefl _ h_val_lt_one_4
  exact ⟨π, bounded_height_framework.valuation_transcendence_main.uniformizer_existence.uniformizer_from_valuation_condition (ψ ϖ).2 hlt
    (fun h ↦ h_diag_bound (by rw [h, map_zero])) fraction_surj, fraction_surj⟩

private theorem valuation_power_cancellation_discrete_valuation_derivations {O : ValuationSubring K} {π x : K} (pi_ne_zero_2 : π ≠ 0)
    (hlt : O.valuation π < 1) (hx : x ∈ O) {a b : ℕ}
    (hab : O.valuation x * O.valuation π ^ b = O.valuation π ^ a) :
    O.valuation x = O.valuation π ^ (a - b) := by
  have cons_le_sum_pairs : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr pi_ne_zero_2
  have hba : b ≤ a := by
    by_contra h
    have h1 : O.valuation π ^ b < O.valuation π ^ a :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr cons_le_sum_pairs) hlt (not_le.mp h)
    have h2 : O.valuation x * O.valuation π ^ b ≤ O.valuation π ^ b :=
      mul_le_of_le_one_left' ((O.valuation_le_one_iff x).mpr hx)
    rw [hab] at h2
    exact absurd h2 (not_le.mpr h1)
  rw [← Nat.sub_add_cancel hba, pow_add] at hab
  exact mul_right_cancel₀ (pow_ne_zero _ cons_le_sum_pairs) hab

private theorem natural_number_valuation_is_one [CharZero F] {O : ValuationSubring K} (hO : valuation_subring_contains_base F K O)
    {N : ℕ} (hN : N ≠ 0) : O.valuation (N : K) = 1 := by
  have hc : (N : K) = algebraMap F K (N : F) := (map_natCast _ _).symm
  rw [hc]
  refine bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.valuation_one_on_units
    ((_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hN)) (hO _) ?_
  rw [← map_inv₀]
  exact hO _

private theorem derivation_via_kahler_differential [CharZero F] {t : K} (ht : Transcendental F t)
    [FiniteDimensional F⟮t⟯ K] (D : Derivation F K K) {w : K}
    (hw : KaehlerDifferential.D F K w ≠ 0) (u : K) : D u = kaehler_differential_ratio_valuation_transcendence_main F K w u * D w := by
  rw [← D.liftKaehlerDifferential_comp_D u,
    bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.kaehler_differential_proportional ht hw u, map_smul,
    D.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem uniformizer_kahler_differential_nonzero [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) {O : ValuationSubring K} (hO : valuation_subring_contains_base F K O) {π : K}
    (hπ : is_uniformizer_valuation_transcendence_main K O π) : KaehlerDifferential.D F K π ≠ 0 := by
  have pi_t_ne_zero := bounded_height_framework.valuation_transcendence_main.transcendental_degree_one_fundamentals.uniformizer_transcendental_transcendental_degree_one_fundamentals hO hπ
  have := bounded_height_framework.valuation_transcendence_main.uniformizer_divisibility_closure.finite_dimensional_adjoin_image ht hfin pi_t_ne_zero
  exact (bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.kaehler_differential_generator pi_t_ne_zero).1

private theorem derivative_valuation_factorization [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) (hD : D t = 1) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : type_extension_compatible F K t p O) {π : K}
    (hπ : is_uniformizer_valuation_transcendence_main K O π) :
    ∃ (e : ℕ) (w : K), 0 < e ∧ w ∈ O ∧ O.valuation w = 1 ∧ aeval t p = π ^ e * w ∧
      O.valuation (D π) * O.valuation π ^ e = O.valuation π := by
  have zero_character_bounded_denominator : aeval t p ≠ 0 := fun h => ht ⟨p, hp.ne_zero, h⟩
  obtain ⟨m, w, h_w_bound_2, hw1, h_submodule_pow_le⟩ :=
    bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.factorization_via_valuation hO hp zero_character_bounded_denominator hπ
  refine ⟨m + 1, w, m.succ_pos, h_w_bound_2, hw1, h_submodule_pow_le, ?_⟩
  have h_diff_det_2 := (bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.kaehler_differential_generator (K := K) ht).1
  have h_val_bound_4 : D π = kaehler_differential_ratio_valuation_transcendence_main F K t π := by
    rw [derivation_via_kahler_differential ht D h_diff_det_2 π, hD, mul_one]
  have pi_ne_zero_2 : π ≠ 0 := hπ.2.1
  have cons_le_sum_pairs : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr pi_ne_zero_2
  have hs0 : kaehler_differential_ratio_valuation_transcendence_main F K t π ≠ 0 := by
    intro h0
    apply uniformizer_kahler_differential_nonzero ht hfin hO.1 hπ
    rw [bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.kaehler_differential_proportional ht h_diff_det_2 π, h0, zero_smul]
  obtain ⟨h1, h2⟩ := main_result_valuation_transcendence_main_3 main_result_66 F K t p O π ht hfin hp hO hπ
  have h_log_height_nonneg_4 : kaehler_differential_ratio_valuation_transcendence_main F K t π * aeval t p / π ≠ 0 :=
    div_ne_zero (mul_ne_zero hs0 zero_character_bounded_denominator) pi_ne_zero_2
  have hX := bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.valuation_one_on_units h_log_height_nonneg_4 h1 (by rwa [inv_div])
  rw [← h_val_bound_4, h_submodule_pow_le, map_div₀, map_mul, map_mul, map_pow, hw1, mul_one,
    div_eq_one_iff_eq cons_le_sum_pairs] at hX
  exact hX

private theorem derivation_valuation_bound_valuation_exp_bounds_2 [CharZero F] {t : K} (ht : Transcendental F t)
    (hfin : FiniteDimensional F⟮t⟯ K) (D : Derivation F K K) {O : ValuationSubring K}
    (hO : valuation_subring_contains_base F K O) {π : K} (hπ : is_uniformizer_valuation_transcendence_main K O π) {e : ℕ}
    (v_le_bound_expr : O.valuation (D π) * O.valuation π ^ e = O.valuation π) {u : K} (hu : u ∈ O) :
    O.valuation (D u) * O.valuation π ^ e ≤ O.valuation π := by
  rw [derivation_via_kahler_differential ht D (uniformizer_kahler_differential_nonzero ht hfin hO hπ) u, map_mul, mul_assoc, v_le_bound_expr]
  exact mul_le_of_le_one_left'
    ((O.valuation_le_one_iff _).mpr (main_result_66 F K t ht hfin O π hO hπ u hu))

private theorem derivation_preserves_adjoin_subalgebra_discrete_valuation_derivations (D : Derivation F K K) {S : Set K} {B : Subalgebra F K}
    (hSB : Algebra.adjoin F S ≤ B) (hD : ∀ s ∈ S, D s ∈ B) {x : K}
    (hx : x ∈ Algebra.adjoin F S) : D x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap c => rw [D.map_algebraMap]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hSB hx') hy) (B.mul_mem (hSB hy') hx)

private theorem eval2_in_adjoin (t y : K) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ Algebra.adjoin F ({t, y} : Set K) := by
  rw [eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)

private theorem derivation_eval2_formula_discrete_valuation_derivations (D : Derivation F K K) {t : K} (hD : D t = 1) (y : K)
    (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) -
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y ∈
        Algebra.adjoin F ({t, y} : Set K) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, derivative_add, eval₂_add, map_add]
    convert Subalgebra.add_mem _ hp hq using 1
    ring
  | monomial n c =>
    have h1 : D (aeval t c) = aeval t (derivative c) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have hmem : y ^ n * aeval t (derivative c) ∈ Algebra.adjoin F ({t, y} : Set K) :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
        (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t))
    rw [eval₂_monomial, derivative_monomial, eval₂_monomial]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast,
      Derivation.leibniz, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul]
    convert hmem using 1
    ring

private theorem clear_denominator_in_adjoin_discrete_valuation_derivations {t y : K} (hfin : FiniteDimensional F⟮t⟯ K)
    (h_bound_92 : F⟮t, y⟯ = ⊤) (x : K) :
    ∃ b : F[X], b ≠ 0 ∧ aeval t b * x ∈ Algebra.adjoin F ({t, y} : Set K) := by
  have h_decomp_2 : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have hadj : ∀ b : F[X], aeval t b ∈ Algebra.adjoin F ({t, y} : Set K) := fun b =>
    Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton F t)
  have hx : x ∈ Algebra.adjoin F⟮t⟯ ({y} : Set K) := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic h_decomp_2.isAlgebraic, mem_toSubalgebra]
    have h : x ∈ (F⟮t⟯⟮y⟯).restrictScalars F := by
      rw [adjoin_simple_adjoin_simple, h_bound_92]
      trivial
    exact h
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin (by simp)⟩
  | algebraMap c =>
    obtain ⟨a, b, hab⟩ := (mem_adjoin_simple_iff F (c : K)).mp c.2
    rw [IntermediateField.algebraMap_apply, hab]
    by_cases hb : aeval t b = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [hb, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨b, fun h => hb (by rw [h, map_zero]), ?_⟩
      rw [mul_div_cancel₀ _ hb]
      exact hadj a
  | add x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ + x₂) =
        aeval t b₂ * (aeval t b₁ * x₁) + aeval t b₁ * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hadj b₂) m₁)
      (Subalgebra.mul_mem _ (hadj b₁) m₂)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    obtain ⟨b₁, hb₁, m₁⟩ := h₁
    obtain ⟨b₂, hb₂, m₂⟩ := h₂
    refine ⟨b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    have he : aeval t (b₁ * b₂) * (x₁ * x₂) = (aeval t b₁ * x₁) * (aeval t b₂ * x₂) := by
      rw [map_mul]
      ring
    rw [he]
    exact Subalgebra.mul_mem _ m₁ m₂

private theorem valuation_exponent_bounded_by_degree {t : K} (hfin : FiniteDimensional F⟮t⟯ K) {p : F[X]}
    {O : ValuationSubring K} (hp : Irreducible p) (hO : type_extension_compatible F K t p O)
    (zero_character_bounded_denominator : aeval t p ≠ 0) {π : K} (hπ : is_uniformizer_valuation_transcendence_main K O π) {e : ℕ} {w : K}
    (hw1 : O.valuation w = 1) (h_submodule_pow_le : aeval t p = π ^ e * w) :
    e ≤ Module.finrank F⟮t⟯ K := by
  classical
  obtain ⟨pi_in_ring, pi_ne_zero_2, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π pi_in_ring).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have h_val_lt_one : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr pi_ne_zero_2
  have hvp : O.valuation (aeval t p) = O.valuation π ^ e := by
    rw [h_submodule_pow_le, map_mul, hw1, mul_one, map_pow]
  have kernel_nonzero : ∀ (c d : F⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j → j < e →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij poly_subst_rename heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h_log_le_linear : (d : K) ≠ 0 := by exact_mod_cast hd
    have h_div_ne_zero : ((c / d : F⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i h_val_lt_one) heq, mul_comm]
    have complex_sign_to_zmod2 : O.valuation ((c / d : F⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr h_log_le_linear) hcd
    rcases bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.valuation_trichotomy_bound hO hp zero_character_bounded_denominator (SetLike.coe_mem _) h_div_ne_zero
      with h1 | h1
    · rw [complex_sign_to_zmod2] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [complex_sign_to_zmod2, hvp] at h1
      exact absurd h1 (not_le.mpr
        (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr h_val_lt_one) hlt (by omega)))
  have hli : LinearIndependent F⟮t⟯ fun n : Fin e => π ^ (n : ℕ) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hsum' : ∑ n ∈ s, (g n : K) * π ^ (n : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hsum
    rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0)
      (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
    obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
      (fun n => O.valuation ((g n : K) * π ^ (n : ℕ))) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    have h_gj_eq_zero : g j ≠ 0 := (Finset.mem_filter.mp hj).2
    have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
      obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
      have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnj : n ≠ j := by simpa using hnj
      refine lt_of_le_of_ne (hmax n hn) ?_
      rcases lt_or_gt_of_ne hnj with hl | hl
      · exact kernel_nonzero _ _ _ _ hgn h_gj_eq_zero hl j.2
      · exact (kernel_nonzero _ _ _ _ h_gj_eq_zero hgn hl n.2).symm
    rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
    exact mul_ne_zero (by exact_mod_cast h_gj_eq_zero) (pow_ne_zero _ pi_ne_zero_2) heq
  simpa using hli.fintype_card_le_finrank

private theorem exists_irreducible_small_valuation {t : K} (hfin : FiniteDimensional F⟮t⟯ K)
    {O : ValuationSubring K} (hO : valuation_subring_contains_base F K O) (t_in_o : t ∈ O) {x : K} (hx : x ∉ O) :
    ∃ p : F[X], Irreducible p ∧ O.valuation (aeval t p) < 1 := by
  by_contra h
  push Not at h
  exact hx (kaehler_trace_equivalence_heights_valuations_kahler.integral_element_in_valuation_ring_transcendental_adjoin_integrality hfin hO t_in_o (fun p hp => not_lt.mpr (h p hp)) x)

private theorem derivation_preserves_ring_under_discriminant [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {k : ℕ} {O : ValuationSubring K} (p_eq_maximal_ideal : entropy_axioms_full P t y) (h_nat_degree_bound_3 : P.Monic) (hD : D t = 1)
    (hdisc : P.discr ∣ r ^ k) (hO : valuation_subring_contains_base F K O) (t_in_o : t ∈ O)
    (hr1 : O.valuation (aeval t r) = 1) {f : K} (hf : f ∈ O) : D f ∈ O := by
  have ht := p_eq_maximal_ideal.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (p_eq_maximal_ideal.natDegree_eq ▸ p_eq_maximal_ideal.natDegree_pos)
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ x : K, x ∈ O
  · exact cubic_diophantine_bound_for_helper_fn _
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨x₀, hx₀⟩ := cubic_diophantine_bound_for_helper_fn
  obtain ⟨p, hp, p_lt_idx⟩ := exists_irreducible_small_valuation hfin hO t_in_o hx₀
  have w_pow_in_ring : type_extension_compatible F K t p O := ⟨hO, t_in_o, p_lt_idx⟩
  obtain ⟨π, hπ, fraction_surj⟩ := discrete_valuation_generator_exists_discrete_valuation_derivations ht hO t_in_o ⟨x₀, hx₀⟩
  obtain ⟨e, w, he, h_w_bound_2, hw1, h_submodule_pow_le, v_le_bound_expr⟩ := derivative_valuation_factorization ht hfin D hD hp w_pow_in_ring hπ
  have kahler_diff_nonzero := uniformizer_kahler_differential_nonzero ht hfin hO hπ
  have pi_ne_zero_2 : π ≠ 0 := hπ.2.1
  have valuation_lt_one_iff_2 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have cons_le_sum_pairs : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr pi_ne_zero_2
  suffices he1 : e = 1 by
    subst he1
    rw [pow_one] at v_le_bound_expr
    have h_val_bound_4 : O.valuation (D π) = 1 := mul_right_cancel₀ cons_le_sum_pairs (v_le_bound_expr.trans (one_mul _).symm)
    rw [derivation_via_kahler_differential ht D kahler_diff_nonzero f]
    exact mul_mem (main_result_66 F K t ht hfin O π hO hπ f hf)
      ((O.valuation_le_one_iff _).mp h_val_bound_4.le)
  obtain ⟨c, hc⟩ := hdisc
  have c_choice_2 : aeval t c ∈ O := bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hO t_in_o c
  have delta_in_o : aeval t P.discr ∈ O := bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hO t_in_o _
  have abs_disc_ge_one : O.valuation (aeval t P.discr) = 1 := by
    have h := congrArg (fun g => O.valuation (aeval t g)) hc
    simp only [map_pow, map_mul, hr1, one_pow] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr delta_in_o) ?_
    calc (1 : O.ValueGroup) = _ := h
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr c_choice_2)
  set φ := (aeval t : F[X] →ₐ[F] K).toRingHom with hφ
  have h_key_input : y ∈ O := by
    let ψ : F[X] →+* O :=
      φ.codRestrict O (fun g => bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hO t_in_o g)
    have hint : IsIntegral O y := ⟨P.map ψ, h_nat_degree_bound_3.map ψ, by rw [eval₂_map]; exact p_eq_maximal_ideal.root⟩
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hz]
    exact z.2
  let A : Subalgebra F K := { O.toSubring with algebraMap_mem' := hO }
  have h_bound_92 : Algebra.adjoin F ({t, y} : Set K) ≤ A :=
    Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨t_in_o, Set.singleton_subset_iff.mpr h_key_input⟩)
  set u := (derivative P).eval₂ φ y with hu
  have hnd : 0 < P.natDegree := p_eq_maximal_ideal.natDegree_pos
  obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree)
    (n := P.natDegree - 1) P (derivative P) le_rfl (natDegree_derivative_le P) (Or.inl hnd.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hnd), h_nat_degree_bound_3.leadingCoeff, mul_one] at hab
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (eval₂ φ y) hab
  rw [eval₂_add, eval₂_mul, eval₂_mul, p_eq_maximal_ideal.root, zero_mul, zero_add, eval₂_C] at homogeneous_form_eval_diophantine_approximation_main_2
  have hbO : b.eval₂ φ y ∈ O := h_bound_92 (eval2_in_adjoin t y b)
  have h_u_good : u ∈ O := h_bound_92 (eval2_in_adjoin t y (derivative P))
  have hu1 : O.valuation u = 1 := by
    have h := congrArg O.valuation homogeneous_form_eval_diophantine_approximation_main_2
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
      Valuation.map_neg, one_pow, one_mul, abs_disc_ge_one] at h
    refine le_antisymm ((O.valuation_le_one_iff _).mpr h_u_good) ?_
    calc (1 : O.ValueGroup) = _ := h.symm
      _ ≤ _ := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hbO)
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set B := Algebra.adjoin F ({t, y, u⁻¹} : Set K) with hB
  have h_subset_9 : ∀ z ∈ B, z ∈ O := by
    intro z hz
    have hle : B ≤ A := Algebra.adjoin_le (Set.insert_subset_iff.mpr ⟨t_in_o,
      Set.insert_subset_iff.mpr ⟨h_key_input, Set.singleton_subset_iff.mpr
        ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu1, inv_one]))⟩⟩)
    exact hle hz
  have hsub : Algebra.adjoin F ({t, y} : Set K) ≤ B :=
    Algebra.adjoin_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr
      (Set.mem_insert _ _)))
  have u_inv_in_adjoin : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have d_t_in_b : D t ∈ B := by rw [hD]; exact B.one_mem
  have h_dy_in_b : D y ∈ B := by
    have h := derivation_eval2_formula_discrete_valuation_derivations D hD y P
    rw [p_eq_maximal_ideal.root, map_zero, zero_sub] at h
    have he : D y = -u⁻¹ * -(u * D y) := by field_simp
    rw [he]
    exact B.mul_mem (B.neg_mem u_inv_in_adjoin) (hsub h)
  have h_adjoin_mem_b : D u ∈ B := derivation_preserves_adjoin_subalgebra_discrete_valuation_derivations D hsub
    (fun s hs => by
      rcases hs with rfl | hs
      · exact d_t_in_b
      · rw [Set.mem_singleton_iff.mp hs]; exact h_dy_in_b)
    (eval2_in_adjoin t y (derivative P))
  have h_intro_var2 : ∀ z ∈ B, D z ∈ B := fun z hz => derivation_preserves_adjoin_subalgebra_discrete_valuation_derivations D le_rfl
    (fun s hs => by
      rcases hs with rfl | rfl | hs
      · exact d_t_in_b
      · exact h_dy_in_b
      · rw [Set.mem_singleton_iff.mp hs, Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem u_inv_in_adjoin 2)) h_adjoin_mem_b) hz
  have add_order_eq_n : ∀ N : ℕ, ∀ h ∈ B, O.valuation h = O.valuation π ^ N → e ∣ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h card_bound_8 h_tensor_table_evaluate
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact dvd_zero e
    have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; rw [map_zero] at h_tensor_table_evaluate; exact pow_ne_zero N cons_le_sum_pairs h_tensor_table_evaluate.symm
    set g := h / π ^ N with hg
    have h_log_height_bound_22 : h = π ^ N * g := by rw [hg, mul_div_cancel₀ _ (pow_ne_zero N pi_ne_zero_2)]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, h_tensor_table_evaluate, map_pow, div_self (pow_ne_zero _ cons_le_sum_pairs)]
    have integral_g_j : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hδ := main_result_66 F K t ht hfin O π hO hπ g integral_g_j
    have h_derivative_extension : D h = π ^ (N - 1) * D π * ((N : K) * g + π * kaehler_differential_ratio_valuation_transcendence_main F K π g) := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [h_log_height_bound_22, Derivation.leibniz, Derivation.leibniz_pow, derivation_via_kahler_differential ht D kahler_diff_nonzero g]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast
      ring
    have hN1 : O.valuation (N : K) = 1 := natural_number_valuation_is_one hO hN.ne'
    have hunit : O.valuation ((N : K) * g + π * kaehler_differential_ratio_valuation_transcendence_main F K π g) = 1 := by
      have hlt : O.valuation (π * kaehler_differential_ratio_valuation_transcendence_main F K π g) < O.valuation ((N : K) * g) := by
        rw [map_mul, map_mul, hN1, hg1, mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr hδ)) valuation_lt_one_iff_2
      rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hN1, hg1, mul_one]
    have h_denominator_one : O.valuation (D h) * O.valuation π ^ e = O.valuation π ^ N := by
      rw [h_derivative_extension, map_mul, map_mul, hunit, mul_one, map_pow, mul_assoc, v_le_bound_expr, ← pow_succ,
        Nat.sub_add_cancel hN]
    have h_d_ne_zero : D h ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_mul] at h_denominator_one; exact pow_ne_zero N cons_le_sum_pairs h_denominator_one.symm
    obtain ⟨a', b', hab'⟩ := fraction_surj (D h) h_d_ne_zero
    have hM := valuation_power_cancellation_discrete_valuation_derivations pi_ne_zero_2 valuation_lt_one_iff_2 (h_subset_9 _ (h_intro_var2 h card_bound_8)) hab'
    rw [hM, ← pow_add] at h_denominator_one
    have hMN : a' - b' + e = N :=
      pow_right_injective₀ (zero_lt_iff.mpr cons_le_sum_pairs) valuation_lt_one_iff_2.ne h_denominator_one
    rw [← hMN]
    exact dvd_add (ih (a' - b') (by omega) (D h) (h_intro_var2 h card_bound_8) hM) dvd_rfl
  obtain ⟨tower_function_growth_tower_construction, h_place_height_2, h_denom_clear⟩ := clear_denominator_in_adjoin_discrete_valuation_derivations hfin p_eq_maximal_ideal.adjoin_eq π
  obtain ⟨j, hj⟩ := bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.valuation_power_of_irreducible w_pow_in_ring hp h_place_height_2
  have boolean_component_weight : O.valuation (aeval t tower_function_growth_tower_construction * π) = O.valuation π ^ (e * j + 1) := by
    rw [map_mul, hj, h_submodule_pow_le, map_mul, hw1, mul_one, map_pow, ← pow_mul, pow_succ]
  have hdvd := add_order_eq_n _ _ (hsub h_denom_clear) boolean_component_weight
  exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right e j)).mp hdvd)

private theorem over_set_definition [CharZero F] {P : F[X][X]} {t y : K} {r : F[X]} (D : Derivation F K K)
    {O : ValuationSubring K} (p_eq_maximal_ideal : entropy_axioms_full P t y) (hD : D t = 1) (hr : Squarefree r)
    (hO : valuation_subring_contains_base F K O) (t_in_o : t ∈ O) (h_lt_floor : O.valuation (aeval t r) < 1) :
    ∃ (e : ℕ) (π : K), 0 < e ∧ e ≤ P.natDegree ∧ π ≠ 0 ∧
      O.valuation π < 1 ∧ (∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m) ∧
      O.valuation (aeval t r) = O.valuation π ^ e ∧
      ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
        O.valuation (aeval t r * D f - (m : K) / e * (aeval t (derivative r) * f)) <
          O.valuation f := by
  have ht := p_eq_maximal_ideal.transcendental
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (p_eq_maximal_ideal.natDegree_eq ▸ p_eq_maximal_ideal.natDegree_pos)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : aeval t r ≠ 0 := fun h => ht ⟨r, hr.ne_zero, h⟩
  have h_inv_in_w : (aeval t r)⁻¹ ∉ O := by
    intro h
    rw [bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.valuation_one_on_units hr0
      (bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hO t_in_o r) h] at h_lt_floor
    exact lt_irrefl _ h_lt_floor
  obtain ⟨p, hp, p_lt_idx⟩ := exists_irreducible_small_valuation hfin hO t_in_o h_inv_in_w
  have w_pow_in_ring : type_extension_compatible F K t p O := ⟨hO, t_in_o, p_lt_idx⟩
  have hpr : p ∣ r := by
    by_contra h
    rw [bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.valuation_one_of_coprime w_pow_in_ring
      ((hp.coprime_iff_not_dvd).mpr h)] at h_lt_floor
    exact lt_irrefl _ h_lt_floor
  obtain ⟨s, rfl⟩ := hpr
  have hps : ¬ p ∣ s := fun ⟨q, hq⟩ => hp.not_isUnit (hr p ⟨q, by rw [hq]; ring⟩)
  have hs1 : O.valuation (aeval t s) = 1 :=
    bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.valuation_one_of_coprime w_pow_in_ring ((hp.coprime_iff_not_dvd).mpr hps)
  have h_remainder_10 : aeval t s ∈ O := bounded_height_framework.valuation_transcendence_main.irreducible_polynomial_valuation_ratio.aeval_t_in_adjoin_t hO t_in_o s
  obtain ⟨π, hπ, fraction_surj⟩ := discrete_valuation_generator_exists_discrete_valuation_derivations ht hO t_in_o ⟨_, h_inv_in_w⟩
  obtain ⟨e, w, he, h_w_bound_2, hw1, h_submodule_pow_le, v_le_bound_expr⟩ := derivative_valuation_factorization ht hfin D hD hp w_pow_in_ring hπ
  have pi_ne_zero_2 : π ≠ 0 := hπ.2.1
  have valuation_lt_one_iff_2 : O.valuation π < 1 := (hπ.2.2 π hπ.1).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have cons_le_sum_pairs : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr pi_ne_zero_2
  set W := w * aeval t s with hW
  have h_right_ne_zero : aeval t (p * s) = π ^ e * W := by rw [map_mul, h_submodule_pow_le, hW]; ring
  have implies_sum_bounds : O.valuation W = 1 := by rw [hW, map_mul, hw1, hs1, one_mul]
  have alg_map_in_oval : W ∈ O := mul_mem h_w_bound_2 h_remainder_10
  refine ⟨e, π, he, ?_, pi_ne_zero_2, valuation_lt_one_iff_2, ?_, ?_, ?_⟩
  · rw [p_eq_maximal_ideal.natDegree_eq]
    exact valuation_exponent_bounded_by_degree hfin hp w_pow_in_ring (fun h => ht ⟨p, hp.ne_zero, h⟩) hπ hw1 h_submodule_pow_le
  · intro f hf
    obtain ⟨a, b, hab⟩ := fraction_surj f hf
    refine ⟨a - b, ?_⟩
    rw [zpow_sub₀ cons_le_sum_pairs, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ cons_le_sum_pairs)]
    exact hab
  · rw [h_right_ne_zero, map_mul, implies_sum_bounds, mul_one, map_pow]
  · intro f m hf hvf
    have hB0 : π ^ m ≠ 0 := zpow_ne_zero m pi_ne_zero_2
    set g := f / π ^ m with hg
    have hfg : f = π ^ m * g := by rw [hg, mul_div_cancel₀ _ hB0]
    have hg1 : O.valuation g = 1 := by
      rw [hg, map_div₀, hvf, map_zpow₀, div_self (zpow_ne_zero _ cons_le_sum_pairs)]
    have integral_g_j : g ∈ O := (O.valuation_le_one_iff _).mp hg1.le
    have hr' : aeval t (derivative (p * s)) = D (aeval t (p * s)) := by
      rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]
    have h_intro_var2 : D (π ^ m) = (m : K) * (π ^ m * π⁻¹) * D π := by
      rw [Derivation.leibniz_zpow, zpow_sub_one₀ pi_ne_zero_2, zsmul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have he0 : ((e' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr e'.succ_ne_zero
    set cm : K := (m : K) / ((e' + 1 : ℕ) : K) with preservation
    have h_aeval_identity : aeval t (p * s) * D f - cm * (aeval t (derivative (p * s)) * f) =
        π ^ m * (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) := by
      rw [hr', h_right_ne_zero, hfg, Derivation.leibniz, h_intro_var2, Derivation.leibniz, Derivation.leibniz_pow,
        preservation]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
    have h_cm_in_o : cm ∈ O := by
      have : cm = algebraMap F K ((m : F) / ((e' + 1 : ℕ) : F)) := by
        rw [preservation, map_div₀, map_intCast, map_natCast]
      rw [this]
      exact hO _
    have h_valuation_bound_10 : O.valuation (W * (π ^ (e' + 1) * D g) - cm * g * (π ^ (e' + 1) * D W)) < 1 := by
      have h_valuation_bound_2 := derivation_valuation_bound_valuation_exp_bounds_2 ht hfin D hO hπ v_le_bound_expr integral_g_j
      have h_prod_bound_3 := derivation_valuation_bound_valuation_exp_bounds_2 ht hfin D hO hπ v_le_bound_expr alg_map_in_oval
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [Valuation.map_mul O.valuation W, implies_sum_bounds, one_mul, map_mul, map_pow, mul_comm]
        exact lt_of_le_of_lt h_valuation_bound_2 valuation_lt_one_iff_2
      · rw [map_mul, map_mul, map_mul, map_pow, hg1, mul_one, mul_comm (O.valuation π ^ (e' + 1))]
        exact lt_of_le_of_lt ((mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr h_cm_in_o)).trans
          h_prod_bound_3) valuation_lt_one_iff_2
    rw [h_aeval_identity, map_mul, map_zpow₀, ← hvf]
    have rational_in_zmultiples_implies_zero : O.valuation f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr rational_in_zmultiples_implies_zero) h_valuation_bound_10

end discrete_valuation_derivations

open discrete_valuation_derivations in
public theorem kaehler_trace_equivalence_implies_valuation_ring_property : kaehler_trace_implies_valuation_derivation := by
  intro _ F K _ _ _ _ P t y r D k O _ p_eq_maximal_ideal h_nat_degree_bound_3 hD hr hdisc hO t_in_o
  exact ⟨fun h1 f hf => derivation_preserves_ring_under_discriminant D p_eq_maximal_ideal h_nat_degree_bound_3 hD hdisc hO t_in_o h1 hf,
    fun hlt => over_set_definition D p_eq_maximal_ideal hD hr hO t_in_o hlt⟩

end valuation_height_bounds_3.heights_valuations_kahler
