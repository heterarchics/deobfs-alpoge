import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace valuation_classification_dedekind

def valuation_trivial_on_complex_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) : Prop :=
  theory_with_continuous_lub ℂ v ∧ ∃ t, valuation_int_part (v t) = 1

def valuation_classification_bound (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L]
    [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∃ cl : Valuation L Γ → Fin 4 × Fin 7,
    (∀ v ∈ T, (cl v).2 = 0 ∨ valuation_int_part (v (linear_2 c 1 x y (cl v).1)) = (cl v).2) ∧
    ∑ v ∈ T, 84 / index_divisor (cl v).2 + 168 * Φ.totalDegree < ∑ v ∈ T, 84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat

theorem valuation_trivial_on_polynomial_eval {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {y : L} (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) :
    ∀ P : Polynomial k, P ≠ 0 → P.natDegree = n → v (Polynomial.aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [Polynomial.aeval_C]; exact hk _ (Polynomial.C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) q0, Polynomial.natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem approximation_by_base_field_valuation_approximation_and_transfer {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [LinearOrderedCommGroupWithZero G] (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1)
    {t : L} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) :
    ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => valuation_trivial_on_polynomial_eval v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ permuted_u_nonzero
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => permuted_u_nonzero (Subtype.ext (by simp [e]))
  have reduction_coordinate_height_dichotomy : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := reduction_coordinate_height_dichotomy
  obtain ⟨Q, hQ, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [Polynomial.C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, Polynomial.aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have h7 : v (Polynomial.aeval t Q.divX) ≤ 1 := by
    rw [Polynomial.aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have z_sub_x_ne_zero := h5 (Q.coeff 0) fun z => hd (Polynomial.X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at z_sub_x_ne_zero
  exact (mul_lt_one_of_lt_of_le h1 h7).ne z_sub_x_ne_zero

theorem nonempty_valuation_set {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : transcendental_degree_one_with_rational_algebraic k L) :
    (upper_range_set k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (Polynomial.aeval t : Polynomial k →ₐ[k] L).range.toSubring := ⟨t, Polynomial.X, Polynomial.aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * Polynomial.aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨Polynomial.X * P - 1, fun z => by simpa using congrArg (Polynomial.eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨Polynomial.C c, Polynomial.aeval_C t c⟩
  refine ⟨B, h3, fun y hy => approximation_by_base_field_valuation_approximation_and_transfer B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem finite_dim_transcendental_transfer {F L : Type} [Field F] [Field L] [Algebra F L] (t₀ t : L)
    (h₀ : Transcendental F t₀) (hfd : FiniteDimensional F⟮t₀⟯ L)
    (ht : Transcendental F t) :
    FiniteDimensional F⟮t⟯ L := by
  have h1 : IsAlgebraic F⟮t₀⟯ t := Algebra.IsAlgebraic.isAlgebraic t
  have halg : IsAlgebraic F⟮t⟯ t₀ :=
    isAlgebraic_adjoin_iff.mpr (IsAlgebraic.adjoin_singleton (R := F) (A := L) (B := L) h₀ ht
      (isAlgebraic_adjoin_iff.mp h1))
  let field_extension := IntermediateField.restrictScalars F F⟮t⟯⟮t₀⟯
  let restrict_scalars_x := IntermediateField.restrictScalars F F⟮t₀⟯⟮t⟯
  let : Algebra F⟮t⟯ field_extension := F⟮t⟯⟮t₀⟯.algebra
  let : Module F⟮t⟯ field_extension := Algebra.toModule
  let : SMul F⟮t⟯ field_extension := Algebra.toSMul
  let : Algebra F⟮t₀⟯ restrict_scalars_x := F⟮t₀⟯⟮t⟯.algebra
  let : Module F⟮t₀⟯ restrict_scalars_x := Algebra.toModule
  let : SMul F⟮t₀⟯ restrict_scalars_x := Algebra.toSMul
  have : FiniteDimensional F⟮t⟯ field_extension :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional field_extension L := by
    unfold field_extension
    rw [adjoin_simple_comm]
    have : IsScalarTower F⟮t₀⟯ restrict_scalars_x L := isScalarTower_mid' F⟮t₀⟯⟮t⟯
    exact .right F⟮t₀⟯ restrict_scalars_x L
  have : IsScalarTower F⟮t⟯ field_extension L := isScalarTower_mid' F⟮t⟯⟮t₀⟯
  exact .trans F⟮t⟯ field_extension L

theorem aeval_in_integral_closure_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (t : L) (q : Polynomial ℂ) :
    ∃ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q := by
  refine ⟨⟨algebraMap (Algebra.adjoin ℂ {t}) L
    ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
    (mem_integralClosure_iff _ _).2 isIntegral_algebraMap⟩, ?_⟩
  rfl

theorem gamma_eq_one {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  unfold log_cubed_bound at hl
  unfold valuation_int_part at ho
  rw [dif_neg h0] at hl ho
  rw [← WithZero.coe_unzero h0]
  have : WithZero.unzero h0 = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [this]
  rfl

theorem valuation_trivial_on_complex_map {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  gamma_eq_one (v.ne_zero_iff.2 ((map_ne_zero (algebraMap ℂ L)).2 hc)) (boolean_component_weight.1 _) (boolean_component_weight.2 c)

theorem valuation_smul_bound_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (c : ℂ) (x : L) : v (c • x) ≤ v x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Algebra.smul_def, v.map_mul, valuation_trivial_on_complex_map boolean_component_weight hc, one_mul]

theorem aeval_valuation_le_one_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {x : L} (hx : v x ≤ 1) (p : Polynomial ℂ) : v (Polynomial.aeval x p) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine v.map_sum_le (fun i _ => ?_)
  exact (valuation_smul_bound_valuation_classification_dedekind boolean_component_weight _ _).trans (by rw [v.map_pow]; exact pow_le_one' hx _)

theorem root_valuation_le_one_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (t : L) (q : Polynomial ℂ) (hq : 0 < q.natDegree) (h_val_pos : v (Polynomial.aeval t q) < 1) :
    v t ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have height_of_finite_family_nonneg : v t ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have ideal_restriction_norm_bound : v (∑ i ∈ Finset.range q.natDegree, q.coeff i • t ^ i) < v t ^ q.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ height_of_finite_family_nonneg) (fun i hi => ?_)
    refine (valuation_smul_bound_valuation_classification_dedekind boolean_component_weight _ _).trans_lt ?_
    rw [v.map_pow]
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (q.coeff q.natDegree • t ^ q.natDegree) = v t ^ q.natDegree := by
    rw [Algebra.smul_def, v.map_mul, v.map_pow, valuation_trivial_on_complex_map boolean_component_weight]
    · rw [one_mul]
    · exact Polynomial.leadingCoeff_ne_zero.2 (Polynomial.ne_zero_of_natDegree_gt hq)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, v.map_add_eq_of_lt_right (htop ▸ ideal_restriction_norm_bound),
    htop] at h_val_pos
  exact absurd h_val_pos (not_lt.2 (one_lt_pow' h hq.ne').le)

theorem integral_closure_valuation_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {t : L} (height_eq_one_when_in_ring : v t ≤ 1) (b : integralClosure (Algebra.adjoin ℂ {t}) L) : v b ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin ℂ {t}, v (a : L) ≤ 1 := by
    rintro ⟨a, ha⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, rfl⟩ := ha
    exact aeval_valuation_le_one_valuation_classification_dedekind boolean_component_weight height_eq_one_when_in_ring p
  obtain ⟨p, pm_intertwining, hp⟩ := (b.2 : IsIntegral _ (b : L))
  by_contra h
  rw [not_le] at h
  have corollary_Q : v b ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hn : p.natDegree ≠ 0 := by
    intro hn
    rw [Polynomial.Monic.natDegree_eq_zero pm_intertwining] at hn
    simp [hn] at hp
  have ideal_restriction_norm_bound : v (∑ i ∈ Finset.range p.natDegree,
      algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff i) * (b : L) ^ i) < v b ^ p.natDegree := by
    refine v.map_sum_lt (pow_ne_zero _ corollary_Q) (fun i hi => ?_)
    rw [v.map_mul, v.map_pow]
    refine (mul_le_of_le_one_left' (hA _)).trans_lt ?_
    exact pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have htop : v (algebraMap (Algebra.adjoin ℂ {t}) L (p.coeff p.natDegree) *
      (b : L) ^ p.natDegree) = v b ^ p.natDegree := by
    rw [pm_intertwining.coeff_natDegree, map_one, one_mul, v.map_pow]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hp
  have := v.map_add_eq_of_lt_right (htop ▸ ideal_restriction_norm_bound)
  rw [hp, htop, v.map_zero] at this
  exact pow_ne_zero _ corollary_Q this.symm

theorem valuation_prime_ideal_existence {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) (v : Valuation L Γ)
    (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (h_val_pos : v (Polynomial.aeval t q) < 1) :
    (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) ∧
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧ P ≠ ⊥ ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ b ∈ P := by
  have zero_character_bounded_denominator : 0 < q.natDegree := Irreducible.natDegree_pos hq
  have height_eq_one_when_in_ring := root_valuation_le_one_valuation_classification_dedekind boolean_component_weight.1 t q zero_character_bounded_denominator h_val_pos
  have hB := integral_closure_valuation_le_one boolean_component_weight.1 height_eq_one_when_in_ring
  refine ⟨hB, ?_⟩
  obtain ⟨q_ratio_valuation_bound, hbq⟩ := aeval_in_integral_closure_valuation_classification_dedekind t q
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra kernel_nonzero_3
    rw [not_or] at kernel_nonzero_3
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 kernel_nonzero_3.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 kernel_nonzero_3.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab
  · intro h
    have hm : q_ratio_valuation_bound ∈ P := by
      show v (q_ratio_valuation_bound : L) < 1
      rw [hbq]
      exact h_val_pos
    rw [h, Ideal.mem_bot] at hm
    apply ht
    refine ⟨q, hq.ne_zero, ?_⟩
    rw [← hbq, hm]
    rfl
  · intro b hb
    show v (b : L) < 1
    rw [hb]
    exact h_val_pos


theorem dedekind_integral_closure_structure {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) :
    IsDedekindDomain (Algebra.adjoin ℂ {t}) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin ℂ {t}) L) ∧
    IsFractionRing (integralClosure (Algebra.adjoin ℂ {t}) L) L ∧
    Module.Finite (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) := by
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have : IsPrincipalIdealRing (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hA : IsDedekindDomain (Algebra.adjoin ℂ {t}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable ℂ⟮t⟯ L := inferInstance
  exact ⟨hA, IsIntegralClosure.isDedekindDomain (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _,
    IsIntegralClosure.finite (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L _⟩

theorem dedekind_prime_element_factorization {B : Type} [CommRing B] [IsDedekindDomain B] (P : Ideal B)
    [P.IsPrime] (hP0 : P ≠ ⊥) :
    ∃ p₀ ∈ P, p₀ ≠ 0 ∧ ∀ a : B, a ≠ 0 → ∃ n : ℕ, ∃ c d : B, c ∉ P ∧ d ∉ P ∧ a * d = c * p₀ ^ n := by
  have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP0 _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨p₀, s₀⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl ϖ
  have hirr : Irreducible (algebraMap B (Localization.AtPrime P) p₀) := by
    have h1 : algebraMap B (Localization.AtPrime P) p₀ =
        ϖ * algebraMap B (Localization.AtPrime P) s₀ := by
      simp only at hs
      rw [← hs, IsLocalization.mk'_spec]
    rw [h1]
    exact (irreducible_mul_isUnit (IsLocalization.map_units _ s₀)).2 hϖ
  refine ⟨p₀, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), ?_⟩
  · by_contra h
    exact hirr.not_isUnit (IsLocalization.map_units _ (⟨p₀, h⟩ : P.primeCompl))
  · intro a ha
    have ha' : algebraMap B (Localization.AtPrime P) a ≠ 0 :=
      (map_ne_zero_iff _ hinj).2 ha
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hirr
    obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective P.primeCompl (u : Localization.AtPrime P)
    simp only at hcd
    refine ⟨n, c, d, ?_, d.2, ?_⟩
    · intro hc
      have hu' : IsUnit (IsLocalization.mk' (Localization.AtPrime P) c d) := hcd ▸ u.isUnit
      exact ((IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime P) P c d).1 hu') hc
    · apply hinj
      rw [map_mul, map_mul, map_pow, hu, ← hcd, mul_right_comm, IsLocalization.mk'_spec]

theorem valuation_injectivity_valuation_classification_dedekind {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound δ)
    (ho : valuation_int_part γ = valuation_int_part δ) : γ = δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  unfold log_cubed_bound at hl
  unfold valuation_int_part at ho
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · exact hl
  · exact neg_inj.1 ho

theorem valuation_order_power {γ : Γ} (hγ : γ ≠ 0) (k : ℤ) : valuation_int_part (γ ^ k) = k * valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  rw [← WithZero.coe_zpow]
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
    WithZero.unzero_coe, toAdd_zpow]
  show -(k • (ofLex (Multiplicative.toAdd a))).2 = k * -(ofLex (Multiplicative.toAdd a)).2
  rw [Prod.smul_snd, smul_eq_mul, mul_neg]

theorem valuation_order_positive {γ : Γ} (hγ : γ ≠ 0) (h1 : γ < 1) (hl : log_cubed_bound γ = 0) : 0 < valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold log_cubed_bound at hl
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  have h2 : Multiplicative.toAdd a < 0 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at h1
    exact h1
  have h3 := Prod.Lex.lt_iff.1 h2
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero] at h3
  rcases h3 with h3 | ⟨-, h3⟩
  · exact absurd h3 (lt_irrefl _)
  · exact neg_pos.2 h3

theorem valuation_order_one_zero : valuation_int_part (1 : Γ) = 0 := by
  unfold valuation_int_part
  rw [dif_neg one_ne_zero]
  rfl

theorem valuation_prime_ideal_from_bound {L : Type} [Field L] [Algebra ℂ L] {t : L} {v : Valuation L Γ}
    (hB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime ∧
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ∈ P ↔ v b < 1 := by
  let P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    { carrier := {b | v (b : L) < 1}
      add_mem' := fun {a b} ha hb => by
        show v ((a + b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        exact (v.map_add _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        show v ((0 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        simp
      smul_mem' := fun c {x} hx => by
        show v ((c * x : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
        push_cast
        rw [v.map_mul]
        exact (mul_le_of_le_one_left' (hB c)).trans_lt hx }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ v ((1 : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1
    simp
  · intro a b hab
    change v ((a * b : integralClosure (Algebra.adjoin ℂ {t}) L) : L) < 1 at hab
    push_cast at hab
    by_contra kernel_nonzero_3
    rw [not_or] at kernel_nonzero_3
    have ha : v (a : L) = 1 := le_antisymm (hB a) (not_lt.1 kernel_nonzero_3.1)
    have hb : v (b : L) = 1 := le_antisymm (hB b) (not_lt.1 kernel_nonzero_3.2)
    rw [v.map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem valuation_uniqueness_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (v w : Valuation L Γ) (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (hw : valuation_trivial_on_complex_valuation_classification_dedekind_2 w)
    (h_mu_prop_2 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1)
    (hwB : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, w b ≤ 1)
    (hc : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b < 1 ↔ w b < 1) : v = w := by
  obtain ⟨-, h_intro_var2, h_extra_hypothesis_3, -⟩ := dedekind_integral_closure_structure t ht hfd
  obtain ⟨P, hPp, h_matrix_identity⟩ := valuation_prime_ideal_from_bound h_mu_prop_2
  have sup_tangent_det_pos : ∀ b, b ∈ P ↔ w b < 1 := fun b => (h_matrix_identity b).trans (hc b)
  have hu : ∀ b, b ∉ P → v b = 1 ∧ w b = 1 := fun b hb =>
    ⟨le_antisymm (h_mu_prop_2 b) (not_lt.1 (fun h => hb ((h_matrix_identity b).2 h))),
      le_antisymm (hwB b) (not_lt.1 (fun h => hb ((sup_tangent_det_pos b).2 h)))⟩
  have hP0 : P ≠ ⊥ := by
    intro hP
    obtain ⟨t₁, ht₁⟩ := boolean_component_weight.2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) t₁
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [valuation_int_part] at ht₁
    · have hva := (hu a (by rw [hP, Ideal.mem_bot]; exact ha0)).1
      have hvb := (hu b (by rw [hP, Ideal.mem_bot]; exact corollary_Q)).1
      have : v (algebraMap _ L a / algebraMap _ L b) = 1 := by
        rw [map_div₀]
        exact (div_eq_one_iff_eq
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact one_ne_zero)).2
          (by rw [show v (algebraMap _ L b) = v b from rfl, hvb]; exact hva)
      rw [this, valuation_order_one_zero] at ht₁
      exact zero_ne_one ht₁
  have : P.IsPrime := hPp
  obtain ⟨p₀, hp₀, h_p0_prop, hrep⟩ := dedekind_prime_element_factorization P hP0
  have house_pow_le_pow_house : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 →
      ∃ n : ℕ, v b = v p₀ ^ n ∧ w b = w p₀ ^ n := by
    intro b hb
    obtain ⟨n, c, d, hc', hd', h⟩ := hrep b hb
    have h' : (b : L) * d = c * (p₀ : L) ^ n := by
      have := congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h
      push_cast at this
      exact this
    refine ⟨n, ?_, ?_⟩
    · have := congrArg v h'
      rw [v.map_mul, v.map_mul, v.map_pow, (hu d hd').1, (hu c hc').1, mul_one, one_mul] at this
      exact this
    · have := congrArg w h'
      rw [w.map_mul, w.map_mul, w.map_pow, (hu d hd').2, (hu c hc').2, mul_one, one_mul] at this
      exact this
  have h_z_pow_eq : ∀ x : L, x ≠ 0 → ∃ k : ℤ, v x = v p₀ ^ k ∧ w x = w p₀ ^ k := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective
      (A := integralClosure (Algebra.adjoin ℂ {t}) L) x
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨n, hn1, hn2⟩ := house_pow_le_pow_house a ha0
    obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := house_pow_le_pow_house b corollary_Q
    have cons_le_sum_pairs : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_p0_prop)
    have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_p0_prop)
    refine ⟨(n : ℤ) - m, ?_, ?_⟩
    · rw [map_div₀, zpow_sub₀ cons_le_sum_pairs, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn1 hm1
    · rw [map_div₀, zpow_sub₀ hw0, zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hn2 exponential_inverse_for_level_two
  have cons_le_sum_pairs : v (p₀ : L) ≠ 0 := v.ne_zero_iff.2 (by exact_mod_cast h_p0_prop)
  have hw0 : w (p₀ : L) ≠ 0 := w.ne_zero_iff.2 (by exact_mod_cast h_p0_prop)
  have specialized_chart_implication : ∀ u : Valuation L Γ, valuation_trivial_on_complex_valuation_classification_dedekind_2 u → u (p₀ : L) ≠ 0 → u (p₀ : L) < 1 →
      (∀ x : L, x ≠ 0 → ∃ k : ℤ, u x = u p₀ ^ k) → valuation_int_part (u p₀) = 1 := by
    intro u hu' h0 h1 hz
    obtain ⟨t₁, ht₁⟩ := hu'.2
    have height_of_finite_family_nonneg : t₁ ≠ 0 := by
      rintro rfl
      simp [valuation_int_part] at ht₁
    obtain ⟨k, hk⟩ := hz t₁ height_of_finite_family_nonneg
    rw [hk, valuation_order_power h0] at ht₁
    have hpos := valuation_order_positive h0 h1 (hu'.1.1 _)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' ht₁ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  have hg : v (p₀ : L) = w (p₀ : L) := by
    refine valuation_injectivity_valuation_classification_dedekind cons_le_sum_pairs hw0 (by rw [boolean_component_weight.1.1, hw.1.1]) ?_
    rw [specialized_chart_implication v boolean_component_weight cons_le_sum_pairs ((h_matrix_identity p₀).1 hp₀) (fun x hx => (h_z_pow_eq x hx).imp fun _ h => h.1),
      specialized_chart_implication w hw hw0 ((sup_tangent_det_pos p₀).1 hp₀) (fun x hx => (h_z_pow_eq x hx).imp fun _ h => h.2)]
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨k, from_membership, transfer_prop_a⟩ := h_z_pow_eq x hx
    rw [from_membership, transfer_prop_a, hg]

def int_to_lex_embedding_valuation_classification_dedekind : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp

theorem int_to_lex_embedding_monotone : Monotone int_to_lex_embedding_valuation_classification_dedekind := by
  intro a b h
  show toLex ((0 : ℝ), Multiplicative.toAdd a) ≤ toLex ((0 : ℝ), Multiplicative.toAdd b)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem lex_map_log_zero (y : WithZero (Multiplicative ℤ)) :
    log_cubed_bound (WithZero.map' int_to_lex_embedding_valuation_classification_dedekind y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [log_cubed_bound]
  | coe a =>
    rw [WithZero.map'_coe]
    unfold log_cubed_bound
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
    rfl

theorem lex_map_order_negation (a : Multiplicative ℤ) :
    valuation_int_part (WithZero.map' int_to_lex_embedding_valuation_classification_dedekind (a : WithZero (Multiplicative ℤ))) =
      -Multiplicative.toAdd a := by
  rw [WithZero.map'_coe]
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_2 {γ : Γ} (hγ : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ ≤ 1 ↔ 0 ≤ valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold log_cubed_bound at hl
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe]
  show Multiplicative.toAdd a ≤ 0 ↔ _
  rw [Prod.Lex.le_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem valuation_lt_one_iff_log_pos_valuation_classification_dedekind_2 {γ : Γ} (hγ : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ < 1 ↔ 0 < valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  unfold log_cubed_bound at hl
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  show Multiplicative.toAdd a < 0 ↔ _
  rw [Prod.Lex.lt_iff]
  simp only [hl, ofLex_zero, Prod.fst_zero, Prod.snd_zero, lt_irrefl, false_or, true_and]
  omega

theorem exists_valuation_with_prime_ideal_ordering {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    ∃ v : Valuation L Γ, valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 ∧ (v b < 1 ↔ b ∈ P)) ∧
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
        b ∈ P ^ n ↔ (n : ℤ) ≤ valuation_int_part (v b)) := by
  obtain ⟨-, h_intro_var2, h_extra_hypothesis_3, -⟩ := dedekind_integral_closure_structure t ht hfd
  let P' : IsDedekindDomain.HeightOneSpectrum (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    ⟨P, hP, hP0⟩
  let v : Valuation L Γ := (IsDedekindDomain.HeightOneSpectrum.valuation L P').map
    (WithZero.map' int_to_lex_embedding_valuation_classification_dedekind) (WithZero.map'_mono int_to_lex_embedding_monotone)
  have hlg : ∀ x, log_cubed_bound (v x) = 0 := fun x => lex_map_log_zero _
  have h_mu_prop_2 : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
      v b = WithZero.map' int_to_lex_embedding_valuation_classification_dedekind (P'.intValuation b) := fun b => by
    show WithZero.map' int_to_lex_embedding_valuation_classification_dedekind (IsDedekindDomain.HeightOneSpectrum.valuation L P'
      (algebraMap _ L b)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have house_pow_le_pow_house : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → ∀ n : ℕ,
      b ∈ P ^ n ↔ (n : ℤ) ≤ valuation_int_part (v b) := by
    intro b hb n
    have h0 : P'.intValuation b ≠ 0 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero P' b hb
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h0
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem P' b n, h_mu_prop_2, ← ha,
      lex_map_order_negation, WithZero.exp, WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
    simp only [toAdd_ofAdd]
    omega
  have valuation_ne_zero : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, b ≠ 0 → v b ≠ 0 := fun b hb =>
    v.ne_zero_iff.2 (by exact_mod_cast hb)
  have hle : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, v b ≤ 1 := by
    intro b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_2 (valuation_ne_zero b hb) (hlg _)]
      have := (house_pow_le_pow_house b hb 0).1 (by simp)
      exact_mod_cast this
  refine ⟨v, ⟨⟨hlg, fun c => ?_⟩, ?_⟩, fun b => ⟨hle b, ?_⟩, house_pow_le_pow_house⟩
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [valuation_int_part]
    · obtain ⟨b₁, hb₁⟩ := aeval_in_integral_closure_valuation_classification_dedekind t (Polynomial.C c)
      obtain ⟨b₂, hb₂⟩ := aeval_in_integral_closure_valuation_classification_dedekind t (Polynomial.C c⁻¹)
      rw [Polynomial.aeval_C] at hb₁ hb₂
      have h1 : v (algebraMap ℂ L c) ≤ 1 := hb₁ ▸ hle b₁
      have h2 : v (algebraMap ℂ L c⁻¹) ≤ 1 := hb₂ ▸ hle b₂
      have h3 : v (algebraMap ℂ L c) * v (algebraMap ℂ L c⁻¹) = 1 := by
        rw [← v.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, v.map_one]
      have h4 : v (algebraMap ℂ L c) = 1 :=
        le_antisymm h1 (h3 ▸ mul_le_of_le_one_right' h2)
      rw [h4, valuation_order_one_zero]
  · obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.valuation_exists_uniformizer L P'
    refine ⟨π, ?_⟩
    show valuation_int_part (WithZero.map' int_to_lex_embedding_valuation_classification_dedekind _) = 1
    rw [hπ, WithZero.exp, lex_map_order_negation]
    simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [valuation_lt_one_iff_log_pos_valuation_classification_dedekind_2 (valuation_ne_zero b hb) (hlg _), ← pow_one P, house_pow_le_pow_house b hb 1]
      simp only [Nat.cast_one]
      omega


def residue_field_degree {L : Type} [Field L] [Algebra ℂ L] {t : L}
    (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)) : ℕ :=
  letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P)

theorem quotient_algebra_instance {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    letI : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    FiniteDimensional ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  obtain ⟨-, h_intro_var2, -, hfin⟩ := dedekind_integral_closure_structure t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have hA : Algebra.FiniteType ℂ (Algebra.adjoin ℂ {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.FiniteType.of_surjective (Polynomial.aeval t).rangeRestrict
      (AlgHom.rangeRestrict_surjective _)
  have hB : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L) :=
    Algebra.FiniteType.trans hA (Module.Finite.finiteType _)
  have hQ : Algebra.FiniteType ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  exact finite_of_finite_type_of_isJacobsonRing ℂ _

set_option maxHeartbeats 800000 in
theorem prime_ideal_factorization_of_irreducible_poly {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (q : Polynomial ℂ) (hq : Irreducible q) :
    ∃ Ps : Finset (Ideal (integralClosure (Algebra.adjoin ℂ {t}) L)),
      ∃ e : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L) → ℕ,
      (∀ P, P ∈ Ps ↔ P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) ∧
      (∀ P ∈ Ps, ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ e P ∧ b ∉ P ^ (e P + 1)) ∧
      ∑ P ∈ Ps, e P * residue_field_degree P =
        finrank ℂ⟮t⟯ L * q.natDegree := by
  obtain ⟨hDA, h_intro_var2, h_extra_hypothesis_3, hfin⟩ := dedekind_integral_closure_structure t ht hfd
  have hle := IntermediateField.algebra_adjoin_le_adjoin ℂ ({t} : Set L)
  let f : Algebra.adjoin ℂ {t} →+* ℂ⟮t⟯ :=
    { toFun := fun a => ⟨(a : L), hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2
      (fun a b h => Subtype.ext (show (a : L) = b from congrArg (fun z : ℂ⟮t⟯ => (z : L)) h))
  have : IsFractionRing (Algebra.adjoin ℂ {t}) ℂ⟮t⟯ := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (z : L)).1 z.2
    refine ⟨⟨Polynomial.aeval t r, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩,
      ⟨Polynomial.aeval t s, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩, ?_⟩
    apply Subtype.ext
    rw [hz]
    rfl
  have hAB : Function.Injective
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) :=
    fun x y h => Subtype.ext
      (congrArg (fun z : integralClosure (Algebra.adjoin ℂ {t}) L => (z : L)) h)
  let bounding_function_computation_height_and_lattice_definitions : Algebra.adjoin ℂ {t} := ⟨Polynomial.aeval t q, Polynomial.aeval_mem_adjoin_singleton ℂ t⟩
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) t) := transcendental_iff_injective.1 ht
  let φ : Polynomial ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ {t} :=
    (AlgEquiv.ofInjective (Polynomial.aeval t) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t).symm)
  have h_valuation_ctrl : φ q = bounding_function_computation_height_and_lattice_definitions := rfl
  let analytic_apply_shift : Ideal (Algebra.adjoin ℂ {t}) := Ideal.span {bounding_function_computation_height_and_lattice_definitions}
  have h_18 : analytic_apply_shift = Ideal.map φ (Ideal.span {q}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq
  have hmax : analytic_apply_shift.IsMaximal := h_18 ▸ Ideal.map_isMaximal_of_equiv φ
  have zero_character_bounded_denominator : bounding_function_computation_height_and_lattice_definitions ≠ 0 := fun h => ht ⟨q, hq.ne_zero, congrArg Subtype.val h⟩
  have hp0 : analytic_apply_shift ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact zero_character_bounded_denominator
  have hsum := Ideal.sum_ramification_inertia (integralClosure (Algebra.adjoin ℂ {t}) L)
    ℂ⟮t⟯ L hp0
  have h_minus_endo_mem : finrank ℂ (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) = q.natDegree := by
    rw [← (Ideal.quotientEquivAlg (Ideal.span {q}) analytic_apply_shift φ h_18).toLinearEquiv.finrank_eq]
    exact (AdjoinRoot.powerBasis hq.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hq.ne_zero)
  have h_choose_property : ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
      b = algebraMap _ _ bounding_function_computation_height_and_lattice_definitions := fun b hb => Subtype.ext hb
  have h_map_maximal_ideal : Ideal.map
      (algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L)) analytic_apply_shift =
        Ideal.span {algebraMap _ _ bounding_function_computation_height_and_lattice_definitions} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hcomap : ∀ P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L), P.IsPrime →
      (∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q → b ∈ P) →
      analytic_apply_shift = Ideal.comap (algebraMap _ _) P := by
    intro P hP hq'
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hq' _ rfl
  have hmem : ∀ P,
      P ∈ IsDedekindDomain.primesOverFinset analytic_apply_shift (integralClosure (Algebra.adjoin ℂ {t}) L) ↔
        P.IsPrime ∧ P ≠ ⊥ ∧ ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L,
        (b : L) = Polynomial.aeval t q → b ∈ P := by
    intro P
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0]
    show P.IsPrime ∧ P.LiesOver analytic_apply_shift ↔ _
    rw [Ideal.liesOver_iff]
    constructor
    · rintro ⟨hP, hlo⟩
      refine ⟨hP, ?_, ?_⟩
      · rintro rfl
        apply hp0
        rw [hlo]
        exact Ideal.comap_bot_of_injective _ hAB
      · intro b hb
        rw [h_choose_property b hb]
        have : bounding_function_computation_height_and_lattice_definitions ∈ Ideal.under (Algebra.adjoin ℂ {t}) P := hlo ▸ Ideal.mem_span_singleton_self bounding_function_computation_height_and_lattice_definitions
        exact this
    · rintro ⟨hP, -, hq'⟩
      exact ⟨hP, hcomap P hP hq'⟩
  have he : ∀ P ∈ IsDedekindDomain.primesOverFinset analytic_apply_shift (integralClosure (Algebra.adjoin ℂ {t}) L),
      ∀ b : integralClosure (Algebra.adjoin ℂ {t}) L, (b : L) = Polynomial.aeval t q →
        b ∈ P ^ analytic_apply_shift.ramificationIdx' P ∧ b ∉ P ^ (analytic_apply_shift.ramificationIdx' P + 1) := by
    intro P hP b hb
    obtain ⟨hPp, hP0, -⟩ := (hmem P).1 hP
    rw [h_choose_property b hb]
    have homogeneous_submodule_as_span : ∀ n, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) analytic_apply_shift ≤ P ^ n ↔ algebraMap _ _ bounding_function_computation_height_and_lattice_definitions ∈ P ^ n :=
      fun n => by rw [h_map_maximal_ideal, Ideal.span_singleton_le_iff_mem]
    obtain ⟨v, -, -, v_none_eq_x⟩ := exists_valuation_with_prime_ideal_ordering t ht hfd P hPp hP0
    have corollary_Q :
        algebraMap (Algebra.adjoin ℂ {t}) (integralClosure (Algebra.adjoin ℂ {t}) L) bounding_function_computation_height_and_lattice_definitions ≠ 0 :=
      fun h => zero_character_bounded_denominator (hAB (h.trans (map_zero _).symm))
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∃ n, ∀ k, Ideal.map (algebraMap (Algebra.adjoin ℂ {t})
        (integralClosure (Algebra.adjoin ℂ {t}) L)) analytic_apply_shift ≤ P ^ k → k ≤ n :=
      ⟨(valuation_int_part (v (algebraMap _ (integralClosure (Algebra.adjoin ℂ {t}) L) bounding_function_computation_height_and_lattice_definitions))).toNat, fun k hk => by
        have := (v_none_eq_x _ corollary_Q k).1 ((homogeneous_submodule_as_span k).1 hk)
        omega⟩
    refine ⟨(homogeneous_submodule_as_span _).1 Ideal.le_pow_ramificationIdx', fun h => ?_⟩
    have h2 := Nat.find_spec homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ ((homogeneous_submodule_as_span _).2 h)
    rw [← Ideal.ramificationIdx'_eq_find homogeneous_poly_eval_bound_galois_valuation_analytic_structure] at h2
    omega
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset analytic_apply_shift (integralClosure (Algebra.adjoin ℂ {t}) L),
      residue_field_degree P = analytic_apply_shift.inertiaDeg' P * q.natDegree := by
    intro P hP
    let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
    show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = _
    obtain ⟨hPp, hP0, hq'⟩ := (hmem P).1 hP
    have hc := (hcomap P hPp hq').symm
    have : P.IsMaximal := hPp.isMaximal hP0
    let : Field (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) := Ideal.Quotient.field analytic_apply_shift
    unfold Ideal.inertiaDeg'
    rw [dif_pos hc]
    let : Algebra (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap hc.ge
    let : SMul (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toSMul
    let : Module (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Algebra.toModule
    let : Algebra ℂ (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) := Ideal.Quotient.algebra ℂ
    let : Module ℂ (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) := Algebra.toModule
    have : Module.Free ℂ (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) := Module.Free.of_divisionRing ℂ _
    have : Module.Free (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift) (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      Module.Free.of_divisionRing _ _
    have : IsScalarTower ℂ (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift)
        (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    rw [← Module.finrank_mul_finrank ℂ (Algebra.adjoin ℂ {t} ⧸ analytic_apply_shift), h_minus_endo_mem, mul_comm]
  refine ⟨IsDedekindDomain.primesOverFinset analytic_apply_shift (integralClosure (Algebra.adjoin ℂ {t}) L),
    fun P => analytic_apply_shift.ramificationIdx' P, hmem, he, ?_⟩
  rw [← hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [hf P hP, mul_assoc]

theorem residue_degree_is_one {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : Transcendental ℂ t)
    (hfd : FiniteDimensional ℂ⟮t⟯ L) (P : Ideal (integralClosure (Algebra.adjoin ℂ {t}) L))
    (hP : P.IsPrime) (hP0 : P ≠ ⊥) : residue_field_degree P = 1 := by
  let : Algebra ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.algebra ℂ
  let : Module ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Algebra.toModule
  have hfin := quotient_algebra_instance t ht hfd P hP hP0
  obtain ⟨-, h_intro_var2, -, -⟩ := dedekind_integral_closure_structure t ht hfd
  have : P.IsMaximal := hP.isMaximal hP0
  let : Field (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) := Ideal.Quotient.field P
  have : Module.Free ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Module.Free.of_divisionRing ℂ _
  have : Algebra.IsIntegral ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) :=
    Algebra.IsIntegral.of_finite ℂ _
  show finrank ℂ (integralClosure (Algebra.adjoin ℂ {t}) L ⧸ P) = 1
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.2
    IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem valuation_sum_equals_degree_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) (t : L)
    (ht : Transcendental ℂ t) (a : ℂ) :
    FiniteDimensional ℂ⟮t⟯ L ∧ ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (t - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (valuation_int_part (v (t - algebraMap ℂ L a))).toNat = finrank ℂ⟮t⟯ L := by
  have hq : Irreducible (Polynomial.X - Polynomial.C a) := Polynomial.irreducible_X_sub_C a
  have h_approx_2 : Polynomial.aeval t (Polynomial.X - Polynomial.C a) = t - algebraMap ℂ L a := by
    simp
  rw [← h_approx_2]
  obtain ⟨⟨t₀, h₀, h_remainder_8⟩, -⟩ := hL
  have hfd : FiniteDimensional ℂ⟮t⟯ L := finite_dim_transcendental_transfer t₀ t h₀ h_remainder_8 ht
  refine ⟨hfd, ?_⟩
  obtain ⟨Ps, e, hPs, he, hsum⟩ := prime_ideal_factorization_of_irreducible_poly t ht hfd _ hq
  obtain ⟨q_ratio_valuation_bound, hbq⟩ := aeval_in_integral_closure_valuation_classification_dedekind t (Polynomial.X - Polynomial.C a)
  have corollary_Q : q_ratio_valuation_bound ≠ 0 := by
    intro h
    apply ht
    refine ⟨_, hq.ne_zero, ?_⟩
    rw [← hbq, h]
    rfl
  have hex := fun P (hP : P ∈ Ps) =>
    exists_valuation_with_prime_ideal_ordering t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1
  choose! V hV using hex
  refine ⟨Ps.image V, ?_, ?_⟩
  · intro v
    constructor
    · intro boolean_component_weight
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 boolean_component_weight
      refine ⟨(hV P hP).1, ?_⟩
      rw [← hbq]
      exact ((hV P hP).2.1 q_ratio_valuation_bound).2.2 (((hPs P).1 hP).2.2 q_ratio_valuation_bound hbq)
    · rintro ⟨boolean_component_weight, h_val_pos⟩
      obtain ⟨h_mu_prop_2, P, hPp, hP0, h_pow_bound_2, hc⟩ := valuation_prime_ideal_existence t ht hfd _ hq v boolean_component_weight h_val_pos
      have hP : P ∈ Ps := (hPs P).2 ⟨hPp, hP0, h_pow_bound_2⟩
      refine Finset.mem_image.2 ⟨P, hP, ?_⟩
      refine valuation_uniqueness_valuation_classification_dedekind t ht hfd (V P) v (hV P hP).1 boolean_component_weight
        (fun b => ((hV P hP).2.1 b).1) h_mu_prop_2 ?_
      intro b
      rw [((hV P hP).2.1 b).2, hc b]
  · rw [Finset.sum_image]
    · rw [Polynomial.natDegree_X_sub_C, mul_one] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [residue_degree_is_one t ht hfd P ((hPs P).1 hP).1 ((hPs P).1 hP).2.1, mul_one]
      obtain ⟨h1, h2⟩ := he P hP q_ratio_valuation_bound hbq
      have product_le_c_m_sq_both_le_m := ((hV P hP).2.2 q_ratio_valuation_bound corollary_Q (e P)).1 h1
      have product_le_c_m_sq_one_le_cm : ¬ ((e P + 1 : ℕ) : ℤ) ≤ valuation_int_part (V P q_ratio_valuation_bound) := fun h =>
        h2 (((hV P hP).2.2 q_ratio_valuation_bound corollary_Q (e P + 1)).2 h)
      rw [← hbq]
      omega
    · intro P hP P' hP' h_exp_v_ge_one
      ext b
      rw [← ((hV P hP).2.1 b).2, ← ((hV P' hP').2.1 b).2, h_exp_v_ge_one]

theorem log_zero_and_order_zero_implies_one (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  have : Multiplicative.toAdd a = toLex (0, 0) := by
    apply_fun ofLex
    ext <;> simp [hl, ho]
  rw [← WithZero.coe_one]; congr 1

theorem lt_one_iff_log_pos_v2 (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ < 1 ↔ 0 < valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, ← toLex_ofLex (Multiplicative.toAdd a),
      Prod.Lex.toLex_lt_toLex]
  simp [hl]

theorem valuation_trivial_on_base_field_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 :=
  log_zero_and_order_zero_implies_one _ (by rw [Ne, Valuation.zero_iff]; exact (map_ne_zero _).mpr hc) (boolean_component_weight.1 _) (boolean_component_weight.2 c)

theorem homogeneous_component_degree_bound_valuation_classification_dedekind (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ degreeOf 1 Φ := by
  rw [(homogeneousComponent Φ.totalDegree Φ).as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
    Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  apply monomial_le_degreeOf
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm

def mv_poly_two_equiv_poly_poly : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans ((finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (uniqueAlgEquiv ℂ (Fin 1))))

theorem equiv_maps_X0_to_C_X : mv_poly_two_equiv_poly_poly (X 0) = Polynomial.C Polynomial.X := by
  have h : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [mv_poly_two_equiv_poly_poly, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_left]
  rw [h, finSuccEquiv_X_succ]
  simp [uniqueAlgEquiv_apply]

theorem equiv_maps_X1_to_X : mv_poly_two_equiv_poly_poly (X 1) = Polynomial.X := by
  simp only [mv_poly_two_equiv_poly_poly, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv, renameEquiv_apply,
    rename_X, Equiv.swap_apply_right, finSuccEquiv_X_zero, Polynomial.map_X]

theorem equiv_preserves_degree_in_second_var (P : MvPolynomial (Fin 2) ℂ) :
    (mv_poly_two_equiv_poly_poly P).natDegree = degreeOf 1 P := by
  simp only [mv_poly_two_equiv_poly_poly, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective (AlgEquiv.injective _), natDegree_finSuccEquiv]
  have := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa using this

theorem coeff_eq_constant_when_total_degree_le_x_deg (P : MvPolynomial (Fin 2) ℂ) (h : P.totalDegree ≤ degreeOf 1 P) :
    ∃ c : ℂ, (mv_poly_two_equiv_poly_poly P).coeff (degreeOf 1 P) = Polynomial.C c := by
  simp only [mv_poly_two_equiv_poly_poly, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  set Q := finSuccEquiv ℂ 1 (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P)
  by_cases h0 : Q.coeff (degreeOf 1 P) = 0
  · exact ⟨0, by simp [h0]⟩
  have h1 : (Q.coeff (degreeOf 1 P)).totalDegree + degreeOf 1 P ≤
      (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree :=
    totalDegree_coeff_finSuccEquiv_add_le _ _ h0
  have h2 : (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1) P).totalDegree ≤ P.totalDegree :=
    totalDegree_rename_le _ _
  have h3 : (Q.coeff (degreeOf 1 P)).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h3
  refine ⟨(Q.coeff (degreeOf 1 P)).coeff 0, ?_⟩
  rw [h3]
  simp [uniqueAlgEquiv_apply]

theorem eval2_transformed_eq_aeval {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    Polynomial.eval₂ (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y (mv_poly_two_equiv_poly_poly Q) =
      aeval ![x, y] Q := by
  have : (Polynomial.eval₂RingHom (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom y).comp
      (mv_poly_two_equiv_poly_poly : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ)) =
      (aeval ![x, y]).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := mv_poly_two_equiv_poly_poly.commutes r
      simp only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] at h
      simp [h]
    · intro i
      fin_cases i
      · simp [equiv_maps_X0_to_C_X]
      · simp [equiv_maps_X1_to_X]
  exact RingHom.congr_fun this Q

theorem transcendence_degree_formula_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (hirr : Irreducible Φ)
    (hinf : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (x y : L) (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (h0 : aeval ![x, y] Φ = 0) :
    finrank ℂ⟮x⟯ L = Φ.totalDegree := by
  have h_last_component_9 : degreeOf 1 Φ = Φ.totalDegree :=
    le_antisymm (degreeOf_le_totalDegree _ _) (hinf ▸ homogeneous_component_degree_bound_valuation_classification_dedekind Φ)
  set Ψ := mv_poly_two_equiv_poly_poly Φ with hΨ
  have total_degree_bound : Ψ.natDegree = Φ.totalDegree := by rw [hΨ, equiv_preserves_degree_in_second_var, h_last_component_9]
  obtain ⟨c, hc⟩ := coeff_eq_constant_when_total_degree_le_x_deg Φ h_last_component_9.ge
  have hlc : Ψ.leadingCoeff = Polynomial.C c := by
    rw [Polynomial.leadingCoeff, total_degree_bound, ← h_last_component_9]; exact hc
  have psi_irreducible : Irreducible Ψ := (MulEquiv.irreducible_iff mv_poly_two_equiv_poly_poly).2 hirr
  have hc0 : c ≠ 0 := by
    intro h
    apply psi_irreducible.ne_zero
    rw [← Polynomial.leadingCoeff_eq_zero, hlc, h, Polynomial.C_0]
  set def_scaled_psii := Polynomial.C (Polynomial.C c⁻¹) * Ψ with h_psi_prop
  have h_nat_degree_bound : def_scaled_psii.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (by rw [hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1])
  have h_irreducible : Irreducible def_scaled_psii := (irreducible_isUnit_mul
    (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2
        (inv_ne_zero hc0))))).2 psi_irreducible
  have hG : Irreducible (def_scaled_psii.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))) :=
    (h_nat_degree_bound.irreducible_iff_irreducible_map_fraction_map).1 h_irreducible
  set φ := RatFunc.algEquivOfTranscendental x hx
  set P := (def_scaled_psii.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))).map φ.toRingEquiv.toRingHom with hP
  have hPirr : Irreducible P :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.toRingEquiv)).2 hG
  have h_monic_3 : P.Monic := (h_nat_degree_bound.map _).map _
  have hPdeg : P.natDegree = Φ.totalDegree := by
    rw [(h_nat_degree_bound.map _).natDegree_map, h_nat_degree_bound.natDegree_map, h_psi_prop,
      Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.2 (inv_ne_zero hc0)), total_degree_bound]
  have h_deriv_approx : Polynomial.aeval y P = 0 := by
    have hg : (algebraMap ℂ⟮x⟯ L).comp ((φ.toRingEquiv.toRingHom).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ))) =
        (Polynomial.aeval x : Polynomial ℂ →ₐ[ℂ] L).toRingHom := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, φ, RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    rw [hP, Polynomial.map_map, Polynomial.aeval_def, Polynomial.eval₂_map, hg, h_psi_prop,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, hΨ, eval2_transformed_eq_aeval, h0, mul_zero]
  have exists_orthogonal_nilpotent_element : P = minpoly ℂ⟮x⟯ y := minpoly.eq_of_irreducible_of_monic hPirr h_deriv_approx h_monic_3
  have hint : IsIntegral ℂ⟮x⟯ y := ⟨P, h_monic_3, h_deriv_approx⟩
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hxy]; trivial
    have hle := IntermediateField.adjoin_le_subfield ℂ {x, y}
      (K := (IntermediateField.adjoin ℂ⟮x⟯ {y}).toSubfield) ?_ ?_
    · exact hle hz
    · rintro _ ⟨c, rfl⟩
      exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem ⟨algebraMap ℂ L c,
        ℂ⟮x⟯.algebraMap_mem c⟩
    · intro w hw
      rcases hw with h | h
      · rw [h]; exact (IntermediateField.adjoin ℂ⟮x⟯ {y}).algebraMap_mem (AdjoinSimple.gen ℂ x)
      · rw [Set.mem_singleton_iff.mp h]; exact IntermediateField.subset_adjoin _ _ rfl
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← exists_orthogonal_nilpotent_element,
    hPdeg]

theorem valuation_sum_equals_degree_product (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) :
    ∃ T : Finset (Valuation L Γ), (∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (Polynomial.aeval x f) < 1) ∧
      (∀ v ∈ T, 1 ≤ valuation_int_part (v (Polynomial.aeval x f))) ∧
      ∑ v ∈ T, (valuation_int_part (v (Polynomial.aeval x f))).toNat = Φ.totalDegree * f.natDegree := by
  obtain ⟨hL, hx, hxy, phi_zero, -⟩ := hP.field
  have hrank : finrank ℂ⟮x⟯ L = Φ.totalDegree :=
    transcendence_degree_formula_valuation_classification_dedekind Φ hP.irreducible_of_monic_mod_maximal.1 (hP.inf _ rfl).1 x y hx hxy phi_zero
  set const_in_poly_filtration := f.map (Int.castRingHom ℂ) with hfC
  have hfx : Polynomial.aeval x f = Polynomial.aeval x const_in_poly_filtration := by
    rw [hfC, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hsep : const_in_poly_filtration.Separable := by
    have h := hP.cover.1.1.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
      from RingHom.ext_int _ _] at h
  have rational_in_zmultiples_implies_zero : const_in_poly_filtration ≠ 0 := fun h => Polynomial.not_separable_zero (h ▸ hsep)
  have hnd : const_in_poly_filtration.roots.Nodup := Polynomial.nodup_roots hsep
  set S := const_in_poly_filtration.roots.toFinset with hS
  have hcard : S.card = f.natDegree := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hfC,
      Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective]
  have H_product_rule : const_in_poly_filtration = Polynomial.C const_in_poly_filtration.leadingCoeff * ∏ a ∈ S, (Polynomial.X - Polynomial.C a) := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := const_in_poly_filtration) IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
  have hfv : ∀ v : Valuation L Γ, theory_with_continuous_lub ℂ v →
      v (Polynomial.aeval x f) = ∏ a ∈ S, v (x - algebraMap ℂ L a) := by
    intro v boolean_component_weight
    rw [hfx, H_product_rule, map_mul, Polynomial.aeval_C, map_mul,
      valuation_trivial_on_base_field_valuation_classification_dedekind v boolean_component_weight _ (Polynomial.leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero), one_mul, map_prod, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hA : ∀ a : ℂ, ∃ T : Finset (Valuation L Γ),
      (∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (x - algebraMap ℂ L a) < 1) ∧
      ∑ v ∈ T, (valuation_int_part (v (x - algebraMap ℂ L a))).toNat = finrank ℂ⟮x⟯ L :=
    fun a => (valuation_sum_equals_degree_valuation_classification_dedekind hL x hx a).2
  choose good_subring_structure h_witness_6 using hA
  have house_one_le_one_house_function_and_theta_polynomials : ∀ a b : ℂ, a ≠ b → ∀ v : Valuation L Γ, theory_with_continuous_lub ℂ v →
      v (x - algebraMap ℂ L a) < 1 → v (x - algebraMap ℂ L b) = 1 := by
    intro a b hab v boolean_component_weight h
    have hc := valuation_trivial_on_base_field_valuation_classification_dedekind v boolean_component_weight (a - b) (sub_ne_zero.2 hab)
    have e : x - algebraMap ℂ L b = algebraMap ℂ L (a - b) + (x - algebraMap ℂ L a) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hc]; exact h), hc]
  have val_eval_eq_sub : ∀ a ∈ S, ∀ v ∈ good_subring_structure a, v (Polynomial.aeval x f) = v (x - algebraMap ℂ L a) := by
    intro a ha v boolean_component_weight
    obtain ⟨h_weight_cond_3, hva⟩ := ((h_witness_6 a).1 v).1 boolean_component_weight
    rw [hfv v h_weight_cond_3.1, ← Finset.mul_prod_erase S _ ha, Finset.prod_eq_one, mul_one]
    intro b hb
    exact house_one_le_one_house_function_and_theta_polynomials a b (Finset.ne_of_mem_erase hb).symm v h_weight_cond_3.1 hva
  have hmem : ∀ v, v ∈ S.biUnion good_subring_structure ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (Polynomial.aeval x f) < 1 := by
    intro v
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, boolean_component_weight⟩
      refine ⟨(((h_witness_6 a).1 v).1 boolean_component_weight).1, ?_⟩
      rw [val_eval_eq_sub a ha v boolean_component_weight]
      exact (((h_witness_6 a).1 v).1 boolean_component_weight).2
    · rintro ⟨h_weight_cond_3, hlt⟩
      rw [hfv v h_weight_cond_3.1] at hlt
      by_contra hno
      simp only [not_exists, not_and] at hno
      have h1 : 1 ≤ ∏ a ∈ S, v (x - algebraMap ℂ L a) := Finset.one_le_prod fun a ha =>
        not_lt.1 fun h => hno a ha (((h_witness_6 a).1 v).2 ⟨h_weight_cond_3, h⟩)
      exact absurd hlt (not_lt.2 h1)
  have hdisj : (S : Set ℂ).PairwiseDisjoint good_subring_structure := by
    intro a _ b _ kernel_nonzero_3
    refine Finset.disjoint_left.2 fun v boolean_component_weight hv' => ?_
    obtain ⟨h_weight_cond_3, hva⟩ := ((h_witness_6 a).1 v).1 boolean_component_weight
    exact (((h_witness_6 b).1 v).1 hv').2.ne (house_one_le_one_house_function_and_theta_polynomials a b kernel_nonzero_3 v h_weight_cond_3.1 hva)
  refine ⟨S.biUnion good_subring_structure, hmem, fun v boolean_component_weight => ?_, ?_⟩
  · obtain ⟨h_weight_cond_3, hlt⟩ := (hmem v).1 boolean_component_weight
    have kernel_nonzero_3 : v (Polynomial.aeval x f) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, hfx]
      exact fun h => hx ⟨const_in_poly_filtration, rational_in_zmultiples_implies_zero, h⟩
    have := (lt_one_iff_log_pos_v2 _ kernel_nonzero_3 (h_weight_cond_3.1.1 _)).1 hlt
    omega
  · rw [Finset.sum_biUnion hdisj]
    have hq : ∀ a ∈ S, ∑ v ∈ good_subring_structure a, (valuation_int_part (v (Polynomial.aeval x f))).toNat =
        finrank ℂ⟮x⟯ L := by
      intro a ha
      rw [← (h_witness_6 a).2]
      exact Finset.sum_congr rfl fun v boolean_component_weight => by rw [val_eval_eq_sub a ha v boolean_component_weight]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul, hcard, hrank, mul_comm]

def gamma_of_int (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem gamma_reconstruction (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ = gamma_of_int (valuation_int_part γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold log_cubed_bound at hl
  unfold valuation_int_part gamma_of_int
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg] at hl ⊢
  congr 1
  rw [← hl]
  rfl

theorem gamma_of_int_antitone (a b : ℤ) : gamma_of_int a ≤ gamma_of_int b ↔ b ≤ a := by
  unfold gamma_of_int
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem gamma_of_int_mul (a b : ℤ) :
    gamma_of_int a * gamma_of_int b = gamma_of_int (a + b) := by
  unfold gamma_of_int
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  apply ofLex.injective
  simp
  try ring

theorem gamma_of_int_zero : gamma_of_int 0 = 1 := by
  unfold gamma_of_int
  simp
  rfl

theorem gamma_of_int_pow (k : ℕ) : gamma_of_int 1 ^ k = gamma_of_int k := by
  induction k with
  | zero => simp [gamma_of_int_zero]
  | succ k ih => rw [pow_succ, ih, gamma_of_int_mul]; push_cast; rfl

theorem valuation_nonzero_element_is_gamma_of_int {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (x : L) (hx : x ≠ 0) : v x = gamma_of_int (valuation_int_part (v x)) :=
  gamma_reconstruction _ ((Valuation.ne_zero_iff v).mpr hx) (boolean_component_weight.1 x)

theorem valuation_trivial_on_complex_valuation_classification_dedekind_3 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [valuation_nonzero_element_is_gamma_of_int v boolean_component_weight _ ((map_ne_zero (algebraMap ℂ L)).mpr hc), boolean_component_weight.2 c, gamma_of_int_zero]

theorem valuation_complex_le_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [valuation_trivial_on_complex_valuation_classification_dedekind_3 v boolean_component_weight c hc]

theorem unit_valuation_properties_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (π : L) (hπ : valuation_int_part (v π) = 1) : π ≠ 0 ∧ v π = gamma_of_int 1 := by
  have h0 : π ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at hπ
  exact ⟨h0, by rw [valuation_nonzero_element_is_gamma_of_int v boolean_component_weight π h0, hπ]⟩

theorem valuation_pi_dominates_small {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (π : L) (hπ : valuation_int_part (v π) = 1) (x : L) (hx : v x < 1) : v x ≤ v π := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨n, hn⟩ : ∃ n, v x = gamma_of_int n := ⟨_, valuation_nonzero_element_is_gamma_of_int v boolean_component_weight x h0⟩
  rw [(unit_valuation_properties_valuation_classification_dedekind v boolean_component_weight π hπ).2, hn, gamma_of_int_antitone]
  rw [hn, ← gamma_of_int_zero] at hx
  have : ¬ n ≤ 0 := fun h => (not_le.mpr hx) ((gamma_of_int_antitone _ _).mpr h)
  omega

theorem valuation_pi_power_dominates {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (π : L) (hπ : valuation_int_part (v π) = 1) (x : L) (hx : x ≠ 0) : ∃ c : ℕ, v π ^ c ≤ v x := by
  obtain ⟨n, hn⟩ : ∃ n, v x = gamma_of_int n := ⟨_, valuation_nonzero_element_is_gamma_of_int v boolean_component_weight x hx⟩
  refine ⟨n.toNat, ?_⟩
  rw [(unit_valuation_properties_valuation_classification_dedekind v boolean_component_weight π hπ).2, gamma_of_int_pow, hn, gamma_of_int_antitone]
  omega

theorem valuation_unit_power_monotone {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (π : L) (hπ : valuation_int_part (v π) = 1) (a b : ℕ) (hab : a ≤ b) :
    v π ^ b ≤ v π ^ a := by
  rw [(unit_valuation_properties_valuation_classification_dedekind v boolean_component_weight π hπ).2, gamma_of_int_pow, gamma_of_int_pow, gamma_of_int_antitone]
  exact_mod_cast hab

theorem valuation_unit_lt_one {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (π : L) (hπ : valuation_int_part (v π) = 1) : v π < 1 := by
  rw [(unit_valuation_properties_valuation_classification_dedekind v boolean_component_weight π hπ).2, ← gamma_of_int_zero]
  refine lt_of_le_of_ne ((gamma_of_int_antitone _ _).mpr (by norm_num)) (fun e => ?_)
  have := (gamma_of_int_antitone 0 1).mp e.ge
  omega

def valuation_ring_of_integers {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : theory_with_continuous_lub ℂ v) :
    Subalgebra ℂ L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact mul_le_one' ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' c := valuation_complex_le_one v boolean_component_weight c

theorem valuation_ring_closed_under_aeval {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (x : L) (hx : v x ≤ 1) (g : Polynomial ℂ) :
    v (Polynomial.aeval x g) ≤ 1 := by
  have h := (Polynomial.aeval (⟨x, hx⟩ : valuation_ring_of_integers v boolean_component_weight) g).2
  have e : ((Polynomial.aeval (⟨x, hx⟩ : valuation_ring_of_integers v boolean_component_weight) g : valuation_ring_of_integers v boolean_component_weight) : L) =
      Polynomial.aeval x g :=
    (Polynomial.aeval_algHom_apply (valuation_ring_of_integers v boolean_component_weight).val _ g).symm
  rw [← e]
  exact h

def iterated_eval_hom {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) :
    Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.aeval p0).toRingHom y

theorem iterated_eval_hom_const {A : Type} [CommRing A] [Algebra ℂ A] (p0 y : A) (g : Polynomial ℂ) :
    iterated_eval_hom p0 y (Polynomial.C g) = Polynomial.aeval p0 g := by
  simp [iterated_eval_hom]

theorem iterated_eval_hom_natural {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (p0 y : A) (P : Polynomial (Polynomial ℂ)) :
    φ (iterated_eval_hom p0 y P) = iterated_eval_hom (φ p0) (φ y) P := by
  show φ.toRingHom (Polynomial.eval₂ (Polynomial.aeval p0).toRingHom y P) =
    Polynomial.eval₂ (Polynomial.aeval (φ p0)).toRingHom (φ y) P
  rw [Polynomial.hom_eval₂]
  congr 1
  apply Polynomial.ringHom_ext
  · intro q
    simp
  · simp

theorem iterated_eval_valuation_bound {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) (P : Polynomial (Polynomial ℂ)) :
    v (iterated_eval_hom x y P) ≤ 1 := by
  have h := (iterated_eval_hom (⟨x, hx⟩ : valuation_ring_of_integers v boolean_component_weight) ⟨y, hy⟩ P).2
  have e := iterated_eval_hom_natural (valuation_ring_of_integers v boolean_component_weight).val ⟨x, hx⟩ ⟨y, hy⟩ P
  have e2 : iterated_eval_hom x y P =
      ((iterated_eval_hom (⟨x, hx⟩ : valuation_ring_of_integers v boolean_component_weight) ⟨y, hy⟩ P : valuation_ring_of_integers v boolean_component_weight) : L) :=
    e.symm
  rw [e2]
  exact h

theorem iterated_eval_lipschitz {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (p0 x y : L) (hp : v p0 ≤ 1) (hx : v x ≤ 1) (hy : v y ≤ 1)
    (P : Polynomial (Polynomial ℂ)) :
    v (iterated_eval_hom p0 x P - iterated_eval_hom p0 y P) ≤ v (x - y) := by
  set O := valuation_ring_of_integers v boolean_component_weight
  let f : Polynomial ℂ →+* O := (Polynomial.aeval (⟨p0, hp⟩ : O)).toRingHom
  obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : O) ⟨y, hy⟩ (P.map f)
  have e : ∀ z : O, iterated_eval_hom p0 (z : L) P = (((P.map f).eval z : O) : L) := by
    intro z
    have := iterated_eval_hom_natural O.val ⟨p0, hp⟩ z P
    rw [← Polynomial.eval₂_eq_eval_map]
    exact this.symm
  have e1 := e ⟨x, hx⟩
  have e2 := e ⟨y, hy⟩
  simp only at e1 e2
  rw [e1, e2, ← Subalgebra.coe_sub, hk, Subalgebra.coe_mul, map_mul]
  exact mul_le_of_le_one_right' k.2

theorem approximation_by_polynomials {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (π : L) (hπ : valuation_int_part (v π) = 1)
    (hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1) (N : ℕ) :
    ∀ w, v w ≤ 1 → ∃ U : Polynomial ℂ, v (w - Polynomial.aeval π U) ≤ v π ^ N := by
  obtain ⟨pi_ne_zero_2, -⟩ := unit_valuation_properties_valuation_classification_dedekind v boolean_component_weight π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr pi_ne_zero_2)
  induction N with
  | zero =>
    intro w hw
    exact ⟨0, by simpa using hw⟩
  | succ N ih =>
    intro w hw
    obtain ⟨g, hg⟩ := hres w hw
    have hle := valuation_pi_dominates_small v boolean_component_weight π hπ _ hg
    have h_sum_eq_min : π * ((w - algebraMap ℂ L g) / π) = w - algebraMap ℂ L g := by
      field_simp
    have hw' : v ((w - algebraMap ℂ L g) / π) ≤ 1 := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, h_sum_eq_min, mul_one]
      exact hle
    obtain ⟨U, hU⟩ := ih _ hw'
    refine ⟨Polynomial.C g + Polynomial.X * U, ?_⟩
    have e : w - Polynomial.aeval π (Polynomial.C g + Polynomial.X * U) =
        π * ((w - algebraMap ℂ L g) / π - Polynomial.aeval π U) := by
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_sub, h_sum_eq_min]
      ring
    rw [e, map_mul, pow_succ']
    exact mul_le_mul' le_rfl hU

theorem derivative_valuation_drop {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ)
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (π : L) (hπ : valuation_int_part (v π) = 1) :
    ∀ N : ℕ, ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ v π ^ (N + 1) →
      v (Polynomial.aeval π (Polynomial.derivative G)) ≤ v π ^ N := by
  obtain ⟨pi_ne_zero_2, -⟩ := unit_valuation_properties_valuation_classification_dedekind v boolean_component_weight π hπ
  have hpos : 0 < v π := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr pi_ne_zero_2)
  have hϖ := valuation_unit_lt_one v boolean_component_weight π hπ
  have hint : ∀ G : Polynomial ℂ, v (Polynomial.aeval π G) ≤ 1 :=
    fun G => valuation_ring_closed_under_aeval v boolean_component_weight π (le_of_lt hϖ) G
  intro N
  induction N with
  | zero =>
    intro G _
    simpa using hint _
  | succ n ih =>
    intro G hG
    have h_frobenius_defect_eq := Polynomial.X_mul_divX_add G
    have homogeneous_form_eval_diophantine_approximation_main_2 : Polynomial.aeval π G =
        π * Polynomial.aeval π G.divX + algebraMap ℂ L (G.coeff 0) := by
      conv_lhs => rw [← h_frobenius_defect_eq]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have homogeneous_poly_deriv_at_zero : Polynomial.derivative G =
        G.divX + Polynomial.X * Polynomial.derivative G.divX := by
      conv_lhs => rw [← h_frobenius_defect_eq]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_C, one_mul, add_zero]
    have h_pi_pow_ne_zero : v π ^ (n + 1 + 1) ≤ v π := by
      simpa using valuation_unit_power_monotone v boolean_component_weight π hπ 1 (n + 1 + 1) (by omega)
    have h0 : G.coeff 0 = 0 := by
      by_contra hc
      have e : algebraMap ℂ L (G.coeff 0) =
          Polynomial.aeval π G - π * Polynomial.aeval π G.divX := by
        rw [homogeneous_form_eval_diophantine_approximation_main_2]
        ring
      have h1 : v (algebraMap ℂ L (G.coeff 0)) < 1 := by
        rw [e]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (hG.trans h_pi_pow_ne_zero) hϖ) ?_)
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hint _)) hϖ
      rw [valuation_trivial_on_complex_valuation_classification_dedekind_3 v boolean_component_weight _ hc] at h1
      exact lt_irrefl _ h1
    have h1 : v (Polynomial.aeval π G.divX) ≤ v π ^ (n + 1) := by
      rw [← mul_le_mul_iff_right₀ hpos, ← map_mul, ← pow_succ']
      have e : π * Polynomial.aeval π G.divX = Polynomial.aeval π G := by
        rw [homogeneous_form_eval_diophantine_approximation_main_2, h0, map_zero, add_zero]
      rw [e]
      exact hG
    have h2 := ih G.divX h1
    rw [homogeneous_poly_deriv_at_zero, map_add, map_mul, Polynomial.aeval_X]
    refine (v.map_add _ _).trans (max_le h1 ?_)
    rw [map_mul, pow_succ']
    exact mul_le_mul' le_rfl h2

theorem derivation_iterated_eval_formula (P : Polynomial (Polynomial ℂ)) :
    ∃ P' : Polynomial (Polynomial ℂ), ∀ (A : Type) [CommRing A] [Algebra ℂ A]
      (δ : Derivation ℂ A A) (p0 y : A),
      δ (iterated_eval_hom p0 y P) = iterated_eval_hom p0 y P' * δ p0 +
        iterated_eval_hom p0 y (Polynomial.derivative P) * δ y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    intro A _ _ δ p0 y
    rw [map_add, map_add, Polynomial.derivative_add, map_add, map_add, hp' A δ p0 y,
      hq' A δ p0 y]
    ring
  | monomial n a =>
    refine ⟨Polynomial.monomial n (Polynomial.derivative a), ?_⟩
    intro A _ _ δ p0 y
    simp only [iterated_eval_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.derivative_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem clear_denominator_for_adic_element {L : Type} [Field L] [Algebra ℂ L] (π : L)
    (p : Polynomial ℂ⟮π⟯) : ∃ (P : Polynomial (Polynomial ℂ)) (s : Polynomial ℂ),
      Polynomial.aeval π s ≠ 0 ∧ P.map (Polynomial.aeval π).toRingHom =
        Polynomial.C (Polynomial.aeval π s) * p.map (algebraMap ℂ⟮π⟯ L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨valuation_subring_matrix_transfer, s1, hs1, e1⟩ := hp
    obtain ⟨lie_adjoint_and_bilinear_forms, s2, pfaffian_as_determinant_of_submatrix, e2⟩ := hq
    refine ⟨Polynomial.C s2 * valuation_subring_matrix_transfer + Polynomial.C s1 * lie_adjoint_and_bilinear_forms, s1 * s2, by simp [hs1, pfaffian_as_determinant_of_submatrix], ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e1, e2, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (c : L)).mp c.2
    by_cases hs : Polynomial.aeval π s = 0
    · have hc : c = 0 := by
        apply Subtype.ext
        simp [hrs, hs]
      refine ⟨0, 1, by simp, ?_⟩
      simp [hc]
    · refine ⟨Polynomial.monomial n r, s, hs, ?_⟩
      simp only [Polynomial.map_monomial, Polynomial.C_mul_monomial]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem nondegenerate_bivariate_polynomial {L : Type} [Field L] [Algebra ℂ L] (π : L) (hπ : Transcendental ℂ π)
    (hfin : FiniteDimensional ℂ⟮π⟯ L) (u : L) :
    ∃ P : Polynomial (Polynomial ℂ), iterated_eval_hom π u P = 0 ∧
      iterated_eval_hom π u (Polynomial.derivative P) ≠ 0 := by
  have hex : ∃ n, ∃ P : Polynomial (Polynomial ℂ),
      P ≠ 0 ∧ iterated_eval_hom π u P = 0 ∧ P.natDegree = n := by
    obtain ⟨p, hp0, hpu⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℂ⟮π⟯) u
    obtain ⟨P, s, hs, hP⟩ := clear_denominator_for_adic_element π p
    refine ⟨P.natDegree, P, ?_, ?_, rfl⟩
    · rintro rfl
      rw [Polynomial.map_zero] at hP
      rcases mul_eq_zero.mp hP.symm with h | h
      · exact hs (Polynomial.C_eq_zero.mp h)
      · exact hp0 (Polynomial.map_injective _ (algebraMap ℂ⟮π⟯ L).injective (by simpa using h))
    · have e : iterated_eval_hom π u P = (P.map (Polynomial.aeval π).toRingHom).eval u := by
        simp only [iterated_eval_hom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_eval_map]
      rw [e, hP, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap, hpu,
        mul_zero]
  classical
  obtain ⟨P, hP0, surj_witness, h_find_spec⟩ := Nat.find_spec hex
  refine ⟨P, surj_witness, fun hd => ?_⟩
  have quadratic_form_real_part_nonnegativity : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, iterated_eval_hom_const] at surj_witness
    apply hπ
    refine ⟨P.coeff 0, ?_, surj_witness⟩
    intro hc
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have moller_character_formula : Polynomial.derivative P ≠ 0 :=
    fun h => quadratic_form_real_part_nonnegativity (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative P).natDegree < Nat.find hex := by
    rw [← h_find_spec]
    exact Polynomial.natDegree_derivative_lt quadratic_form_real_part_nonnegativity
  exact Nat.find_min hex hlt ⟨_, moller_character_formula, hd, rfl⟩

theorem derivation_valuation_bound_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) (v : Valuation L Γ)
    (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (π : L) (hπ : valuation_int_part (v π) = 1) (D : Derivation ℂ L L) (u : L) (hu : v u ≤ 1) :
    v (D u) ≤ v (D π) := by
  have intertwining_structured_decomposition_partition_3 : theory_with_continuous_lub ℂ v := boolean_component_weight.1
  have hϖ := valuation_unit_lt_one v intertwining_structured_decomposition_partition_3 π hπ
  have h_level_bound : v π ≤ 1 := le_of_lt hϖ
  have pi_t_ne_zero : Transcendental ℂ π := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 π halg
    have := intertwining_structured_decomposition_partition_3.2 c
    rw [hc, hπ] at this
    exact one_ne_zero this
  have hfin : FiniteDimensional ℂ⟮π⟯ L := (valuation_sum_equals_degree_valuation_classification_dedekind hL π pi_t_ne_zero 0).1
  have hres : ∀ w, v w ≤ 1 → ∃ c : ℂ, v (w - algebraMap ℂ L c) < 1 := fun w hw =>
    approximation_by_base_field_valuation_approximation_and_transfer v (fun c hc => valuation_trivial_on_complex_valuation_classification_dedekind_3 v intertwining_structured_decomposition_partition_3 c hc) pi_t_ne_zero hϖ hw
  obtain ⟨P, hP0, h_divides⟩ := nondegenerate_bivariate_polynomial π pi_t_ne_zero hfin u
  obtain ⟨c, hc⟩ := valuation_pi_power_dominates v intertwining_structured_decomposition_partition_3 π hπ _ h_divides
  obtain ⟨U, hU⟩ := approximation_by_polynomials v intertwining_structured_decomposition_partition_3 π hπ hres (c + 1) u hu
  obtain ⟨P', hP'⟩ := derivation_iterated_eval_formula P
  have hLc := hP' L D π u
  rw [hP0, map_zero] at hLc
  have hBc := hP' (Polynomial ℂ) Polynomial.derivative' Polynomial.X U
  simp only [Polynomial.derivative'_apply, Polynomial.derivative_X, mul_one] at hBc
  have h_analytic_at_4 : v (Polynomial.aeval π U) ≤ 1 := valuation_ring_closed_under_aeval v intertwining_structured_decomposition_partition_3 π h_level_bound U
  have iterated_eval_eq : ∀ R, Polynomial.aeval π (iterated_eval_hom Polynomial.X U R) =
      iterated_eval_hom π (Polynomial.aeval π U) R := by
    intro R
    have := iterated_eval_hom_natural (Polynomial.aeval π : Polynomial ℂ →ₐ[ℂ] L) Polynomial.X U R
    rwa [Polynomial.aeval_X] at this
  have hQ : v (Polynomial.aeval π (iterated_eval_hom Polynomial.X U P)) ≤ v π ^ (c + 1) := by
    rw [iterated_eval_eq, ← sub_zero (iterated_eval_hom π (Polynomial.aeval π U) P), ← hP0]
    refine (iterated_eval_lipschitz v intertwining_structured_decomposition_partition_3 π _ u h_level_bound h_analytic_at_4 hu P).trans ?_
    rw [Valuation.map_sub_swap]
    exact hU
  have const_in_ideal := derivative_valuation_drop v intertwining_structured_decomposition_partition_3 π hπ c _ hQ
  rw [hBc, map_add, map_mul, iterated_eval_eq, iterated_eval_eq] at const_in_ideal
  have hs : v (Polynomial.aeval π (Polynomial.derivative U)) ≤ 1 :=
    valuation_ring_closed_under_aeval v intertwining_structured_decomposition_partition_3 π h_level_bound _
  have ha := iterated_eval_lipschitz v intertwining_structured_decomposition_partition_3 π u _ h_level_bound hu h_analytic_at_4 P'
  have hb := iterated_eval_lipschitz v intertwining_structured_decomposition_partition_3 π u _ h_level_bound hu h_analytic_at_4 (Polynomial.derivative P)
  have house_pow_le_pow_house : v π ^ (c + 1) ≤ v π ^ c := valuation_unit_power_monotone v intertwining_structured_decomposition_partition_3 π hπ _ _ (by omega)
  set s := Polynomial.aeval π (Polynomial.derivative U)
  set a := iterated_eval_hom π u P'
  set b := iterated_eval_hom π u (Polynomial.derivative P)
  set a' := iterated_eval_hom π (Polynomial.aeval π U) P'
  set b' := iterated_eval_hom π (Polynomial.aeval π U) (Polynomial.derivative P)
  have hr : v (a + b * s) ≤ v π ^ c := by
    have e : a + b * s = (a - a') + (b - b') * s + (a' + b' * s) := by ring
    rw [e]
    refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) const_in_ideal)
    · exact (ha.trans hU).trans house_pow_le_pow_house
    · rw [map_mul]
      exact (mul_le_of_le_one_right' hs).trans ((hb.trans hU).trans house_pow_le_pow_house)
  have corollary_Q : b ≠ 0 := h_divides
  have e1 : b * ((a + b * s) / b) = a + b * s := by field_simp
  have v_le_bound_expr : D u = (s - (a + b * s) / b) * D π := by
    apply mul_left_cancel₀ corollary_Q
    linear_combination (-1 : L) * hLc + D π * e1
  rw [v_le_bound_expr, map_mul]
  refine mul_le_of_le_one_left' ?_
  refine (v.map_sub _ _).trans (max_le hs ?_)
  have hvb : 0 < v b := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr corollary_Q)
  rw [← mul_le_mul_iff_right₀ hvb, ← map_mul, e1, mul_one]
  exact hr.trans hc

theorem valuation_group_trivial_element (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl' : (ofLex (Multiplicative.toAdd g)).1 = 0 := by simpa [log_cubed_bound] using hl
  have ho' : (ofLex (Multiplicative.toAdd g)).2 = 0 := by simpa [valuation_int_part] using ho
  have hg : g = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext
    · simpa using hl'
    · simpa using ho'
  rw [hg]
  rfl

theorem valuation_bounded_on_complex {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h0 : v (algebraMap ℂ L c) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (map_ne_zero _).mpr hc
    rw [valuation_group_trivial_element _ h0 (boolean_component_weight.1.1 _) (boolean_component_weight.1.2 c)]

theorem exists_formal_derivative_on_ratfunc (K : Type) [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), d RatFunc.X = 1 := by
  have : Algebra.FormallyEtale (Polynomial K) (RatFunc K) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Polynomial K))
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (Polynomial K) (RatFunc K)
  let g : Ω[Polynomial K⁄K] →ₗ[Polynomial K] RatFunc K :=
    (Algebra.linearMap (Polynomial K) (RatFunc K)).comp
      (KaehlerDifferential.polynomialEquiv K).toLinearMap
  refine ⟨(hb.lift g).compDer (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  change hb.lift g (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1
  rw [← RatFunc.algebraMap_X,
    ← KaehlerDifferential.map_D K K (Polynomial K) (RatFunc K), hb.lift_eq]
  simp [g, KaehlerDifferential.polynomialEquiv_D]

theorem exists_derivation_sending_transcendental_to_one {L : Type} [Field L] [Algebra ℂ L] (x : L) (hx : Transcendental ℂ x)
    [FiniteDimensional ℂ⟮x⟯ L] : ∃ E : Derivation ℂ L L, E x = 1 := by
  obtain ⟨d, hd⟩ := exists_formal_derivative_on_ratfunc ℂ
  let e := RatFunc.algEquivOfTranscendental x hx
  let d' : Derivation ℂ ℂ⟮x⟯ ℂ⟮x⟯ := Derivation.mk'
    ((e.toLinearEquiv.toLinearMap.comp d.toLinearMap).comp e.symm.toLinearEquiv.toLinearMap)
    (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
  have alg_map_ker : ∀ c : ℂ, d' (algebraMap ℂ ℂ⟮x⟯ c) = 0 := fun c => d'.map_algebraMap c
  have gen_derivative_eq_one : d' (IntermediateField.AdjoinSimple.gen ℂ x) = 1 := by
    change e (d (e.symm _)) = 1
    rw [RatFunc.algEquivOfTranscendental_symm_gen, hd, map_one]
  let : Differential ℂ⟮x⟯ :=
    ⟨Derivation.mk' d'.toLinearMap.toAddMonoidHom.toIntLinearMap (fun a b => d'.leibniz a b)⟩
  let := Differential.differentialFiniteDimensional ℂ⟮x⟯ L
  have := Differential.differentialAlgebraFiniteDimensional (F := ℂ⟮x⟯) (K := L)
  have hE : ∀ u : ℂ⟮x⟯, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ⟮x⟯ L u) =
      algebraMap ℂ⟮x⟯ L (d' u) := fun u => by
    rw [DifferentialAlgebra.deriv_algebraMap]
    rfl
  have hc : ∀ c : ℂ, (Differential.deriv : Derivation ℤ L L) (algebraMap ℂ L c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hE, alg_map_ker, map_zero]
  refine ⟨Derivation.mk'
    { toFun := (Differential.deriv : Derivation ℤ L L)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c u => by
        rw [Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
          RingHom.id_apply, Algebra.smul_def] }
    (fun a b => Derivation.leibniz _ a b), ?_⟩
  change (Differential.deriv : Derivation ℤ L L) x = 1
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen ℂ x, hE, gen_derivative_eq_one, map_one]

theorem derivation_vanishes_on_adjoin_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (x : L) (F : Derivation ℂ L L)
    (hF : F x = 0) : ∀ c ∈ ℂ⟮x⟯, F c = 0 := by
  let K0 : IntermediateField ℂ L :=
    { carrier := {u | F u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [F.map_add, ha, hb, add_zero]
      zero_mem' := by simp
      algebraMap_mem' := fun c => F.map_algebraMap c
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [F.leibniz_inv, ha, smul_zero] }
  have hle : ℂ⟮x⟯ ≤ K0 := IntermediateField.adjoin_simple_le_iff.mpr hF
  exact fun c hc => hle hc

theorem derivation_vanishes_everywhere_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (x : L) [FiniteDimensional ℂ⟮x⟯ L]
    (F : Derivation ℂ L L) (hF : F x = 0) (u : L) : F u = 0 := by
  have hk := derivation_vanishes_on_adjoin_valuation_classification_dedekind x F hF
  let F' : Derivation ℂ⟮x⟯ L L := Derivation.mk'
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun c u => by
        rw [Algebra.smul_def, F.leibniz, show F (algebraMap ℂ⟮x⟯ L c) = 0 from hk _ c.2]
        simp [Algebra.smul_def] }
    (fun a b => F.leibniz a b)
  have hu : IsIntegral ℂ⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hsep : (minpoly ℂ⟮x⟯ u).Separable := (minpoly.irreducible hu).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval ℂ⟮x⟯ u)
  have h := F'.map_aeval (minpoly ℂ⟮x⟯ u) u
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  have h2 : F' u = F u := rfl
  rw [h2] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

theorem derivation_kahler_differential_characterization {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) (x : L)
    (hx : Transcendental ℂ x) :
    (∃ E : Derivation ℂ L L, E x = 1) ∧ ∀ E : Derivation ℂ L L, E x = 1 →
      (∀ ω : Ω[L⁄ℂ], ω = E.liftKaehlerDifferential ω • KaehlerDifferential.D ℂ L x) ∧
      ∀ ω ∈ kaehler_differential_submodule_heights_valuations_kahler ℂ L, ∀ v : Valuation L Γ, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → ∀ π : L, valuation_int_part (v π) = 1 →
        v (E.liftKaehlerDifferential ω) ≤ v (E π) := by
  have hfin : FiniteDimensional ℂ⟮x⟯ L := (valuation_sum_equals_degree_valuation_classification_dedekind hL x hx 0).1
  refine ⟨exists_derivation_sending_transcendental_to_one x hx, fun E hE => ?_⟩
  have h_dual_deriv_2 : ∀ u : L, KaehlerDifferential.D ℂ L u = E u • KaehlerDifferential.D ℂ L x := by
    intro u
    let G : Derivation ℂ L Ω[L⁄ℂ] := KaehlerDifferential.D ℂ L -
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)).compDer E
    have hG : ∀ φ : Module.Dual L Ω[L⁄ℂ], φ (G u) = 0 := by
      intro φ
      have := derivation_vanishes_everywhere_valuation_classification_dedekind x (φ.compDer G) (by simp [G, hE]) u
      simpa using this
    have := (Module.forall_dual_apply_eq_zero_iff L (G u)).mp hG
    simpa [G, sub_eq_zero] using this
  have fiber_product_construction : (LinearMap.id : Ω[L⁄ℂ] →ₗ[L] Ω[L⁄ℂ]) =
      (LinearMap.toSpanSingleton L Ω[L⁄ℂ] (KaehlerDifferential.D ℂ L x)) ∘ₗ
        E.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext u
    simp [h_dual_deriv_2 u, hE]
  refine ⟨fun ω => ?_, ?_⟩
  · have := congrArg (fun f => f ω) fiber_product_construction
    simpa using this
  intro ω hω v boolean_component_weight π hπ
  have hO : ∀ c : ℂ, algebraMap ℂ L c ∈ v.valuationSubring := fun c =>
    (Valuation.mem_valuationSubring_iff _ _).mpr (valuation_bounded_on_complex v boolean_component_weight c)
  have h1 := (Submodule.mem_iInf _).mp hω v.valuationSubring
  have h2 := (Submodule.mem_iInf _).mp h1 hO
  clear h1 hω
  induction h2 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hs
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, map_mul]
    have hc' : v c ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hc
    have hu' : v u ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp hu
    exact (mul_le_of_le_one_left' hc').trans (derivation_valuation_bound_valuation_classification_dedekind_2 hL v boolean_component_weight π hπ E u hu')
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  | smul a b _ hb =>
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (valuation_bounded_on_complex v boolean_component_weight a)).trans hb

theorem gamma_eq_one_from_trivial_valuation {γ : Γ} (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 0) : γ = 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  have h1 : ofLex (Multiplicative.toAdd a) = ((0 : ℝ), (0 : ℤ)) := Prod.ext hl (by omega)
  have h3 : a = 1 := by
    change Multiplicative.ofAdd (toLex (ofLex (Multiplicative.toAdd a))) = 1
    rw [h1]
    rfl
  rw [h3]
  rfl

theorem gamma_lt_one_from_valuation_conditions {γ : Γ} (hl : log_cubed_bound γ = 0) (ho : valuation_int_part γ = 1) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  change toLex (ofLex (Multiplicative.toAdd a)) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨hl, by omega⟩

theorem valuation_eq_one_on_nonzero_complex {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v)
    (c : ℂ) (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  refine gamma_eq_one_from_trivial_valuation ?_ (boolean_component_weight.1.1 _) (boolean_component_weight.1.2 c)
  rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap ℂ L).injective]
  exact hc

theorem valuation_le_one_on_complex_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (valuation_eq_one_on_nonzero_complex boolean_component_weight c hc).le

theorem approximation_by_complex_element {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L)
    {v : Valuation L Γ} (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (z : L) (hz : v z ≤ 1) :
    ∃ c : ℂ, v (z - algebraMap ℂ L c) < 1 := by
  obtain ⟨π, hπ⟩ := boolean_component_weight.2
  have h_level_bound : v π < 1 := gamma_lt_one_from_valuation_conditions (boolean_component_weight.1.1 π) hπ
  have pred_trace : Transcendental ℂ π := by
    intro ha
    obtain ⟨c, hc⟩ := hL.2 π ha
    have h0 := boolean_component_weight.1.2 c
    rw [hc, hπ] at h0
    exact one_ne_zero h0
  have := (valuation_sum_equals_degree_valuation_classification_dedekind hL π pred_trace 0).1
  exact approximation_by_base_field_valuation_approximation_and_transfer v (fun c hc => valuation_eq_one_on_nonzero_complex boolean_component_weight c hc) pred_trace h_level_bound hz

theorem two_variable_polynomial_valuation_characterization {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) (v : Valuation L Γ)
    (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (x y : L) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ x0 residual_vector : ℂ, ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P) < 1 ↔ MvPolynomial.eval ![x0, residual_vector] P = 0 := by
  obtain ⟨x0, hx0⟩ := approximation_by_complex_element hL boolean_component_weight x hx
  obtain ⟨residual_vector, hy0⟩ := approximation_by_complex_element hL boolean_component_weight y hy
  have hz : ∀ i : Fin 2, v (![x, y] i) ≤ 1 := fun i => by
    fin_cases i
    · simpa using hx
    · simpa using hy
  have z_decomposition : ∀ i : Fin 2, v (![x, y] i - algebraMap ℂ L (![x0, residual_vector] i)) < 1 := fun i => by
    fin_cases i
    · simpa using hx0
    · simpa using hy0
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      v (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] P)) < 1 := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      have e : MvPolynomial.aeval ![x, y] (p + q) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] (p + q))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] p)) +
            (MvPolynomial.aeval ![x, y] q - algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] q)) := by
        simp only [map_add]; ring
      rw [e]
      exact lt_of_le_of_lt (v.map_add _ _) (max_lt hp hq)
    | mul_X p i hp =>
      have e : MvPolynomial.aeval ![x, y] (p * MvPolynomial.X i) -
          algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] (p * MvPolynomial.X i))
          = (MvPolynomial.aeval ![x, y] p - algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] p)) *
              ![x, y] i +
            algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] p) *
              (![x, y] i - algebraMap ℂ L (![x0, residual_vector] i)) := by
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
      rw [e]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ v (MvPolynomial.aeval ![x, y] p -
              algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] p)) * 1 :=
              mul_le_mul' le_rfl (hz i)
          _ < 1 := by rwa [mul_one]
      · rw [map_mul]
        calc _ ≤ 1 * v (![x, y] i - algebraMap ℂ L (![x0, residual_vector] i)) :=
              mul_le_mul' (valuation_le_one_on_complex_valuation_classification_dedekind boolean_component_weight _) le_rfl
          _ < 1 := by rw [one_mul]; exact z_decomposition i
  refine ⟨x0, residual_vector, fun P => ?_⟩
  have hk := key P
  constructor
  · intro h
    by_contra kernel_nonzero_3
    have e1 := valuation_eq_one_on_nonzero_complex boolean_component_weight _ kernel_nonzero_3
    have e2 : algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] P) = MvPolynomial.aeval ![x, y] P -
        (MvPolynomial.aeval ![x, y] P - algebraMap ℂ L (MvPolynomial.eval ![x0, residual_vector] P)) := by ring
    have := lt_of_le_of_lt (v.map_sub _ _) (max_lt h hk)
    rw [← e2, e1] at this
    exact lt_irrefl _ this
  · intro h
    rw [h, map_zero, sub_zero] at hk
    exact hk

def gamma_element_from_integer (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valuation_int_part_of_gamma_element (k : ℤ) : valuation_int_part (gamma_element_from_integer k) = k := by
  unfold valuation_int_part gamma_element_from_integer
  simp

theorem gamma_element_order_reversal (k l : ℤ) : gamma_element_from_integer k < gamma_element_from_integer l ↔ l < k := by
  unfold gamma_element_from_integer
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem gamma_element_multiplicative (k l : ℤ) :
    gamma_element_from_integer (k + l) = gamma_element_from_integer k * gamma_element_from_integer l := by
  unfold gamma_element_from_integer
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem valuation_log_exp_roundtrip {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) : v a = gamma_element_from_integer (valuation_int_part (v a)) := by
  have h0 : v a ≠ 0 := (Valuation.ne_zero_iff v).mpr ha
  obtain ⟨z, hz⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hlg := boolean_component_weight.1 a
  rw [← hz] at hlg ⊢
  unfold log_cubed_bound at hlg
  unfold valuation_int_part gamma_element_from_integer
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg ⊢
  rw [neg_neg, ← hlg]
  rfl

theorem valuation_log_mul_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (v (a * b)) = valuation_int_part (v a) + valuation_int_part (v b) := by
  rw [map_mul, valuation_log_exp_roundtrip boolean_component_weight ha, valuation_log_exp_roundtrip boolean_component_weight hb, ← gamma_element_multiplicative]
  simp only [valuation_int_part_of_gamma_element]

theorem valuation_log_lt_iff_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a < v b ↔ valuation_int_part (v b) < valuation_int_part (v a) := by
  rw [valuation_log_exp_roundtrip boolean_component_weight ha, valuation_log_exp_roundtrip boolean_component_weight hb, gamma_element_order_reversal, valuation_int_part_of_gamma_element,
    valuation_int_part_of_gamma_element]

theorem valuation_log_le_iff_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ valuation_int_part (v b) ≤ valuation_int_part (v a) := by
  rw [← not_lt, ← not_lt, valuation_log_lt_iff_valuation_classification_dedekind_2 boolean_component_weight hb ha]

theorem valuation_log_eq_iff {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a = v b ↔ valuation_int_part (v a) = valuation_int_part (v b) := by
  constructor
  · intro h; rw [h]
  · intro h; rw [valuation_log_exp_roundtrip boolean_component_weight ha, valuation_log_exp_roundtrip boolean_component_weight hb, h]

theorem valuation_log_one_eq_zero : valuation_int_part (1 : Γ) = 0 := by
  have : (1 : Γ) = gamma_element_from_integer 0 := by
    unfold gamma_element_from_integer
    simp
    rfl
  rw [this, valuation_int_part_of_gamma_element]

theorem valuation_lt_one_iff_log_pos_valuation_classification_dedekind_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < valuation_int_part (v a) := by
  have h := valuation_log_lt_iff_valuation_classification_dedekind_2 boolean_component_weight ha one_ne_zero
  rwa [map_one, valuation_log_one_eq_zero] at h

theorem valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) : v a ≤ 1 ↔ 0 ≤ valuation_int_part (v a) := by
  have h := valuation_log_le_iff_valuation_classification_dedekind_2 boolean_component_weight ha one_ne_zero
  rwa [map_one, valuation_log_one_eq_zero] at h

theorem valuation_eq_one_iff_log_zero_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) : v a = 1 ↔ valuation_int_part (v a) = 0 := by
  have h := valuation_log_eq_iff boolean_component_weight ha one_ne_zero
  rwa [map_one, valuation_log_one_eq_zero] at h

theorem valuation_log_pow_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (v (a ^ n)) = n * valuation_int_part (v a) := by
  induction n with
  | zero => simp [valuation_log_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, valuation_log_mul_valuation_classification_dedekind_2 boolean_component_weight (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_log_inv_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) : valuation_int_part (v a⁻¹) = - valuation_int_part (v a) := by
  have h := valuation_log_mul_valuation_classification_dedekind_2 boolean_component_weight ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, map_one, valuation_log_one_eq_zero] at h
  omega

theorem valuation_algebraMap_eq_one_valuation_classification_dedekind_2 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  rw [valuation_eq_one_iff_log_zero_valuation_classification_dedekind_2 boolean_component_weight ((map_ne_zero _).mpr hc)]
  exact boolean_component_weight.2 c

theorem valuation_algebraMap_le_one_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_algebraMap_eq_one_valuation_classification_dedekind_2 boolean_component_weight hc).le

theorem derivation_valuation_bound_valuation_classification_dedekind_3 {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L)
    {v : Valuation L Γ} (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) {π : L} (hπ : valuation_int_part (v π) = 1) (D : Derivation ℂ L L)
    {g : L} (hg : g ≠ 0) (hm : 1 ≤ valuation_int_part (v g)) :
    (D π = 0 → D g = 0) ∧
      (D π ≠ 0 → D g ≠ 0 ∧ valuation_int_part (v (D g)) = valuation_int_part (v g) - 1 + valuation_int_part (v (D π))) := by
  have hp := boolean_component_weight.1
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at hπ
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, valuation_int_part (v g) = (m : ℤ) + 1 := ⟨(valuation_int_part (v g) - 1).toNat, by omega⟩
  have h_pi_in_subring : π ^ m ≠ 0 := pow_ne_zero _ pi_ne_zero_2
  have h_pi_pow_ne_zero_2 : π ^ (m + 1) ≠ 0 := pow_ne_zero _ pi_ne_zero_2
  set w := g / π ^ (m + 1) with hw
  have hw0 : w ≠ 0 := div_ne_zero hg h_pi_pow_ne_zero_2
  have h_approx_bound_9 : g = π ^ (m + 1) * w := by rw [hw]; field_simp
  have val_part_zero : valuation_int_part (v w) = 0 := by
    have := valuation_log_mul_valuation_classification_dedekind_2 hp h_pi_pow_ne_zero_2 hw0
    rw [← h_approx_bound_9, valuation_log_pow_valuation_classification_dedekind_2 hp pi_ne_zero_2, hπ] at this
    push_cast at this
    omega
  have h_bound_33 : v w ≤ 1 := (valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_3 hp hw0).mpr val_part_zero.ge
  have hC := derivation_valuation_bound_valuation_classification_dedekind_2 hL v boolean_component_weight π hπ D w h_bound_33
  have h_valuation_bound_7 : D g = ((m + 1 : ℕ) : L) * π ^ m * w * D π + π ^ (m + 1) * D w := by
    rw [h_approx_bound_9, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  constructor
  · intro h0
    rw [h0, map_zero] at hC
    have : D w = 0 := (Valuation.zero_iff v).mp (le_antisymm hC zero_le')
    rw [h_valuation_bound_7, h0, this]
    ring
  · intro h0
    have hn1 : ((m + 1 : ℕ) : L) ≠ 0 := by
      have := (map_ne_zero (algebraMap ℂ L)).mpr
        (show ((m + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
      rwa [map_natCast] at this
    have analytic_approx : ((m + 1 : ℕ) : L) * π ^ m * w * D π ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 h_pi_in_subring) hw0) h0
    have h_valuation_zero_2 : valuation_int_part (v (((m + 1 : ℕ) : L))) = 0 := by
      have h1 := valuation_algebraMap_eq_one_valuation_classification_dedekind_2 hp (c := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m)
      rw [map_natCast] at h1
      rw [h1, valuation_log_one_eq_zero]
    have h_valuation_shift : valuation_int_part (v (((m + 1 : ℕ) : L) * π ^ m * w * D π)) = m + valuation_int_part (v (D π)) := by
      rw [valuation_log_mul_valuation_classification_dedekind_2 hp (mul_ne_zero (mul_ne_zero hn1 h_pi_in_subring) hw0) h0,
        valuation_log_mul_valuation_classification_dedekind_2 hp (mul_ne_zero hn1 h_pi_in_subring) hw0, valuation_log_mul_valuation_classification_dedekind_2 hp hn1 h_pi_in_subring,
        valuation_log_pow_valuation_classification_dedekind_2 hp pi_ne_zero_2, hπ, val_part_zero, h_valuation_zero_2]
      ring
    have hlt : v (π ^ (m + 1) * D w) < v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      by_cases h_denominator_bound : D w = 0
      · rw [h_denominator_bound, mul_zero, map_zero]
        exact (Valuation.pos_iff v).mpr analytic_approx
      · rw [valuation_log_lt_iff_valuation_classification_dedekind_2 hp (mul_ne_zero h_pi_pow_ne_zero_2 h_denominator_bound) analytic_approx, h_valuation_shift,
          valuation_log_mul_valuation_classification_dedekind_2 hp h_pi_pow_ne_zero_2 h_denominator_bound, valuation_log_pow_valuation_classification_dedekind_2 hp pi_ne_zero_2, hπ]
        have := (valuation_log_le_iff_valuation_classification_dedekind_2 hp h_denominator_bound h0).mp hC
        push_cast
        linarith
    have complex_sign_to_zmod2 : v (D g) = v (((m + 1 : ℕ) : L) * π ^ m * w * D π) := by
      rw [h_valuation_bound_7]
      exact Valuation.map_add_eq_of_lt_left v hlt
    have h_d_ne_zero_2 : D g ≠ 0 := by
      intro h
      rw [h, map_zero] at complex_sign_to_zmod2
      exact analytic_approx ((Valuation.zero_iff v).mp complex_sign_to_zmod2.symm)
    refine ⟨h_d_ne_zero_2, ?_⟩
    rw [(valuation_log_eq_iff hp h_d_ne_zero_2 analytic_approx).mp complex_sign_to_zmod2, h_valuation_shift, hm']
    ring

def valuation_ring_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v) :
    Subalgebra ℂ L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one' ha hb
  add_mem' {a b} ha hb := (Valuation.map_add v a b).trans (max_le ha hb)
  algebraMap_mem' c := valuation_algebraMap_le_one_valuation_classification_dedekind boolean_component_weight c

theorem aeval_valuation_ring {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (p : Polynomial ℂ) {t : L} (ht : v t ≤ 1) :
    v (Polynomial.aeval t p) ≤ 1 := by
  have h : Polynomial.aeval t p ∈ valuation_ring_valuation_classification_dedekind boolean_component_weight :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
      (Polynomial.aeval_mem_adjoin_singleton ℂ t)
  exact h

theorem separable_poly_derivative_valuation_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {p : Polynomial ℂ} (hp : p.Separable) {t : L} (ht : v t ≤ 1)
    (existence_special_eigenvector : v (Polynomial.aeval t p) < 1) :
    v (Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
  obtain ⟨a, b, hab⟩ := hp
  have h := congrArg (Polynomial.aeval t) hab
  simp only [map_add, map_mul, map_one] at h
  have h1 : v (Polynomial.aeval t a * Polynomial.aeval t p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_valuation_ring boolean_component_weight a ht)) existence_special_eigenvector
  have hb := aeval_valuation_ring boolean_component_weight b ht
  have hd := aeval_valuation_ring boolean_component_weight (Polynomial.derivative p) ht
  have h2 : v (Polynomial.aeval t b * Polynomial.aeval t (Polynomial.derivative p)) = 1 := by
    by_contra kernel_nonzero_3
    have hlt := lt_of_le_of_ne (by rw [map_mul]; exact mul_le_one' hb hd) kernel_nonzero_3
    have := Valuation.map_add_lt v h1 hlt
    rw [h, map_one] at this
    exact lt_irrefl _ this
  rw [map_mul] at h2
  apply le_antisymm hd
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  have := lt_of_le_of_lt (mul_le_of_le_one_left' hb) hlt
  rw [h2] at this
  exact lt_irrefl _ this

theorem derivation_chain_rule_two_vars {L : Type} [Field L] [Algebra ℂ L] (D : Derivation ℂ L L) (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) :
    D (aeval ![a, b] P) = aeval ![a, b] (pderiv 0 P) * D a + aeval ![a, b] (pderiv 1 P) * D b := by
  induction P using MvPolynomial.induction_on
  next c =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap]
    simp
  next p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  next p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem aeval_in_adjoin_two_elements {L : Type} [Field L] [Algebra ℂ L] (a b : L)
    (P : MvPolynomial (Fin 2) ℂ) : aeval ![a, b] P ∈ Algebra.adjoin ℂ ({a, b} : Set L) := by
  induction P using MvPolynomial.induction_on
  next c =>
    simpa using Subalgebra.algebraMap_mem (Algebra.adjoin ℂ ({a, b} : Set L)) c
  next p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  next p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    fin_cases i
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert a {b})
    · simpa using Algebra.subset_adjoin (R := ℂ) (Set.mem_insert_of_mem a (Set.mem_singleton b))

theorem valuation_derivatives_nonvanishing_conclusion {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L)
    {v : Valuation L Γ} (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) {π : L} (hπ : valuation_int_part (v π) = 1) {a b : L}
    (hab : ℂ⟮a, b⟯ = ⊤) (ha : v a ≤ 1) (hb : v b ≤ 1) (G : MvPolynomial (Fin 2) ℂ)
    (hG : aeval ![a, b] G = 0) (h_g_exists : v (aeval ![a, b] (pderiv 1 G)) = 1)
    (schwarz_lemma_monotonicity : Derivation ℂ L L) (h_e_eq_zero : schwarz_lemma_monotonicity a = 1) {q : Polynomial ℂ} (hq : q.Separable)
    (zero_character_bounded_denominator : Polynomial.aeval a q ≠ 0) (hqa : v (Polynomial.aeval a q) < 1) :
    valuation_int_part (v (Polynomial.aeval a q)) = 1 ∧ schwarz_lemma_monotonicity π ≠ 0 ∧ valuation_int_part (v (schwarz_lemma_monotonicity π)) = 0 := by
  have hp := boolean_component_weight.1
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at hπ
  set φ := aeval ![a, b] (pderiv 1 G) with hφ
  have phi_bound : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at h_g_exists
    exact zero_ne_one h_g_exists
  set R := Algebra.adjoin ℂ ({a, b} : Set L) with hR
  have mul_inv_cancel_3 : ∀ r ∈ R, v r ≤ 1 := by
    intro r hr
    have hle : R ≤ valuation_ring_valuation_classification_dedekind hp := Algebra.adjoin_le (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb)
    exact hle hr
  set D : Derivation ℂ L L := φ • schwarz_lemma_monotonicity with hD
  have h_derivation_2 : ∀ g, D g = φ * schwarz_lemma_monotonicity g := fun g => rfl
  have h_sum_elim_comp : φ * schwarz_lemma_monotonicity b = - aeval ![a, b] (pderiv 0 G) := by
    have h := derivation_chain_rule_two_vars schwarz_lemma_monotonicity a b G
    rw [hG, map_zero, h_e_eq_zero] at h
    linear_combination -h
  have coproduct_pair_prop : ∀ r ∈ R, D r ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rw [h_derivation_2, h_e_eq_zero, mul_one]
        exact aeval_in_adjoin_two_elements _ _ _
      · rw [h_derivation_2, h_sum_elim_comp]
        exact neg_mem (aeval_in_adjoin_two_elements _ _ _)
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  set t := Polynomial.aeval a q with ht
  have log_bound_3 : t ∈ R := Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
    (Polynomial.aeval_mem_adjoin_singleton ℂ a)
  have h_diff_det : D t = φ * Polynomial.aeval a (Polynomial.derivative q) := by
    rw [h_derivation_2, ht, Derivation.map_aeval, h_e_eq_zero, smul_eq_mul, mul_one]
  have hq' := separable_poly_derivative_valuation_eq_one hp hq ha hqa
  have v_d_t_eq_one : v (D t) = 1 := by rw [h_diff_det, map_mul, h_g_exists, hq', one_mul]
  have h_di_zero : D t ≠ 0 := by
    intro h
    rw [h, map_zero] at v_d_t_eq_one
    exact zero_ne_one v_d_t_eq_one
  have valuation_int_part_zero_2 : valuation_int_part (v (D t)) = 0 := (valuation_eq_one_iff_log_zero_valuation_classification_dedekind_2 hp h_di_zero).mp v_d_t_eq_one
  have he : 1 ≤ valuation_int_part (v t) := (valuation_lt_one_iff_log_pos_valuation_classification_dedekind_3 hp zero_character_bounded_denominator).mp hqa
  obtain ⟨hz, hnz⟩ := derivation_valuation_bound_valuation_classification_dedekind_3 hL boolean_component_weight hπ D zero_character_bounded_denominator he
  have h_val_bound_9 : D π ≠ 0 := fun h => h_di_zero (hz h)
  have h_valuation_eq_2 : valuation_int_part (v (D π)) = 1 - valuation_int_part (v t) := by
    have := (hnz h_val_bound_9).2
    omega
  have log_height_division_bound : ∀ n : ℕ, ∀ A ∈ R, A ≠ 0 → valuation_int_part (v A) = n → valuation_int_part (v t) ∣ (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA h_poly_coeff_nonneg hAn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · obtain ⟨_, h2⟩ := derivation_valuation_bound_valuation_classification_dedekind_3 hL boolean_component_weight hπ D h_poly_coeff_nonneg (by omega)
        obtain ⟨h_witness_18, h_result_7⟩ := h2 h_val_bound_9
        have h_applied_4 := coproduct_pair_prop A hA
        have independent_on_Z : 0 ≤ valuation_int_part (v (D A)) := (valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_3 hp h_witness_18).mp (mul_inv_cancel_3 _ h_applied_4)
        rw [h_result_7, hAn, h_valuation_eq_2] at independent_on_Z
        obtain ⟨k, from_membership, transfer_prop_a⟩ : ∃ k : ℕ, (k : ℤ) = n - valuation_int_part (v t) ∧ k < n :=
          ⟨(n - valuation_int_part (v t)).toNat, by omega, by omega⟩
        have h3 := ih k transfer_prop_a (D A) h_applied_4 h_witness_18 (by rw [h_result_7, hAn, h_valuation_eq_2, from_membership]; ring)
        have h4 := dvd_add h3 (dvd_refl (valuation_int_part (v t)))
        rwa [from_membership, sub_add_cancel] at h4
  have h_pi_in_stabilizer : π ∈ ℂ⟮a, b⟯ := by
    rw [hab]
    exact IntermediateField.mem_top
  obtain ⟨A, hA, B, hB, hAB⟩ := IntermediateField.mem_adjoin_iff_div.mp h_pi_in_stabilizer
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact pi_ne_zero_2 hAB
  have h_poly_coeff_nonneg : A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact pi_ne_zero_2 hAB
  have h_valuation_int_eq : valuation_int_part (v π) = valuation_int_part (v A) - valuation_int_part (v B) := by
    rw [hAB, div_eq_mul_inv, valuation_log_mul_valuation_classification_dedekind_2 hp h_poly_coeff_nonneg (inv_ne_zero hB0),
      valuation_log_inv_valuation_classification_dedekind_2 hp hB0]
    ring
  have hA1 := (valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_3 hp h_poly_coeff_nonneg).mp (mul_inv_cancel_3 A hA)
  have hB1 := (valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_3 hp hB0).mp (mul_inv_cancel_3 B hB)
  have normalized_cross_term := log_height_division_bound (valuation_int_part (v A)).toNat A hA h_poly_coeff_nonneg (Int.toNat_of_nonneg hA1).symm
  have h_l1_norm_height := log_height_division_bound (valuation_int_part (v B)).toNat B hB hB0 (Int.toNat_of_nonneg hB1).symm
  rw [Int.toNat_of_nonneg hA1] at normalized_cross_term
  rw [Int.toNat_of_nonneg hB1] at h_l1_norm_height
  have he1 : valuation_int_part (v t) ∣ 1 := by
    rw [← hπ, h_valuation_int_eq]
    exact dvd_sub normalized_cross_term h_l1_norm_height
  have hte : valuation_int_part (v t) = 1 := Int.eq_one_of_dvd_one (by omega) he1
  have h_pi_ne_zero : schwarz_lemma_monotonicity π ≠ 0 := by
    intro h
    apply h_val_bound_9
    rw [h_derivation_2, h, mul_zero]
  refine ⟨hte, h_pi_ne_zero, ?_⟩
  have h5 := valuation_log_mul_valuation_classification_dedekind_2 hp phi_bound h_pi_ne_zero
  rw [← h_derivation_2, h_valuation_eq_2, hte, (valuation_eq_one_iff_log_zero_valuation_classification_dedekind_2 hp phi_bound).mp h_g_exists] at h5
  omega

theorem aeval_two_vars_valuation_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (P : MvPolynomial (Fin 2) ℂ) {a b : L} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (aeval ![a, b] P) ≤ 1 := by
  have hle : Algebra.adjoin ℂ ({a, b} : Set L) ≤ valuation_ring_valuation_classification_dedekind boolean_component_weight := Algebra.adjoin_le (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb)
  exact hle (aeval_in_adjoin_two_elements a b P)

theorem aeval_first_var_univariate_poly {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval a p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem aeval_second_var_univariate_poly {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (p : Polynomial ℂ) :
    aeval ![a, b] (Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval b p := by
  rw [← Polynomial.aeval_algHom_apply]
  simp

theorem aeval_valuation_ge_one_for_large_t {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {p : Polynomial ℂ} (hp : p ≠ 0) {t : L} (ht : 1 < v t) :
    1 ≤ v (Polynomial.aeval t p) := by
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hY : valuation_int_part (v t) < 0 := by
    have h3 := (valuation_log_lt_iff_valuation_classification_dedekind_2 boolean_component_weight one_ne_zero height_of_finite_family_nonneg).mp (by rwa [map_one])
    rwa [map_one, valuation_log_one_eq_zero] at h3
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have derivation_valuation_transfer_from_hypotheses : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hT : t ^ p.natDegree ≠ 0 := pow_ne_zero _ height_of_finite_family_nonneg
  have hlead : v (p.coeff p.natDegree • t ^ p.natDegree) = v (t ^ p.natDegree) := by
    rw [Algebra.smul_def, map_mul, valuation_algebraMap_eq_one_valuation_classification_dedekind_2 boolean_component_weight derivation_valuation_transfer_from_hypotheses, one_mul]
  have hlt : v (∑ i ∈ Finset.range p.natDegree, p.coeff i • t ^ i) <
      v (p.coeff p.natDegree • t ^ p.natDegree) := by
    rw [hlead]
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr hT)
    intro i hi
    refine lt_of_le_of_lt (b := v (t ^ i)) ?_ ?_
    · rw [Algebra.smul_def, map_mul]
      exact mul_le_of_le_one_left' (valuation_algebraMap_le_one_valuation_classification_dedekind boolean_component_weight _)
    · rw [valuation_log_lt_iff_valuation_classification_dedekind_2 boolean_component_weight (pow_ne_zero _ height_of_finite_family_nonneg) hT, valuation_log_pow_valuation_classification_dedekind_2 boolean_component_weight height_of_finite_family_nonneg,
        valuation_log_pow_valuation_classification_dedekind_2 boolean_component_weight height_of_finite_family_nonneg]
      have hi' := Finset.mem_range.mp hi
      have h5 : (0 : ℤ) < (p.natDegree : ℤ) - (i : ℤ) := by omega
      nlinarith [mul_neg_of_pos_of_neg h5 hY]
  rw [Valuation.map_add_eq_of_lt_right v hlt, hlead, ← map_one v,
    valuation_log_le_iff_valuation_classification_dedekind_2 boolean_component_weight one_ne_zero hT, map_one, valuation_log_one_eq_zero, valuation_log_pow_valuation_classification_dedekind_2 boolean_component_weight height_of_finite_family_nonneg]
  nlinarith


theorem eval_first_var_univariate_poly_complex (a b : ℂ) (p : Polynomial ℂ) :
    MvPolynomial.eval ![a, b] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) =
      Polynomial.aeval a p := by
  rw [← aeval_first_var_univariate_poly a b p]
  rfl

theorem aeval_two_vars_explicit_sum {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) (a b : L) :
    aeval ![a, b] Φ = ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem support_degree_bound_valuation_classification_dedekind (Φ : MvPolynomial (Fin 2) ℂ) {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have h := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h

def top_homogeneous_component_poly (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ)

theorem top_homogeneous_component_explicit (Φ : MvPolynomial (Fin 2) ℂ) :
    top_homogeneous_component_poly Φ = ∑ m ∈ Φ.support with m 0 + m 1 = Φ.totalDegree,
      Polynomial.C (Φ.coeff m) * Polynomial.X ^ m 1 := by
  unfold top_homogeneous_component_poly
  rw [homogeneousComponent_apply, map_sum]
  apply Finset.sum_congr
  · ext m
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  · intro m _
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [Polynomial.algebraMap_eq]

theorem irreducible_leading_coeff_nonzero_valuation_classification_dedekind (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ)
    (total_coeff_degree : (top_homogeneous_component_poly Φ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hc : (top_homogeneous_component_poly Φ).coeff Φ.totalDegree = 0 := by
    rw [top_homogeneous_component_explicit, Polynomial.finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · simp only [Finset.mem_filter] at hm
      have hm0 : m 0 = 0 := by omega
      have hms : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp [hm0, h]
      rw [hms, h0]
    · rfl
  have htop : top_homogeneous_component_poly Φ = 0 := by
    by_contra kernel_nonzero_3
    have h1 := Polynomial.leadingCoeff_ne_zero.mpr kernel_nonzero_3
    rw [Polynomial.leadingCoeff, total_coeff_degree, hc] at h1
    exact h1 rfl
  have hD : Φ.totalDegree = 0 := by rw [← total_coeff_degree, htop, Polynomial.natDegree_zero]
  have hΦ : Φ = 0 := by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD]
    rw [hD, Finsupp.single_zero] at h0
    rw [h0, map_zero]
  rw [hΦ] at hirr
  exact not_irreducible_zero hirr

theorem valuation_ordering_exclusion {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (Φ : MvPolynomial (Fin 2) ℂ)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {x y : L} (h : aeval ![x, y] Φ = 0)
    (hx : x ≠ 0) : ¬ (1 < v y ∧ v x < v y) := by
  rintro ⟨h1, h2⟩
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h1
  set D := Φ.totalDegree with hD
  set ms := Finsupp.single (1 : Fin 2) D with h_sub_add_cancel
  have hms : ms ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hc
  rw [aeval_two_vars_explicit_sum, ← Finset.add_sum_erase _ _ hms] at h
  have supported_by_k : algebraMap ℂ L (Φ.coeff ms) ≠ 0 := (map_ne_zero _).mpr hc
  have h_val_part_zero : valuation_int_part (v (algebraMap ℂ L (Φ.coeff ms))) = 0 := by
    rw [valuation_algebraMap_eq_one_valuation_classification_dedekind_2 boolean_component_weight hc, valuation_log_one_eq_zero]
  have log_height_bound : algebraMap ℂ L (Φ.coeff ms) * (x ^ ms 0 * y ^ ms 1) =
      algebraMap ℂ L (Φ.coeff ms) * y ^ D := by
    simp [ms]
  have hY : valuation_int_part (v y) < 0 := by
    have h3 := (valuation_log_lt_iff_valuation_classification_dedekind_2 boolean_component_weight one_ne_zero hy).mp (by rwa [map_one])
    rwa [map_one, valuation_log_one_eq_zero] at h3
  have hXY : valuation_int_part (v y) < valuation_int_part (v x) := (valuation_log_lt_iff_valuation_classification_dedekind_2 boolean_component_weight hx hy).mp h2
  have valuation_subring_integral_2 : algebraMap ℂ L (Φ.coeff ms) * y ^ D ≠ 0 := mul_ne_zero supported_by_k (pow_ne_zero _ hy)
  have hlt : v (∑ m ∈ Φ.support.erase ms, algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) <
      v (algebraMap ℂ L (Φ.coeff ms) * y ^ D) := by
    apply Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).mpr valuation_subring_integral_2)
    intro m hm
    have hm' := Finset.mem_of_mem_erase hm
    have kernel_nonzero_3 := Finset.ne_of_mem_erase hm
    have total_coeff_degree := support_degree_bound_valuation_classification_dedekind Φ hm'
    have hxy0 : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine lt_of_le_of_lt (b := v (x ^ m 0 * y ^ m 1)) ?_ ?_
    · rw [map_mul]
      exact mul_le_of_le_one_left' (valuation_algebraMap_le_one_valuation_classification_dedekind boolean_component_weight _)
    · rw [valuation_log_lt_iff_valuation_classification_dedekind_2 boolean_component_weight hxy0 valuation_subring_integral_2, valuation_log_mul_valuation_classification_dedekind_2 boolean_component_weight supported_by_k (pow_ne_zero _ hy),
        valuation_log_mul_valuation_classification_dedekind_2 boolean_component_weight (pow_ne_zero _ hx) (pow_ne_zero _ hy), valuation_log_pow_valuation_classification_dedekind_2 boolean_component_weight hx,
        valuation_log_pow_valuation_classification_dedekind_2 boolean_component_weight hy, valuation_log_pow_valuation_classification_dedekind_2 boolean_component_weight hy, h_val_part_zero]
      rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
      · have hm1 : m 1 < D := by
          rcases Nat.lt_or_ge (m 1) D with h4 | h4
          · exact h4
          · exfalso
            apply kernel_nonzero_3
            ext i
            fin_cases i <;> simp [ms, h0]; omega
        have h5 : (0 : ℤ) < (D : ℤ) - (m 1 : ℤ) := by omega
        rw [h0]
        push_cast
        nlinarith [mul_neg_of_pos_of_neg h5 hY]
      · have h5 : (0 : ℤ) < (m 0 : ℤ) := by omega
        have reduction_coordinate_height_dichotomy : (0 : ℤ) ≤ (D : ℤ) - (m 0 : ℤ) - (m 1 : ℤ) := by omega
        nlinarith [mul_pos h5 (sub_pos.mpr hXY), mul_nonpos_of_nonneg_of_nonpos reduction_coordinate_height_dichotomy hY.le]
  rw [log_height_bound] at h
  have h3 := Valuation.map_add_eq_of_lt_left v hlt
  rw [h, map_zero] at h3
  exact valuation_subring_integral_2 ((Valuation.zero_iff v).mp h3.symm)

theorem scaled_polynomial_factorization {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ) {x y : L}
    (hx : x ≠ 0) (h : aeval ![x, y] Φ = 0) : ∃ H : MvPolynomial (Fin 2) ℂ,
      Polynomial.aeval (y * x⁻¹) (top_homogeneous_component_poly Φ) + x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H = 0 := by
  set D := Φ.totalDegree with hD
  refine ⟨∑ m ∈ Φ.support with ¬ (m 0 + m 1 = D),
    MvPolynomial.C (Φ.coeff m) * X 0 ^ (D - (m 0 + m 1) - 1) * X 1 ^ (m 1), ?_⟩
  have h_sum_bound_5 : ∑ m ∈ Φ.support,
      (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)) = 0 := by
    rw [← Finset.mul_sum, ← aeval_two_vars_explicit_sum, h, mul_zero]
  rw [← h_sum_bound_5, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 0 + m 1 = D)
    (fun m => (x⁻¹) ^ D * (algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1))), top_homogeneous_component_explicit,
    map_sum, map_sum, Finset.mul_sum]
  have hxx : ∀ k : ℕ, x⁻¹ ^ k * x ^ k = 1 := fun k => by
    rw [← mul_pow, inv_mul_cancel₀ hx, one_pow]
  congr 1
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [hD, ← hm.2]
    linear_combination (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1) * hxx (m 0)
  · apply Finset.sum_congr rfl
    intro m hm
    simp only [Finset.mem_filter] at hm
    have total_coeff_degree := support_degree_bound_valuation_classification_dedekind Φ hm.1
    obtain ⟨k, hk⟩ : ∃ k, D = m 0 + m 1 + k + 1 := ⟨D - (m 0 + m 1) - 1, by omega⟩
    have hk' : D - (m 0 + m 1) - 1 = k := by omega
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hk', hk]
    linear_combination
      (-(algebraMap ℂ L (Φ.coeff m)) * y ^ m 1 * x⁻¹ ^ m 1 * x⁻¹ ^ k * x⁻¹) * hxx (m 0)

theorem separable_int_to_complex_map {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ)
    (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable ∧
      ∀ z : L, Polynomial.aeval z (f.map (Int.castRingHom ℂ)) = Polynomial.aeval z f := by
  refine ⟨?_, fun z => ?_⟩
  · have h : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    rw [h]
    exact hf.map
  · rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]


theorem valuation_derivation_trichotomy (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (v : Valuation L Γ) (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (π : L) (hπ : valuation_int_part (v π) = 1) :
    (v (Polynomial.aeval x f) < 1 → valuation_int_part (v (E π)) = 1 - valuation_int_part (v (Polynomial.aeval x f))) ∧
    (v x ≤ 1 → v (Polynomial.aeval x f) = 1 → valuation_int_part (v (E π)) = 0) ∧
    (1 < v x → valuation_int_part (v x) = -1 ∧ valuation_int_part (v (E π)) = 2) := by
  obtain ⟨hL, h_prod_ne_zero_2, hxy, hΦ, -⟩ := hP.field
  have hp := boolean_component_weight.1
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    simp [valuation_int_part] at hπ
  obtain ⟨total_coeff_degree, hsep, -⟩ := hP.inf (top_homogeneous_component_poly Φ) rfl
  have h_deg := irreducible_leading_coeff_nonzero_valuation_classification_dedekind Φ hP.irreducible_of_monic_mod_maximal.1 total_coeff_degree
  obtain ⟨h_separable_2, hfx⟩ := separable_int_to_complex_map (L := L) f hP.cover.1.1
  set scale_integer_matrix := f.map (Int.castRingHom ℂ) with hfq
  have h_scale_ne_zero : scale_integer_matrix ≠ 0 := h_separable_2.ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h_prod_ne_zero_2 isAlgebraic_zero
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have valuation_ring_hom_prop : v x ≤ 1 := by
      by_contra hgt
      have h1 := aeval_valuation_ge_one_for_large_t hp h_scale_ne_zero (lt_of_not_ge hgt)
      rw [hfx] at h1
      exact absurd hlt (not_lt.mpr h1)
    rw [← hfx] at hlt ⊢
    have hu := separable_poly_derivative_valuation_eq_one hp h_separable_2 valuation_ring_hom_prop hlt
    have aeval_ne_zero : Polynomial.aeval x scale_integer_matrix ≠ 0 := fun h => h_prod_ne_zero_2 ⟨scale_integer_matrix, h_scale_ne_zero, h⟩
    have he := (valuation_lt_one_iff_log_pos_valuation_classification_dedekind_3 hp aeval_ne_zero).mp hlt
    obtain ⟨hz, hnz⟩ := derivation_valuation_bound_valuation_classification_dedekind_3 hL boolean_component_weight hπ E aeval_ne_zero he
    have h_eq_to_matrix : E (Polynomial.aeval x scale_integer_matrix) = Polynomial.aeval x (Polynomial.derivative scale_integer_matrix) := by
      rw [Derivation.map_aeval, hE, smul_eq_mul, mul_one]
    have h_integrality : E (Polynomial.aeval x scale_integer_matrix) ≠ 0 := by
      rw [h_eq_to_matrix]
      intro h
      rw [h, map_zero] at hu
      exact zero_ne_one hu
    have e_pi_ne_zero : E π ≠ 0 := fun h => h_integrality (hz h)
    have h1 := (hnz e_pi_ne_zero).2
    rw [(valuation_eq_one_iff_log_zero_valuation_classification_dedekind_2 hp h_integrality).mp (by rw [h_eq_to_matrix]; exact hu)] at h1
    omega
  · intro valuation_ring_hom_prop hf1
    have h_place_attained : v y ≤ 1 := by
      by_contra hgt
      replace hgt := lt_of_not_ge hgt
      exact valuation_ordering_exclusion hp Φ h_deg hΦ hx0 ⟨hgt, lt_of_le_of_lt valuation_ring_hom_prop hgt⟩
    obtain ⟨x0, residual_vector, h_k_exists⟩ := two_variable_polynomial_valuation_characterization hL v boolean_component_weight x y valuation_ring_hom_prop h_place_attained
    have phi_zero : MvPolynomial.eval ![x0, residual_vector] Φ = 0 :=
      (h_k_exists Φ).mp (by rw [hΦ, map_zero]; exact zero_lt_one)
    have rational_in_zmultiples_implies_zero : Polynomial.aeval x0 f ≠ 0 := by
      intro h0
      have h1 := (h_k_exists (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) scale_integer_matrix)).mpr (by
        rw [eval_first_var_univariate_poly_complex, (separable_int_to_complex_map (L := ℂ) f hP.cover.1.1).2 x0, h0])
      rw [aeval_first_var_univariate_poly, hfx, hf1] at h1
      exact lt_irrefl _ h1
    have hpy : MvPolynomial.eval ![x0, residual_vector] (pderiv 1 Φ) ≠ 0 := by
      intro h0
      exact rational_in_zmultiples_implies_zero (hP.cover.2 x0 residual_vector phi_zero (Or.inl h0))
    have h_g_exists : v (aeval ![x, y] (pderiv 1 Φ)) = 1 := by
      apply le_antisymm (aeval_two_vars_valuation_le_one hp _ valuation_ring_hom_prop h_place_attained)
      by_contra hlt
      exact hpy ((h_k_exists (pderiv 1 Φ)).mp (lt_of_not_ge hlt))
    have q_pair : Polynomial.aeval x (Polynomial.X - Polynomial.C x0) ≠ 0 := fun h =>
      h_prod_ne_zero_2 ⟨_, Polynomial.X_sub_C_ne_zero x0, h⟩
    have hqa : v (Polynomial.aeval x (Polynomial.X - Polynomial.C x0)) < 1 := by
      have h1 := (h_k_exists (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.X - Polynomial.C x0))).mpr (by rw [eval_first_var_univariate_poly_complex]; simp)
      rwa [aeval_first_var_univariate_poly] at h1
    exact (valuation_derivatives_nonvanishing_conclusion hL boolean_component_weight hπ hxy valuation_ring_hom_prop h_place_attained _ hΦ h_g_exists E hE
      (Polynomial.separable_X_sub_C) q_pair hqa).2.2
  · intro hgt
    have hs0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    have main_result_analytic_functions_and_invariant_measures : valuation_int_part (v x) < 0 := by
      have h3 := (valuation_log_lt_iff_valuation_classification_dedekind_2 hp one_ne_zero hx0).mp (by rwa [map_one])
      rwa [map_one, valuation_log_one_eq_zero] at h3
    have hsle : v x⁻¹ < 1 := by
      rw [valuation_lt_one_iff_log_pos_valuation_classification_dedekind_3 hp hs0, valuation_log_inv_valuation_classification_dedekind_2 hp hx0]
      omega
    have h_bound_33 : v (y * x⁻¹) ≤ 1 := by
      by_cases hy0 : y = 0
      · simp [hy0]
      have hyx : v y ≤ v x := by
        by_contra h
        replace h := lt_of_not_ge h
        exact valuation_ordering_exclusion hp Φ h_deg hΦ hx0 ⟨lt_trans hgt h, h⟩
      rw [valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_3 hp (mul_ne_zero hy0 hs0), valuation_log_mul_valuation_classification_dedekind_2 hp hy0 hs0,
        valuation_log_inv_valuation_classification_dedekind_2 hp hx0]
      have := (valuation_log_le_iff_valuation_classification_dedekind_2 hp hy0 hx0).mp hyx
      omega
    obtain ⟨H, hH⟩ := scaled_polynomial_factorization Φ hx0 hΦ
    set G : MvPolynomial (Fin 2) ℂ :=
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ) (top_homogeneous_component_poly Φ) + X 0 * H with h_zero
    have hG : aeval ![x⁻¹, y * x⁻¹] G = 0 := by
      rw [h_zero, map_add, aeval_second_var_univariate_poly, map_mul, MvPolynomial.aeval_X]
      simpa using hH
    have h_g_y_eq : pderiv 1 G = Polynomial.aeval (X 1 : MvPolynomial (Fin 2) ℂ)
        (Polynomial.derivative (top_homogeneous_component_poly Φ)) + X 0 * pderiv 1 H := by
      rw [h_zero, map_add, Derivation.map_aeval, Derivation.leibniz, pderiv_X, pderiv_X]
      simp
    have h_val_lt_one_13 : v (Polynomial.aeval (y * x⁻¹) (top_homogeneous_component_poly Φ)) < 1 := by
      have h1 : Polynomial.aeval (y * x⁻¹) (top_homogeneous_component_poly Φ) =
          -(x⁻¹ * aeval ![x⁻¹, y * x⁻¹] H) := by
        linear_combination hH
      rw [h1, Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (aeval_two_vars_valuation_le_one hp H hsle.le h_bound_33)) hsle
    have h_in_ideal_prod := separable_poly_derivative_valuation_eq_one hp hsep h_bound_33 h_val_lt_one_13
    have h_g_exists : v (aeval ![x⁻¹, y * x⁻¹] (pderiv 1 G)) = 1 := by
      rw [h_g_y_eq, map_add, aeval_second_var_univariate_poly, map_mul, MvPolynomial.aeval_X]
      have h1 : v (![x⁻¹, y * x⁻¹] 0 * aeval ![x⁻¹, y * x⁻¹] (pderiv 1 H)) <
          v (Polynomial.aeval (y * x⁻¹) (Polynomial.derivative (top_homogeneous_component_poly Φ))) := by
        rw [h_in_ideal_prod, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (aeval_two_vars_valuation_le_one hp _ hsle.le h_bound_33)) hsle
      rw [Valuation.map_add_eq_of_lt_left v h1, h_in_ideal_prod]
    have hab : ℂ⟮x⁻¹, y * x⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← hxy]
      apply IntermediateField.adjoin_le_iff.mpr
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hs : x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ := IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)
      have hw : y * x⁻¹ ∈ ℂ⟮x⁻¹, y * x⁻¹⟯ :=
        IntermediateField.subset_adjoin ℂ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rcases hz with rfl | rfl
      · simpa using inv_mem hs
      · have h1 := mul_mem hw (inv_mem hs)
        rwa [inv_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one] at h1
    set schwarz_lemma_monotonicity : Derivation ℂ L L := (-(x ^ 2)) • E with h_schwarz_support
    have h_e_eq_zero : schwarz_lemma_monotonicity x⁻¹ = 1 := by
      show -(x ^ 2) * E x⁻¹ = 1
      rw [Derivation.leibniz_inv, hE, smul_eq_mul, mul_one]
      field_simp
    obtain ⟨h1, h2, h3⟩ := valuation_derivatives_nonvanishing_conclusion hL boolean_component_weight hπ hab hsle.le h_bound_33 G hG h_g_exists schwarz_lemma_monotonicity h_e_eq_zero
      Polynomial.separable_X (by simpa using hs0) (by simpa using hsle)
    simp only [Polynomial.aeval_X] at h1
    rw [valuation_log_inv_valuation_classification_dedekind_2 hp hx0] at h1
    refine ⟨by omega, ?_⟩
    have e_pi_ne_zero : E π ≠ 0 := by
      intro h
      apply h2
      show -(x ^ 2) * E π = 0
      rw [h, mul_zero]
    have hx2 : -(x ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hx0)
    have h4 := valuation_log_mul_valuation_classification_dedekind_2 hp hx2 e_pi_ne_zero
    rw [show -(x ^ 2) * E π = schwarz_lemma_monotonicity π from rfl, h3, Valuation.map_neg, valuation_log_pow_valuation_classification_dedekind_2 hp hx0] at h4
    omega

theorem order_mul_additive_valuation_classification_dedekind (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [valuation_int_part, ← WithZero.coe_mul]
  ring

theorem order_pow_homogeneous_valuation_classification_dedekind (a : Γ) (ha : a ≠ 0) (k : ℤ) : valuation_int_part (a ^ k) = k * valuation_int_part a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  simp [valuation_int_part, ← WithZero.coe_zpow]

theorem order_anti_monotone (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a = log_cubed_bound b) :
    a ≤ b ↔ valuation_int_part b ≤ valuation_int_part a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [valuation_int_part, log_cubed_bound] at h ⊢
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp [h]

theorem order_one_eq_zero : valuation_int_part (1 : Γ) = 0 := by
  simp [valuation_int_part]
  rfl

theorem valuation_order_anti_monotone_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : v a ≤ v b ↔ valuation_int_part (v b) ≤ valuation_int_part (v a) :=
  order_anti_monotone _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb) (by rw [boolean_component_weight.1, boolean_component_weight.1])

theorem valuation_lt_one_iff_positive_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) : v a < 1 ↔ 0 < valuation_int_part (v a) := by
  have h := valuation_order_anti_monotone_valuation_classification_dedekind boolean_component_weight one_ne_zero ha
  rw [v.map_one, order_one_eq_zero] at h
  rw [← not_le, h, not_le]

theorem valuation_gt_one_iff_negative_order {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {a : L} (ha : a ≠ 0) : 1 < v a ↔ valuation_int_part (v a) < 0 := by
  have h2 := valuation_order_anti_monotone_valuation_classification_dedekind boolean_component_weight ha one_ne_zero
  rw [v.map_one, order_one_eq_zero] at h2
  rw [← not_le, h2, not_le]

theorem valuation_order_mul_additive {L : Type} [Field L] (v : Valuation L Γ) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (v (a * b)) = valuation_int_part (v a) + valuation_int_part (v b) := by
  rw [v.map_mul]
  exact order_mul_additive_valuation_classification_dedekind _ _ ((v.ne_zero_iff).mpr ha) ((v.ne_zero_iff).mpr hb)

theorem valuation_order_pow_homogeneous {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) (k : ℤ) : valuation_int_part (v (a ^ k)) = k * valuation_int_part (v a) := by
  rw [map_zpow₀]
  exact order_pow_homogeneous_valuation_classification_dedekind _ ((v.ne_zero_iff).mpr ha) k

theorem valuation_order_inv_negation {L : Type} [Field L] (v : Valuation L Γ) {a : L}
    (ha : a ≠ 0) : valuation_int_part (v a⁻¹) = -valuation_int_part (v a) := by
  have h := valuation_order_pow_homogeneous v ha (-1)
  rw [zpow_neg_one] at h
  rw [h]; ring

theorem product_formula_exists_finite_set {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) (g : L) (hg : g ≠ 0) :
    ∃ Z : Finset (Valuation L Γ), (∀ v ∈ Z, valuation_trivial_on_complex_valuation_classification_dedekind_2 v) ∧ (∀ v, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → v ∉ Z → valuation_int_part (v g) = 0) ∧
      ∑ v ∈ Z, valuation_int_part (v g) = 0 := by
  by_cases ht : Transcendental ℂ g
  · have hti : Transcendental ℂ g⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
    obtain ⟨-, T1, h1, s1⟩ := valuation_sum_equals_degree_valuation_classification_dedekind hL g ht 0
    obtain ⟨-, iterated_tower_bounds, h2, s2⟩ := valuation_sum_equals_degree_valuation_classification_dedekind hL g⁻¹ hti 0
    simp only [map_zero, sub_zero] at h1 h2 s1 s2
    have hadj : ℂ⟮g⁻¹⟯ = ℂ⟮g⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self ℂ g)
      · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self ℂ g⁻¹)
    rw [hadj] at s2
    have hdis : Disjoint T1 iterated_tower_bounds := by
      rw [Finset.disjoint_left]
      intro v hv1 global_presentation_existence_conjecture_trivial
      have a1 := (h1 v).1 hv1
      have a2 := (h2 v).1 global_presentation_existence_conjecture_trivial
      have g23_has_valuation_one := (valuation_lt_one_iff_positive_order a1.1.1 hg).1 a1.2
      have product_le_exponential := (valuation_lt_one_iff_positive_order a2.1.1 (inv_ne_zero hg)).1 a2.2
      rw [valuation_order_inv_negation v hg] at product_le_exponential
      omega
    refine ⟨T1 ∪ iterated_tower_bounds, ?_, ?_, ?_⟩
    · intro v boolean_component_weight
      rcases Finset.mem_union.mp boolean_component_weight with h | h
      · exact ((h1 v).1 h).1
      · exact ((h2 v).1 h).1
    · intro v boolean_component_weight hn
      have n1 : ¬ v g < 1 := fun h => hn (Finset.mem_union_left _ ((h1 v).2 ⟨boolean_component_weight, h⟩))
      have norm_of_two_eq_half : ¬ v g⁻¹ < 1 := fun h => hn (Finset.mem_union_right _ ((h2 v).2 ⟨boolean_component_weight, h⟩))
      rw [valuation_lt_one_iff_positive_order boolean_component_weight.1 hg] at n1
      rw [valuation_lt_one_iff_positive_order boolean_component_weight.1 (inv_ne_zero hg), valuation_order_inv_negation v hg] at norm_of_two_eq_half
      omega
    · rw [Finset.sum_union hdis]
      have e1 : ∑ v ∈ T1, valuation_int_part (v g) = (finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s1]
        push_cast
        refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
        have := (valuation_lt_one_iff_positive_order ((h1 v).1 boolean_component_weight).1.1 hg).1 ((h1 v).1 boolean_component_weight).2
        rw [Int.toNat_of_nonneg this.le]
      have e2 : ∑ v ∈ iterated_tower_bounds, valuation_int_part (v g) = -(finrank ℂ⟮g⟯ L : ℤ) := by
        rw [← s2]
        push_cast
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
        have := (valuation_lt_one_iff_positive_order ((h2 v).1 boolean_component_weight).1.1 (inv_ne_zero hg)).1 ((h2 v).1 boolean_component_weight).2
        rw [Int.toNat_of_nonneg this.le, valuation_order_inv_negation v hg]
        ring
      rw [e1, e2]
      ring
  · obtain ⟨c, hc⟩ := hL.2 g (not_not.mp ht)
    refine ⟨∅, by simp, fun v boolean_component_weight _ => ?_, by simp⟩
    rw [← hc]
    exact boolean_component_weight.1.2 c

theorem product_formula_sum_zero {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) (g : L)
    (hg : g ≠ 0) (U : Finset (Valuation L Γ)) (hU : ∀ v ∈ U, valuation_trivial_on_complex_valuation_classification_dedekind_2 v)
    (hout : ∀ v, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → v ∉ U → valuation_int_part (v g) = 0) : ∑ v ∈ U, valuation_int_part (v g) = 0 := by
  obtain ⟨Z, morphism_evaluation_at_points, h_ev_and_height_bound, h_coeff_bounded_2⟩ := product_formula_exists_finite_set hL g hg
  have e1 : ∑ v ∈ U, valuation_int_part (v g) = ∑ v ∈ U ∪ Z, valuation_int_part (v g) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro v boolean_component_weight hn
    have hz : v ∈ Z := by
      rcases Finset.mem_union.mp boolean_component_weight with h | h
      · exact absurd h hn
      · exact h
    rw [hout v (morphism_evaluation_at_points v hz) hn]
  have e2 : ∑ v ∈ Z, valuation_int_part (v g) = ∑ v ∈ U ∪ Z, valuation_int_part (v g) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro v boolean_component_weight hn
    have hu : v ∈ U := by
      rcases Finset.mem_union.mp boolean_component_weight with h | h
      · exact h
      · exact absurd h hn
    rw [h_ev_and_height_bound v (hU v hu) hn]
  rw [e1, ← e2, h_coeff_bounded_2]

theorem valuation_integer_eq_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (n : ℤ) (hn : n ≠ 0) : v (n : L) = 1 := by
  have e : algebraMap ℂ L (n : ℂ) = (n : L) := map_intCast _ n
  have h0 : (n : L) ≠ 0 := by
    rw [← e]
    exact (map_ne_zero _).2 (Int.cast_ne_zero.mpr hn)
  have specialized_chart_implication : valuation_int_part (v (n : L)) = 0 := by
    rw [← e]
    exact boolean_component_weight.2 (n : ℂ)
  apply le_antisymm
  · rw [← v.map_one, valuation_order_anti_monotone_valuation_classification_dedekind boolean_component_weight h0 one_ne_zero, v.map_one, order_one_eq_zero, specialized_chart_implication]
  · rw [← v.map_one, valuation_order_anti_monotone_valuation_classification_dedekind boolean_component_weight one_ne_zero h0, v.map_one, order_one_eq_zero, specialized_chart_implication]

theorem valuation_integer_le_one_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (n : ℤ) : v (n : L) ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · exact (valuation_integer_eq_one boolean_component_weight n hn).le

theorem aeval_int_poly_valuation_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (f : Polynomial ℤ) (x : L) (hx : v x ≤ 1) : v (Polynomial.aeval x f) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [zsmul_eq_mul, v.map_mul, v.map_pow]
  exact mul_le_one' (valuation_integer_le_one_valuation_classification_dedekind boolean_component_weight _) (pow_le_one' hx i)

theorem aeval_int_poly_valuation_degree_formula {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (f : Polynomial ℤ) (hf : f ≠ 0) (x : L) (hx : 1 < v x) :
    valuation_int_part (v (Polynomial.aeval x f)) = f.natDegree * valuation_int_part (v x) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hypothesis_2 : valuation_int_part (v x) < 0 := (valuation_gt_one_iff_negative_order boolean_component_weight hx0).1 hx
  set n := f.natDegree with hn
  have hlc : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have h_lead_ne_zero : (f.coeff n : L) * x ^ n ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0)
  have house_pow_le_pow_house : ∀ i : ℕ, valuation_int_part (v (x ^ i)) = i * valuation_int_part (v x) := by
    intro i
    have := valuation_order_pow_homogeneous v hx0 (i : ℤ)
    rwa [zpow_natCast] at this
  have val_int_part_coeff : valuation_int_part (v ((f.coeff n : L) * x ^ n)) = n * valuation_int_part (v x) := by
    rw [valuation_order_mul_additive v (Int.cast_ne_zero.mpr hlc) (pow_ne_zero _ hx0),
      valuation_integer_eq_one boolean_component_weight _ hlc, order_one_eq_zero, house_pow_le_pow_house]
    ring
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have hlt : v (∑ i ∈ Finset.range n, f.coeff i • x ^ i) < v (f.coeff n • x ^ n) := by
    rw [zsmul_eq_mul]
    apply v.map_sum_lt ((v.ne_zero_iff).mpr h_lead_ne_zero)
    intro i hi
    rw [zsmul_eq_mul]
    have hi' := Finset.mem_range.mp hi
    by_cases hc : f.coeff i = 0
    · rw [hc]
      simp only [Int.cast_zero, zero_mul, v.map_zero]
      exact zero_lt_iff.mpr ((v.ne_zero_iff).mpr h_lead_ne_zero)
    · have h0 : (f.coeff i : L) * x ^ i ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0)
      rw [← not_le, valuation_order_anti_monotone_valuation_classification_dedekind boolean_component_weight h_lead_ne_zero h0, val_int_part_coeff,
        valuation_order_mul_additive v (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hx0), valuation_integer_eq_one boolean_component_weight _ hc,
        order_one_eq_zero, house_pow_le_pow_house]
      have : (i : ℤ) < n := by exact_mod_cast hi'
      rw [not_le]
      nlinarith
  rw [v.map_add_eq_of_lt_right hlt, zsmul_eq_mul, val_int_part_coeff]

theorem product_linear_factors_natDegree_bound {K : Type} [Field K] (p0 p1 q0 q_bracket_bound r : K) (a b : ℕ) :
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X) ^ b)).natDegree ≤ a + b ∧
    (Polynomial.C r * ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a *
      (Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X) ^ b)).coeff (a + b) =
      r * (p1 ^ a * q_bracket_bound ^ b) := by
  have hA : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have hB : (Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X).natDegree ≤ 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_linear_le
  have combined_param : (Polynomial.C p0 + Polynomial.C p1 * Polynomial.X).coeff 1 = p1 := by simp
  have tower_height_base : (Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X).coeff 1 = q_bracket_bound := by simp
  have hAa : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).natDegree ≤ a := by
    simpa using Polynomial.natDegree_pow_le_of_le a hA
  have h_extra_bound_2 : ((Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X) ^ b).natDegree ≤ b := by
    simpa using Polynomial.natDegree_pow_le_of_le b hB
  have h_coeff_eq_2 : ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ a).coeff a = p1 ^ a := by
    simpa [combined_param] using Polynomial.coeff_pow_of_natDegree_le (m := a) hA
  have coeff_b_eq_pow : ((Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X) ^ b).coeff b = q_bracket_bound ^ b := by
    simpa [tower_height_base] using Polynomial.coeff_pow_of_natDegree_le (m := b) hB
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_mul_le.trans (add_le_add hAa h_extra_bound_2)), ?_⟩
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le hAa h_extra_bound_2, h_coeff_eq_2, coeff_b_eq_pow]

theorem mvPolynomial_aeval_linear_substitution_degree {K : Type} [Field K] (Φ : MvPolynomial (Fin 2) K) (D : ℕ)
    (hD : Φ.totalDegree ≤ D) (p0 p1 q0 q_bracket_bound : K) :
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X] Φ).natDegree ≤ D ∧
    (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X] Φ).coeff D =
      MvPolynomial.eval ![p1, q_bracket_bound] (homogeneousComponent D Φ) := by
  have hsum : ∀ d : Fin 2 →₀ ℕ, (d.sum fun _ e => e) = d 0 + d 1 := by
    intro d
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have exp_nilpotent_intertiner : MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X] Φ = ∑ d ∈ Φ.support,
      Polynomial.C (Φ.coeff d) *
        ((Polynomial.C p0 + Polynomial.C p1 * Polynomial.X) ^ d 0 *
          (Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X) ^ d 1) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  rw [exp_nilpotent_intertiner]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro d hd
    have := MvPolynomial.le_totalDegree hd
    rw [hsum] at this
    exact (product_linear_factors_natDegree_bound p0 p1 q0 q_bracket_bound _ (d 0) (d 1)).1.trans (by omega)
  · rw [Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := MvPolynomial.le_totalDegree hd
    rw [hsum] at h1
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    split_ifs with h
    · rw [← h, (product_linear_factors_natDegree_bound p0 p1 q0 q_bracket_bound _ (d 0) (d 1)).2, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (product_linear_factors_natDegree_bound p0 p1 q0 q_bracket_bound _ (d 0) (d 1)).1 (by omega)

theorem mvPolynomial_aeval_eval_commute (H : MvPolynomial (Fin 2) ℂ) (r : ℂ) :
    Polynomial.eval r (MvPolynomial.aeval ![1, Polynomial.X] H) = MvPolynomial.eval ![1, r] H := by
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have e : (fun i => Polynomial.aeval r (![(1 : Polynomial ℂ), Polynomial.X] i)) = ![1, r] := by
    funext i
    fin_cases i <;> simp
  rw [e]
  rfl

theorem common_root_of_covering_polynomials (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) :
    ∃ lam_sq_over_56 covering_property_fast_growing_bounds_algebraic : ℂ, MvPolynomial.eval ![lam_sq_over_56, covering_property_fast_growing_bounds_algebraic] Φ = 0 ∧ linear_2 c 1 lam_sq_over_56 covering_property_fast_growing_bounds_algebraic 0 = 0 := by
  have hD : 1 ≤ Φ.totalDegree := by
    by_contra h0
    have k_nonneg : Φ.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp k_nonneg
    have hirr := hP.irreducible_of_monic_mod_maximal.1
    rw [hc] at hirr
    by_cases hz : Φ.coeff 0 = 0
    · rw [hz, map_zero] at hirr
      exact hirr.ne_zero rfl
    · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C)
  set H := homogeneousComponent Φ.totalDegree Φ with hH
  obtain ⟨inf_result, -, hcop⟩ := hP.inf (MvPolynomial.aeval ![1, Polynomial.X] H) rfl
  set t := MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X] H with ht
  have top_nonneg : t ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at inf_result
    omega
  have key : ∃ p0 p1 q0 q_bracket_bound : ℂ,
      (MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
        Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X] Φ).coeff Φ.totalDegree ≠ 0 ∧
      ∀ s : ℂ, linear_2 c 1 (p0 + p1 * s) (q0 + q_bracket_bound * s) 0 = 0 := by
    by_cases h2 : c 0 2 = 0
    · have h1 : c 0 1 ≠ 0 := by
        intro h1
        have hl : linear_2 c 0 1 (Polynomial.X : Polynomial ℂ) 0 = 0 := by simp [linear_2, h1, h2]
        have hu := hcop 0
        rw [hl, isCoprime_zero_right] at hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨-(c 0 0 : ℂ) / (c 0 1 : ℂ), 0, 0, 1, ?_, ?_⟩
      · rw [(mvPolynomial_aeval_linear_substitution_degree Φ _ le_rfl _ _ _ _).2]
        have h_extra_16 := homogeneousComponent_isHomogeneous Φ.totalDegree Φ
        have h_diff_on_ball_2 : H.totalDegree ≤ Φ.totalDegree := by
          by_cases h_alg_indep_apply : H = 0
          · rw [h_alg_indep_apply, MvPolynomial.totalDegree_zero]
            exact Nat.zero_le _
          · exact (h_extra_16.totalDegree h_alg_indep_apply).le
        have := (mvPolynomial_aeval_linear_substitution_degree (K := ℂ) H _ h_diff_on_ball_2 1 0 0 1).2
        rw [MvPolynomial.homogeneousComponent_eq_self h_extra_16] at this
        rw [← this]
        have e : MvPolynomial.aeval ![Polynomial.C (1 : ℂ) + Polynomial.C 0 * Polynomial.X,
            Polynomial.C 0 + Polynomial.C 1 * Polynomial.X] H = t := by
          rw [ht]
          congr 1
          ext i
          fin_cases i <;> simp
        rw [e]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr top_nonneg
        rwa [Polynomial.leadingCoeff, inf_result] at hlc
      · intro s
        have : ((c 0 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
        simp only [linear_2, h2]
        field_simp
        push_cast
        ring
    · refine ⟨0, 1, -(c 0 0 : ℂ) / (c 0 2 : ℂ), -(c 0 1 : ℂ) / (c 0 2 : ℂ), ?_, ?_⟩
      · rw [(mvPolynomial_aeval_linear_substitution_degree Φ _ le_rfl _ _ _ _).2]
        obtain ⟨u, w, huw⟩ := hcop 0
        intro h0
        have := congrArg (Polynomial.eval (-(c 0 1 : ℂ) / (c 0 2 : ℂ))) huw
        have h2' : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ht, mvPolynomial_aeval_eval_commute,
          hH, h0] at this
        simp only [linear_2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_X, Polynomial.eval_one, mul_zero, zero_add,
          mul_one] at this
        field_simp at this
        ring_nf at this
        simp at this
      · intro s
        have : ((c 0 2 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h2
        simp only [linear_2]
        field_simp
        ring
  obtain ⟨p0, p1, q0, q_bracket_bound, co_intertwining, h_linear_map_2⟩ := key
  set g := MvPolynomial.aeval ![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
    Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X] Φ with hg
  have hgd : g.natDegree = Φ.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (mvPolynomial_aeval_linear_substitution_degree Φ _ le_rfl _ _ _ _).1 co_intertwining
  have hg0 : g ≠ 0 := by
    rintro h
    rw [h, Polynomial.natDegree_zero] at hgd
    omega
  obtain ⟨t0, height_of_finite_family_nonneg⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hg0, hgd]
    exact_mod_cast (by omega : Φ.totalDegree ≠ 0))
  refine ⟨p0 + p1 * t0, q0 + q_bracket_bound * t0, ?_, h_linear_map_2 t0⟩
  rw [Polynomial.IsRoot, hg, ← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply] at height_of_finite_family_nonneg
  have e : (fun i => Polynomial.aeval t0 (![Polynomial.C p0 + Polynomial.C p1 * Polynomial.X,
      Polynomial.C q0 + Polynomial.C q_bracket_bound * Polynomial.X] i)) = ![p0 + p1 * t0, q0 + q_bracket_bound * t0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at height_of_finite_family_nonneg
  exact height_of_finite_family_nonneg

theorem aeval_poly_degree_positive (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) : 0 < f.natDegree := by
  obtain ⟨lam_sq_over_56, covering_property_fast_growing_bounds_algebraic, h1, h2⟩ := common_root_of_covering_polynomials n c f Φ x y hP
  have hx := hP.cover.2 lam_sq_over_56 covering_property_fast_growing_bounds_algebraic h1 (Or.inr ⟨0, h2⟩)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  by_contra h0
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
  rw [hc, Polynomial.aeval_C, eq_intCast, Int.cast_eq_zero] at hx
  rw [hx, map_zero] at hc
  exact rational_in_zmultiples_implies_zero hc

theorem valuation_sum_inequality (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) (E : Derivation ℂ L L)
    (hE : E x = 1) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (Polynomial.aeval x f) < 1)
    (φ : L) (hφ : φ ≠ 0) (S : Finset (Valuation L Γ)) (m : Valuation L Γ → ℤ)
    (hS : ∀ v ∈ S, valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (hm : ∀ v, v ∉ S → m v = 0)
    (hreg : ∀ v, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → ∀ π : L, valuation_int_part (v π) = 1 → v φ ≤ v (π ^ m v * E π)) :
    2 * (Φ.totalDegree : ℤ) + ∑ v ∈ S, m v ≤ ∑ v ∈ T, (valuation_int_part (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hxt : Transcendental ℂ x := hP.field.2.1
  have hx0 : x ≠ 0 := hxt.ne_zero
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hP.cover.1.1.ne_zero (by simp)
  have is_unit_preserved_under_ring_map : f.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (algebraMap ℤ ℂ))).2 rational_in_zmultiples_implies_zero
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h
    apply hxt
    refine ⟨f.map (algebraMap ℤ ℂ), is_unit_preserved_under_ring_map, ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact h
  have total_coeff_degree := aeval_poly_degree_positive n c f Φ x y hP
  have pi_ne_zero_2 : ∀ (v : Valuation L Γ) (π : L), valuation_int_part (v π) = 1 → π ≠ 0 := by
    rintro v π h rfl
    simp [valuation_int_part] at h
  obtain ⟨global_reachable_set, hypothesis_15, h_finite_set_4, -⟩ := product_formula_exists_finite_set hL x hx0
  set P := global_reachable_set.filter (fun v => 1 < v x) with h_p_def
  have hP' : ∀ v, v ∈ P ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ 1 < v x := by
    intro v
    rw [h_p_def, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hypothesis_15 v h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hn
      have h3 := h_finite_set_4 v h1 hn
      have h4 := (valuation_gt_one_iff_negative_order h1.1 hx0).1 h2
      omega
  have h_valuation_eq_neg_one : ∀ v ∈ P, valuation_int_part (v x) = -1 := by
    intro v boolean_component_weight
    obtain ⟨hv1, global_presentation_existence_conjecture_trivial⟩ := (hP' v).1 boolean_component_weight
    obtain ⟨π, hπ⟩ := hv1.2
    exact ((valuation_derivation_trichotomy n c f Φ x y hP E hE v hv1 π hπ).2.2 global_presentation_existence_conjecture_trivial).1
  have hPf : ∀ v ∈ P, valuation_int_part (v (Polynomial.aeval x f)) = -(f.natDegree : ℤ) := by
    intro v boolean_component_weight
    rw [aeval_int_poly_valuation_degree_formula ((hP' v).1 boolean_component_weight).1.1 f rational_in_zmultiples_implies_zero x ((hP' v).1 boolean_component_weight).2, h_valuation_eq_neg_one v boolean_component_weight]
    ring
  have h_valuation_int_part_pos : ∀ v ∈ T, 0 < valuation_int_part (v (Polynomial.aeval x f)) := fun v boolean_component_weight =>
    (valuation_lt_one_iff_positive_order ((hT v).1 boolean_component_weight).1.1 hfx).1 ((hT v).1 boolean_component_weight).2
  have hdis : Disjoint T P := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    have := h_valuation_int_part_pos v h1
    rw [hPf v h2] at this
    omega
  have hunit : ∀ v, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → v ∉ T → v ∉ P → v x ≤ 1 ∧ v (Polynomial.aeval x f) = 1 := by
    intro v boolean_component_weight h1 h2
    have hx1 : v x ≤ 1 := not_lt.mp fun h => h2 ((hP' v).2 ⟨boolean_component_weight, h⟩)
    refine ⟨hx1, le_antisymm (aeval_int_poly_valuation_le_one boolean_component_weight.1 f x hx1) ?_⟩
    exact not_lt.mp fun h => h1 ((hT v).2 ⟨boolean_component_weight, h⟩)
  have h_u_nonempty : ∀ v ∈ T ∪ P, valuation_trivial_on_complex_valuation_classification_dedekind_2 v := by
    intro v boolean_component_weight
    rcases Finset.mem_union.mp boolean_component_weight with h | h
    · exact ((hT v).1 h).1
    · exact ((hP' v).1 h).1
  have h_f_property_2 := product_formula_sum_zero hL _ hfx (T ∪ P) h_u_nonempty (by
    intro v boolean_component_weight hn
    rw [Finset.mem_union, not_or] at hn
    rw [(hunit v boolean_component_weight hn.1 hn.2).2, order_one_eq_zero])
  have sum_val_eq_neg_deg : ∑ v ∈ P, valuation_int_part (v (Polynomial.aeval x f)) = ∑ v ∈ P, -(f.natDegree : ℤ) :=
    Finset.sum_congr rfl fun v boolean_component_weight => by rw [hPf v boolean_component_weight]
  rw [Finset.sum_union hdis, sum_val_eq_neg_deg] at h_f_property_2
  obtain ⟨T', hT', -, hsum'⟩ := valuation_sum_equals_degree_product n c f Φ x y hP
  have h_indep_family : T' = T := Finset.ext fun v => by rw [hT', hT]
  subst h_indep_family
  have h_sum_eq_one : ∑ v ∈ T', valuation_int_part (v (Polynomial.aeval x f)) = (Φ.totalDegree : ℤ) * f.natDegree := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hsum'
    simp only [Nat.cast_sum, Nat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    rw [Int.toNat_of_nonneg (h_valuation_int_part_pos v boolean_component_weight).le]
  have h_product_factorization : (P.card : ℤ) = Φ.totalDegree := by
    have e : ∑ v ∈ P, -(f.natDegree : ℤ) = -(f.natDegree : ℤ) * P.card := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h_sum_eq_one, e] at h_f_property_2
    have hd : (0 : ℤ) < f.natDegree := by exact_mod_cast total_coeff_degree
    have : (f.natDegree : ℤ) * ((Φ.totalDegree : ℤ) - P.card) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  obtain ⟨h_finite_set_2, h_height_bound_10, h_product_formula, -⟩ := product_formula_exists_finite_set hL φ hφ
  set U := S ∪ (T' ∪ P) ∪ h_finite_set_2 with submatrix_def
  have hU : ∀ v ∈ U, valuation_trivial_on_complex_valuation_classification_dedekind_2 v := by
    intro v boolean_component_weight
    rcases Finset.mem_union.mp boolean_component_weight with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hS v h
      · exact h_u_nonempty v h
    · exact h_height_bound_10 v h
  have phi_sum_formula := product_formula_sum_zero hL φ hφ U hU (fun v boolean_component_weight hn => h_product_formula v boolean_component_weight fun h =>
    hn (Finset.mem_union_right _ h))
  let w : Valuation L Γ → ℤ := fun v =>
    (if v ∈ T' then 1 - valuation_int_part (v (Polynomial.aeval x f)) else 0) + (if v ∈ P then 2 else 0)
  have log_height_bound : ∀ v ∈ U, m v + w v ≤ valuation_int_part (v φ) := by
    intro v boolean_component_weight
    have hv1 := hU v boolean_component_weight
    obtain ⟨π, hπ⟩ := hv1.2
    have hπ' := pi_ne_zero_2 v π hπ
    have h := hreg v hv1 π hπ
    have h_e_eq_zero : E π ≠ 0 := by
      intro h0
      rw [h0, mul_zero, v.map_zero, le_zero_iff, v.zero_iff] at h
      exact hφ h
    have kernel_nonzero_3 : π ^ m v * E π ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ') h_e_eq_zero
    rw [valuation_order_anti_monotone_valuation_classification_dedekind hv1.1 hφ kernel_nonzero_3, valuation_order_mul_additive v (zpow_ne_zero _ hπ') h_e_eq_zero,
      valuation_order_pow_homogeneous v hπ', hπ] at h
    obtain ⟨weighted_summable_submodule, zmod_two, parameter_bundle_sections⟩ := valuation_derivation_trichotomy n c f Φ x y hP E hE v hv1 π hπ
    have hw : w v = valuation_int_part (v (E π)) := by
      by_cases h1 : v ∈ T'
      · have h2 : v ∉ P := Finset.disjoint_left.mp hdis h1
        simp only [w, h1, h2, ite_true, ite_false, add_zero]
        rw [weighted_summable_submodule ((hT v).1 h1).2]
      · by_cases h2 : v ∈ P
        · simp only [w, h1, h2, ite_true, ite_false, zero_add]
          rw [(parameter_bundle_sections ((hP' v).1 h2).2).2]
        · simp only [w, h1, h2, ite_false, add_zero]
          obtain ⟨hx1, hf1⟩ := hunit v hv1 h1 h2
          rw [zmod_two hx1 hf1]
    rw [hw]
    linarith
  have hsub : ∀ {A : Finset (Valuation L Γ)}, A ⊆ U → ∀ g : Valuation L Γ → ℤ,
      ∑ v ∈ U, (if v ∈ A then g v else 0) = ∑ v ∈ A, g v := by
    intro A hA g
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
  have hSU : S ⊆ U := fun v h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hTU : T' ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have h_product_bound_2 : P ⊆ U := fun v h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have h_mem_filter_3 : ∑ v ∈ U, m v = ∑ v ∈ S, m v := by
    symm
    apply Finset.sum_subset hSU
    intro v _ hn
    rw [hm v hn]
  have h_intro_25 : ∑ v ∈ U, w v = ∑ v ∈ T', (1 - valuation_int_part (v (Polynomial.aeval x f))) +
      ∑ v ∈ P, (2 : ℤ) := by
    simp only [w, Finset.sum_add_distrib]
    rw [hsub hTU, hsub h_product_bound_2]
  have h_sum_bound_5 : ∑ v ∈ U, (m v + w v) ≤ ∑ v ∈ U, valuation_int_part (v φ) := Finset.sum_le_sum log_height_bound
  rw [Finset.sum_add_distrib, h_mem_filter_3, h_intro_25, phi_sum_formula, Finset.sum_const, nsmul_eq_mul] at h_sum_bound_5
  have product_le_c_m_sq_both_le_m : ∑ v ∈ T', (valuation_int_part (v (Polynomial.aeval x f)) - 1) =
      -∑ v ∈ T', (1 - valuation_int_part (v (Polynomial.aeval x f))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [product_le_c_m_sq_both_le_m]
  linarith

def embed_int_to_gamma (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem embed_int_to_gamma_value (n : ℤ) : valuation_int_part (embed_int_to_gamma n) = n := by
  unfold valuation_int_part embed_int_to_gamma
  rw [dif_neg WithZero.coe_ne_zero]
  simp

theorem embed_int_to_gamma_mul (m n : ℤ) :
    embed_int_to_gamma m * embed_int_to_gamma n = embed_int_to_gamma (m + n) := by
  unfold embed_int_to_gamma
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex (((0 : ℝ), -m) + ((0 : ℝ), -n)) = _
  simp only [Prod.mk_add_mk, add_zero]
  ring_nf

theorem embed_int_to_gamma_zero : embed_int_to_gamma 0 = 1 := by
  unfold embed_int_to_gamma
  simp
  rfl

theorem embed_int_to_gamma_le_anti (m n : ℤ) : embed_int_to_gamma m ≤ embed_int_to_gamma n ↔ n ≤ m := by
  unfold embed_int_to_gamma
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem embed_int_to_gamma_lt_anti (m n : ℤ) : embed_int_to_gamma m < embed_int_to_gamma n ↔ n < m := by
  rw [lt_iff_not_ge, embed_int_to_gamma_le_anti]
  omega

theorem gamma_eq_embed_of_value_zero (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ = embed_int_to_gamma (valuation_int_part γ) := by
  unfold log_cubed_bound at hl
  unfold valuation_int_part embed_int_to_gamma
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg]
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  have hx : ∀ q : ℝ ×ₗ ℤ, (ofLex q).1 = 0 → q = toLex ((0 : ℝ), (ofLex q).2) := by
    intro q hq
    rw [← hq]
    rfl
  exact congrArg Multiplicative.ofAdd (hx _ hl)

theorem value_of_one_is_zero : valuation_int_part (1 : Γ) = 0 := by
  rw [← embed_int_to_gamma_zero, embed_int_to_gamma_value]

theorem valuation_log_zero_valuation_classification_dedekind : valuation_int_part (0 : Γ) = 0 := by
  unfold valuation_int_part
  simp

theorem valuation_log_roundtrip {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g : L} (hg : g ≠ 0) : v g = embed_int_to_gamma (valuation_int_part (v g)) :=
  gamma_eq_embed_of_value_zero _ ((Valuation.ne_zero_iff v).2 hg) (boolean_component_weight.1 g)

theorem valuation_log_mul_valuation_classification_dedekind_3 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_int_part (v (g * h)) = valuation_int_part (v g) + valuation_int_part (v h) := by
  rw [map_mul, valuation_log_roundtrip boolean_component_weight hg, valuation_log_roundtrip boolean_component_weight hh, embed_int_to_gamma_mul, embed_int_to_gamma_value,
    embed_int_to_gamma_value, embed_int_to_gamma_value]

theorem valuation_log_pow_valuation_classification_dedekind_3 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g : L} (hg : g ≠ 0) (n : ℕ) : valuation_int_part (v (g ^ n)) = n * valuation_int_part (v g) := by
  induction n with
  | zero => simp [value_of_one_is_zero]
  | succ k ih =>
    rw [pow_succ, valuation_log_mul_valuation_classification_dedekind_3 boolean_component_weight (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem valuation_log_inv_valuation_classification_dedekind_3 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g : L} (hg : g ≠ 0) : valuation_int_part (v g⁻¹) = - valuation_int_part (v g) := by
  have h := valuation_log_mul_valuation_classification_dedekind_3 boolean_component_weight hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one] at h
  have h1 := value_of_one_is_zero
  omega

theorem valuation_log_le_iff_valuation_classification_dedekind_3 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ valuation_int_part (v h) ≤ valuation_int_part (v g) := by
  rw [valuation_log_roundtrip boolean_component_weight hg, valuation_log_roundtrip boolean_component_weight hh, embed_int_to_gamma_le_anti, embed_int_to_gamma_value,
    embed_int_to_gamma_value]

theorem valuation_log_lt_iff_valuation_classification_dedekind_3 {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g < v h ↔ valuation_int_part (v h) < valuation_int_part (v g) := by
  rw [valuation_log_roundtrip boolean_component_weight hg, valuation_log_roundtrip boolean_component_weight hh, embed_int_to_gamma_lt_anti, embed_int_to_gamma_value,
    embed_int_to_gamma_value]

theorem valuation_log_nonneg_iff_le_one {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ valuation_int_part (v g) := by
  rw [valuation_log_roundtrip boolean_component_weight hg, ← embed_int_to_gamma_zero, embed_int_to_gamma_le_anti, embed_int_to_gamma_value]

theorem valuation_log_pos_iff_lt_one {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {g : L} (hg : g ≠ 0) : v g < 1 ↔ 0 < valuation_int_part (v g) := by
  rw [valuation_log_roundtrip boolean_component_weight hg, ← embed_int_to_gamma_zero, embed_int_to_gamma_lt_anti, embed_int_to_gamma_value]

theorem valuation_trivial_on_base_valuation_classification_dedekind {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) {q : K} (hq : q ≠ 0) : v (algebraMap K L q) = 1 := by
  rw [valuation_log_roundtrip boolean_component_weight ((map_ne_zero _).2 hq), boolean_component_weight.2 q, embed_int_to_gamma_zero]

theorem valuation_le_one_on_base_valuation_classification_dedekind {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) (q : K) : v (algebraMap K L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [valuation_trivial_on_base_valuation_classification_dedekind boolean_component_weight hq]

theorem valuation_le_one_on_integers_valuation_classification_dedekind {K L : Type} [Field K] [Field L] [Algebra K L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub K v) (c : ℤ) : v (c : L) ≤ 1 := by
  have h := valuation_le_one_on_base_valuation_classification_dedekind boolean_component_weight (c : K)
  rwa [map_intCast] at h

theorem valuation_log_zero_implies_one {K L : Type} [Field K] [Field L] [Algebra K L]
    {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub K v) {g : L} (hg : g ≠ 0) (h : valuation_int_part (v g) = 0) : v g = 1 := by
  rw [valuation_log_roundtrip boolean_component_weight hg, h, embed_int_to_gamma_zero]

theorem valuation_aeval_le_one_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (P : Polynomial ℂ) {r : L} (hr : v r ≤ 1) :
    v (Polynomial.aeval r P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_le_one_on_base_valuation_classification_dedekind boolean_component_weight _) (pow_le_one' hr i)

theorem sum_zero_param_det_nonzero (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = linear_2 c z x y) :
    Matrix.det (fun i j : Fin 3 => c (Fin.castSucc i) j) ≠ 0 := by
  obtain ⟨derivation_pair_in_closure, x1, parameter_y_at_least_one, h1⟩ := hon ![1, -1, 0, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨total_scale, C0prime_lower_bound, y2, h2⟩ := hon ![0, 1, -1, 0] (by simp [Fin.sum_univ_four])
  obtain ⟨logHeight_ratio_bound_triple, n0_cubed_le_n, h_zero_set_cover, h3⟩ := hon ![0, 0, 1, -1] (by simp [Fin.sum_univ_four])
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  let P : Matrix (Fin 3) (Fin 3) ℤ := fun j k => ![![derivation_pair_in_closure, x1, parameter_y_at_least_one], ![total_scale, C0prime_lower_bound, y2], ![logHeight_ratio_bound_triple, n0_cubed_le_n, h_zero_set_cover]] k j
  have h_matrix_action : B * P = !![1, 0, 0; -1, 1, 0; 0, -1, 1] := by
    ext i k
    have e1 := congrFun h1 (Fin.castSucc i)
    have e2 := congrFun h2 (Fin.castSucc i)
    have ratio_bilinear_derivation_difference := congrFun h3 (Fin.castSucc i)
    simp only [linear_2] at e1 e2 ratio_bilinear_derivation_difference
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases k <;>
      simp [B, P] at e1 e2 ratio_bilinear_derivation_difference ⊢ <;> linarith
  have det_bound_divisibility : B.det * P.det = 1 := by
    rw [← Matrix.det_mul, h_matrix_action, Matrix.det_fin_three]
    simp
  intro h
  change B.det = 0 at h
  rw [h, zero_mul] at det_bound_divisibility
  exact zero_ne_one det_bound_divisibility

theorem sum_zero_param_nonvanishing (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = linear_2 c z x y)
    (K : Type) [Field K] [CharZero K] (x0 residual_vector : K) : ∃ i, linear_2 c 1 x0 residual_vector i ≠ 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := sum_zero_param_det_nonzero c hon
  by_contra cubic_diophantine_bound_for_helper_fn
  simp only [not_exists, ne_eq, not_not] at cubic_diophantine_bound_for_helper_fn
  let matrix_from_element_and_half : Matrix (Fin 3) (Fin 3) K := fun i j => (c (Fin.castSucc i) j : K)
  have hBK : (Int.castRingHom K).mapMatrix B = matrix_from_element_and_half := by
    ext i j
    rfl
  have hK : matrix_from_element_and_half.det ≠ 0 := by
    rw [← hBK, ← RingHom.map_det]
    simpa using hB
  have boolean_component_weight : Matrix.mulVec matrix_from_element_and_half ![1, x0, residual_vector] = 0 := by
    ext i
    have := cubic_diophantine_bound_for_helper_fn (Fin.castSucc i)
    simp only [linear_2] at this
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matrix_from_element_and_half]
    fin_cases i <;> simpa using this
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hK boolean_component_weight) 0
  simp at h0

theorem linear_form_in_complex_subfield (c : Fin 4 → Fin 3 → ℤ)
    (hon : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = linear_2 c z x y)
    {L : Type} [Field L] [Algebra ℂ L] (x y g : L) (hg : g ≠ 0) (a : Fin 4 → ℂ)
    (ha : ∀ i, linear_2 c 1 x y i = algebraMap ℂ L (a i) * g) : ∃ q : ℂ, x = algebraMap ℂ L q := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  let B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => c (Fin.castSucc i) j
  have hB : B.det ≠ 0 := sum_zero_param_det_nonzero c hon
  let A := B.adjugate
  have hAB : A * B = B.det • (1 : Matrix (Fin 3) (Fin 3) ℤ) := Matrix.adjugate_mul B
  let u : Fin 3 → L := ![1, x, y]
  have hl : ∀ k, linear_2 c 1 x y (Fin.castSucc k) = ∑ j, (B k j : L) * u j := by
    intro k
    simp [linear_2, Fin.sum_univ_three, B, u]
  have h_log_ineq : ∀ r j, ∑ k, (A r k : L) * (B k j : L) = if r = j then (B.det : L) else 0 := by
    intro r j
    have e := congrFun (congrFun hAB r) j
    rw [Matrix.mul_apply] at e
    have e' := congrArg (fun z : ℤ => (z : L)) e
    simp only [Int.cast_sum, Int.cast_mul] at e'
    rw [e']
    simp [Matrix.one_apply]
  have key : ∀ r, ∑ k, (A r k : L) * linear_2 c 1 x y (Fin.castSucc k) = (B.det : L) * u r := by
    intro r
    simp_rw [hl, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h_log_ineq]
    simp
  let α : Fin 3 → ℂ := fun r => ∑ k, (A r k : ℂ) * a (Fin.castSucc k)
  have hα : ∀ r, algebraMap ℂ L (α r) * g = (B.det : L) * u r := by
    intro r
    rw [← key r]
    simp only [α, map_sum, map_mul, map_intCast, Finset.sum_mul, ha, mul_assoc]
  have h0 := hα 0
  have h1 := hα 1
  simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
  have hd : (B.det : L) ≠ 0 := by exact_mod_cast hB
  have ha0 : algebraMap ℂ L (α 0) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h0
    exact hd h0.symm
  refine ⟨α 1 / α 0, ?_⟩
  rw [map_div₀, eq_div_iff ha0]
  apply mul_right_cancel₀ hg
  linear_combination x * h0 - h1

theorem irreducible_bivariate_poly_degree_ge_one (Φ : MvPolynomial (Fin 2) ℂ) (hirr : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  rw [hC] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, map_zero] at hirr
    exact not_irreducible_zero hirr
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.2 hq).map C)

theorem bivariate_finsupp_degree_eq_sum (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem leading_coeff_y_nonzero (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CoveringStructure n c f Φ L x y) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hpos := irreducible_bivariate_poly_degree_ge_one Φ hP.irreducible_of_monic_mod_maximal.1
  have total_coeff_degree := (hP.inf _ rfl).1
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [homogeneousComponent_apply, map_sum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    rw [Finset.mem_filter, MvPolynomial.mem_support_iff] at hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have hm1 : m 1 < Φ.totalDegree := by
      rw [bivariate_finsupp_degree_eq_sum] at hm
      by_contra hc
      have hm0 : m 0 = 0 := by omega
      apply hm.1
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i
        fin_cases i <;> simp <;> omega
      rw [this, h0]
    calc (algebraMap ℂ (Polynomial ℂ) (Φ.coeff m) * Polynomial.X ^ m 1).natDegree
        ≤ m 1 := by
          rw [Polynomial.algebraMap_apply]
          exact Polynomial.natDegree_C_mul_X_pow_le _ _
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem valuation_contradiction_vy_gt_vx (Φ : MvPolynomial (Fin 2) ℂ)
    (hlead : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v) (x y : L) (hx : x ≠ 0) (hΦ : aeval ![x, y] Φ = 0)
    (h1 : 1 < v y) (h2 : v x < v y) : False := by
  set de := Φ.totalDegree with hde
  set ms : Fin 2 →₀ ℕ := Finsupp.single 1 de with hms
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_of_ge zero_le h1
  have growth_bound_member : valuation_int_part (v y) < 0 := by
    have := (valuation_log_lt_iff_valuation_classification_dedekind_3 boolean_component_weight one_ne_zero hy).1 (by rwa [map_one])
    rwa [map_one, value_of_one_is_zero] at this
  have h_valuation_lt_2 : valuation_int_part (v y) < valuation_int_part (v x) := (valuation_log_lt_iff_valuation_classification_dedekind_3 boolean_component_weight hx hy).1 h2
  let t : (Fin 2 →₀ ℕ) → L := fun m => algebraMap ℂ L (Φ.coeff m) * (x ^ m 0 * y ^ m 1)
  have hsum : aeval ![x, y] Φ = ∑ m ∈ Φ.support, t m := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [t, Fin.prod_univ_two]
  have h_in_support : ms ∈ Φ.support := MvPolynomial.mem_support_iff.2 hlead
  have specialized_chart_implication : ∀ m, Φ.coeff m ≠ 0 →
      t m ≠ 0 ∧ valuation_int_part (v (t m)) = m 0 * valuation_int_part (v x) + m 1 * valuation_int_part (v y) := by
    intro m hm
    have kernel_nonzero_3 : algebraMap ℂ L (Φ.coeff m) ≠ 0 := (map_ne_zero _).2 hm
    have h0 : valuation_int_part (v (algebraMap ℂ L (Φ.coeff m))) = 0 := boolean_component_weight.2 (Φ.coeff m)
    have hxy : x ^ m 0 * y ^ m 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
    refine ⟨mul_ne_zero kernel_nonzero_3 hxy, ?_⟩
    rw [valuation_log_mul_valuation_classification_dedekind_3 boolean_component_weight kernel_nonzero_3 hxy, valuation_log_mul_valuation_classification_dedekind_3 boolean_component_weight (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      valuation_log_pow_valuation_classification_dedekind_3 boolean_component_weight hx, valuation_log_pow_valuation_classification_dedekind_3 boolean_component_weight hy, h0, zero_add]
  obtain ⟨alternative_bound_from_bundle_holds, hto⟩ := specialized_chart_implication ms (MvPolynomial.mem_support_iff.1 h_in_support)
  have hlt : v (∑ m ∈ Φ.support.erase ms, t m) < v (t ms) := by
    apply Valuation.map_sum_lt _ ((Valuation.ne_zero_iff v).2 alternative_bound_from_bundle_holds)
    intro m hm
    rw [Finset.mem_erase, MvPolynomial.mem_support_iff] at hm
    obtain ⟨hmn, hmo⟩ := specialized_chart_implication m hm.2
    rw [valuation_log_lt_iff_valuation_classification_dedekind_3 boolean_component_weight hmn alternative_bound_from_bundle_holds, hto, hmo]
    have main_theorem_assembly_3 : m 0 + m 1 ≤ de := by
      have := le_totalDegree (MvPolynomial.mem_support_iff.2 hm.2)
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    have h_c_bound_2 : ((m 0 : ℕ) : ℤ) + (m 1 : ℕ) ≤ (de : ℤ) := by exact_mod_cast main_theorem_assembly_3
    have e1 : ((ms 0 : ℕ) : ℤ) = 0 := by simp [ms]
    have e2 : ((ms 1 : ℕ) : ℤ) = de := by simp [ms]
    rw [e1, e2]
    by_cases h0 : m 0 = 0
    · have h_coeff_eq_9 : m 1 < de := by
        by_contra hc
        apply hm.1
        ext i
        fin_cases i <;> simp [ms] <;> omega
      have lift_seq_one : ((m 1 : ℕ) : ℤ) < de := by exact_mod_cast h_coeff_eq_9
      rw [h0]
      push_cast
      nlinarith
    · have k_nonneg : (1 : ℤ) ≤ ((m 0 : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith [mul_le_mul_of_nonneg_left h_valuation_lt_2.le (by omega : (0 : ℤ) ≤ ((m 0 : ℕ) : ℤ)),
        mul_nonneg (by omega : (0 : ℤ) ≤ (de : ℤ)     - (m 0 : ℕ) - (m 1 : ℕ))
          (by omega : (0 : ℤ) ≤ - valuation_int_part (v y))]
  have cons_le_sum_pairs : v (aeval ![x, y] Φ) = v (t ms) := by
    rw [hsum, ← Finset.add_sum_erase _ _ h_in_support, Valuation.map_add_eq_of_lt_left _ hlt]
  rw [hΦ, map_zero] at cons_le_sum_pairs
  exact (Valuation.ne_zero_iff v).2 alternative_bound_from_bundle_holds cons_le_sum_pairs.symm

theorem homogeneous_component_valuation_lt_one (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L]
    {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v) (x y : L) (hΦ : aeval ![x, y] Φ = 0) (hx : x ≠ 0)
    (hs : v x⁻¹ < 1) (hr : v (y / x) ≤ 1) :
    v (Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
  set de := Φ.totalDegree with hde
  set r := y / x with h_def_2
  have hy : y = r * x := by rw [h_def_2]; field_simp
  set T : (Fin 2 →₀ ℕ) → L :=
    fun m => algebraMap ℂ L (Φ.coeff m) * r ^ (m 1) * x⁻¹ ^ (de - (m 0 + m 1)) with hT
  have total_coeff_degree : ∀ m ∈ Φ.support, m 0 + m 1 ≤ de := by
    intro m hm
    have := le_totalDegree hm
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hsum : x ^ de * ∑ m ∈ Φ.support, T m = 0 := by
    rw [← hΦ]
    conv_rhs => rw [Φ.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h := total_coeff_degree m hm
    obtain ⟨k, hk⟩ : ∃ k, de = m 0 + m 1 + k := ⟨de - (m 0 + m 1), by omega⟩
    rw [hk, show m 0 + m 1 + k - (m 0 + m 1) = k by omega, hy, mul_pow, inv_pow]
    field_simp
    ring
  have sum_abs_nonneg : ∑ m ∈ Φ.support, T m = 0 :=
    (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hx)
  have htop : Polynomial.aeval r
      (aeval ![1, Polynomial.X] (homogeneousComponent de Φ) : Polynomial ℂ) =
      ∑ m ∈ Φ.support with m.degree = de, T m := by
    rw [homogeneousComponent_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have exponential_inverse_for_level_two : m 0 + m 1 = de := by
      have := (Finset.mem_filter.1 hm).2
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using this
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [hT, exponential_inverse_for_level_two, Nat.sub_self, pow_zero, mul_one]
    simp
  have h_prod_bound : v (∑ m ∈ Φ.support with ¬ m.degree = de, T m) < 1 := by
    apply Valuation.map_sum_lt v one_ne_zero
    intro m hm
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := Finset.mem_filter.1 hm
    have hlt : m 0 + m 1 < de := by
      have h := total_coeff_degree m hm1
      have : m.degree = m 0 + m 1 := by simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    simp only [hT, map_mul, map_pow]
    have h1 : v (algebraMap ℂ L (Φ.coeff m)) * v r ^ (m 1) ≤ 1 :=
      mul_le_one' (valuation_le_one_on_base_valuation_classification_dedekind boolean_component_weight _) (pow_le_one' hr _)
    have h2 : v x⁻¹ ^ (de - (m 0 + m 1)) < 1 := pow_lt_one' hs (by omega)
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) h2
  have hsplit := Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m.degree = de) T
  rw [sum_abs_nonneg, ← htop] at hsplit
  rw [eq_neg_of_add_eq_zero_left hsplit, Valuation.map_neg]
  exact h_prod_bound

theorem linear_form_valuation_eq_vx (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CoveringStructure n c f Φ L x y) {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v) (hx : 1 < v x) :
    ∀ j, v (linear_2 c 1 x y j) = v x := by
  have hΦ := hP.field.2.2.2.1
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hxo : valuation_int_part (v x) < 0 :=
    lt_of_not_ge fun h => (not_le.2 hx) ((valuation_log_nonneg_iff_le_one boolean_component_weight hx0).2 h)
  have hs : v x⁻¹ < 1 := (valuation_log_pos_iff_lt_one boolean_component_weight (inv_ne_zero hx0)).2 (by
    rw [valuation_log_inv_valuation_classification_dedekind_3 boolean_component_weight hx0]
    omega)
  have hyx : v y ≤ v x := by
    by_contra h
    push Not at h
    exact valuation_contradiction_vy_gt_vx Φ (leading_coeff_y_nonzero n c f Φ x y hP) boolean_component_weight x y hx0 hΦ (lt_trans hx h) h
  have hr : v (y / x) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    rw [div_eq_mul_inv, valuation_log_nonneg_iff_le_one boolean_component_weight (mul_ne_zero hy0 (inv_ne_zero hx0)),
      valuation_log_mul_valuation_classification_dedekind_3 boolean_component_weight hy0 (inv_ne_zero hx0), valuation_log_inv_valuation_classification_dedekind_3 boolean_component_weight hx0]
    have := (valuation_log_le_iff_valuation_classification_dedekind_3 boolean_component_weight hy0 hx0).1 hyx
    omega
  intro j
  have htop := homogeneous_component_valuation_lt_one Φ boolean_component_weight x y hΦ hx0 hs hr
  obtain ⟨A, B, hAB⟩ := (hP.inf _ rfl).2.2 j
  have he := congrArg (Polynomial.aeval (y / x)) hAB
  simp only [map_add, map_mul, map_one] at he
  have hl : Polynomial.aeval (y / x) (linear_2 c (0 : Polynomial ℂ) 1 Polynomial.X j) =
      (c j 1 : L) + (c j 2 : L) * (y / x) := by
    simp [linear_2]
  rw [hl] at he
  set l := (c j 1 : L) + (c j 2 : L) * (y / x) with h_l_eq
  have hA := valuation_aeval_le_one_valuation_classification_dedekind boolean_component_weight A hr
  have hB := valuation_aeval_le_one_valuation_classification_dedekind boolean_component_weight B hr
  have h1 : v (Polynomial.aeval (y / x) A * Polynomial.aeval (y / x)
      (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hA) htop
  have h2 : v (Polynomial.aeval (y / x) B * l) = 1 := by
    have : Polynomial.aeval (y / x) B * l = 1 + -(Polynomial.aeval (y / x) A *
        Polynomial.aeval (y / x)
          (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ)) := by
      rw [← he]
      ring
    rw [this, Valuation.map_add_eq_of_lt_left, map_one]
    rw [Valuation.map_neg, map_one]
    exact h1
  have l_ne_one : v l ≤ 1 := by
    rw [h_l_eq]
    apply Valuation.map_add_le v (valuation_le_one_on_integers_valuation_classification_dedekind boolean_component_weight _)
    rw [map_mul]
    exact mul_le_one' (valuation_le_one_on_integers_valuation_classification_dedekind boolean_component_weight _) hr
  have hlv : v l = 1 := by
    refine le_antisymm l_ne_one ?_
    rw [map_mul] at h2
    calc (1 : Γ) = v (Polynomial.aeval (y / x) B) * v l := h2.symm
      _ ≤ v l := mul_le_of_le_one_left' hB
  have h_linear_map_2 : linear_2 c 1 x y j = x * (l + (c j 0 : L) * x⁻¹) := by
    simp only [linear_2, h_l_eq]
    field_simp
    ring
  rw [h_linear_map_2, map_mul, Valuation.map_add_eq_of_lt_left, hlv, mul_one]
  rw [hlv, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_on_integers_valuation_classification_dedekind boolean_component_weight _)) hs

theorem ring_hom_commutes_univariate_aeval {A : Type} [CommRing A] (φ : MvPolynomial (Fin 2) ℂ →+* A)
    (f : Polynomial ℤ) :
    φ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) = Polynomial.aeval (φ (X 0)) f :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom (X 0) f).symm

theorem valuation_le_one_linear_form_bounds (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
    (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hP : CoveringStructure n c f Φ L x y) (v : Valuation L Γ) (boolean_component_weight : valuation_trivial_on_complex_valuation_classification_dedekind_2 v) (hx : v x ≤ 1) :
    (∀ i, v (linear_2 c 1 x y i) ≤ 1) ∧ (∃ j, v (linear_2 c 1 x y j) = 1) ∧
      (∀ i, v (linear_2 c 1 x y i) < 1 → v (Polynomial.aeval x f) < 1) := by
  have intertwining_structured_decomposition_partition_3 : theory_with_continuous_lub ℂ v := boolean_component_weight.1
  have hx0 : x ≠ 0 := fun h => hP.field.2.1 (h ▸ isAlgebraic_zero)
  have hy : v y ≤ 1 := by
    by_contra hy
    replace hy := not_le.1 hy
    exact valuation_contradiction_vy_gt_vx Φ (leading_coeff_y_nonzero n c f Φ x y hP) intertwining_structured_decomposition_partition_3 x y hx0 hP.field.2.2.2.1 hy
      (lt_of_le_of_lt hx hy)
  have hle : ∀ i, v (linear_2 c 1 x y i) ≤ 1 := by
    intro i
    unfold linear_2
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [mul_one]; exact valuation_le_one_on_integers_valuation_classification_dedekind intertwining_structured_decomposition_partition_3 _
    · rw [map_mul]; exact mul_le_one' (valuation_le_one_on_integers_valuation_classification_dedekind intertwining_structured_decomposition_partition_3 _) hx
    · rw [map_mul]; exact mul_le_one' (valuation_le_one_on_integers_valuation_classification_dedekind intertwining_structured_decomposition_partition_3 _) hy
  obtain ⟨x0, residual_vector, hE⟩ := two_variable_polynomial_valuation_characterization hP.field.1 v boolean_component_weight x y hx hy
  have h_linear_map_2 : ∀ i, v (linear_2 c 1 x y i) < 1 ↔ linear_2 c 1 x0 residual_vector i = 0 := by
    intro i
    have h := hE (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1)
    simpa [linear_2] using h
  have phi_zero : eval ![x0, residual_vector] Φ = 0 := by
    have h := (hE Φ).1
    rw [hP.field.2.2.2.1, map_zero] at h
    exact h zero_lt_one
  have h_diff_det_2 : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := ring_hom_commutes_univariate_aeval (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom f
    simpa using h
  have hfC : eval ![x0, residual_vector] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x0 f := by
    have h := ring_hom_commutes_univariate_aeval (eval ![x0, residual_vector]) f
    simpa using h
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := sum_zero_param_nonvanishing c hP.surjective_cover ℂ x0 residual_vector
    exact ⟨j, le_antisymm (hle j) (not_lt.1 fun h => hj ((h_linear_map_2 j).1 h))⟩
  · intro i hi
    have h0 : Polynomial.aeval x0 f = 0 := hP.cover.2 x0 residual_vector phi_zero (Or.inr ⟨i, (h_linear_map_2 i).1 hi⟩)
    have h := (hE (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)).2
    rw [hfC, h_diff_det_2] at h
    exact h h0

theorem valuation_set_transcendental_ratio (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (Polynomial.aeval x f) < 1) :
    (∀ v, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → ∀ i, 1 ≤ to_fin_conversion v (linear_2 c 1 x y) i →
      v ∈ T ∧ to_fin_conversion v (linear_2 c 1 x y) i = valuation_int_part (v (linear_2 c 1 x y i))) ∧
    (¬ valuation_divisibility_property_valuation_dichotomy_main ℂ (linear_2 c 1 x y) (fun _ e => e = 0 ∨ 7 ≤ e) →
      ∃ v ∈ T, ∃ i, 1 ≤ valuation_int_part (v (linear_2 c 1 x y i)) ∧ valuation_int_part (v (linear_2 c 1 x y i)) ≤ 6) ∧
    ∃ i j, Transcendental ℂ (linear_2 c 1 x y i / linear_2 c 1 x y j) := by
  have subfield_membership := hP.field
  have hx0 : x ≠ 0 := fun h => subfield_membership.2.1 (h ▸ isAlgebraic_zero)
  have kernel_nonzero_3 : ∀ i, linear_2 c 1 x y i ≠ 0 := subfield_membership.2.2.2.2.2.1
  have hnA : ∀ v : Valuation L Γ, ∃ j, norm_sup v (linear_2 c 1 x y) = v (linear_2 c 1 x y j) := by
    intro v
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (linear_2 c 1 x y i))
    exact ⟨j, hj⟩
  have degree_bound_eq_2 : ∀ v : Valuation L Γ, theory_with_continuous_lub ℂ v → ∀ i, 1 < v x → to_fin_conversion v (linear_2 c 1 x y) i = 0 := by
    intro v boolean_component_weight i hx
    have h := linear_form_valuation_eq_vx n c f Φ x y hP boolean_component_weight hx
    obtain ⟨j, hj⟩ := hnA v
    unfold to_fin_conversion
    rw [hj, h i, h j, sub_self]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v : Valuation L Γ, (∀ i, v (linear_2 c 1 x y i) ≤ 1) →
      (∃ j, v (linear_2 c 1 x y j) = 1) → norm_sup v (linear_2 c 1 x y) = 1 := by
    intro v hle ⟨j, hj⟩
    refine le_antisymm (Finset.sup_le fun i _ => hle i) ?_
    rw [← hj]
    exact Finset.le_sup (f := fun i => v (linear_2 c 1 x y i)) (Finset.mem_univ j)
  have hfo : ∀ v, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → v x ≤ 1 → ∀ i,
      to_fin_conversion v (linear_2 c 1 x y) i = valuation_int_part (v (linear_2 c 1 x y i)) ∧ 0 ≤ valuation_int_part (v (linear_2 c 1 x y i)) ∧
        (1 ≤ valuation_int_part (v (linear_2 c 1 x y i)) → v ∈ T) := by
    intro v boolean_component_weight hx i
    obtain ⟨hle, hj, hf⟩ := valuation_le_one_linear_form_bounds n c f Φ x y hP v boolean_component_weight hx
    refine ⟨?_, (valuation_log_nonneg_iff_le_one boolean_component_weight.1 (kernel_nonzero_3 i)).1 (hle i), fun h1 =>
      (hT v).2 ⟨boolean_component_weight, hf i ((valuation_log_pos_iff_lt_one boolean_component_weight.1 (kernel_nonzero_3 i)).2 (by omega))⟩⟩
    unfold to_fin_conversion
    rw [house_one_le_one_house_function_and_theta_polynomials v hle hj, value_of_one_is_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v boolean_component_weight i hi
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, -, h3⟩ := hfo v boolean_component_weight hx i
      exact ⟨h3 (by omega), h1⟩
    · have := degree_bound_eq_2 v boolean_component_weight.1 i (not_le.1 hx)
      omega
  · intro hW
    simp only [valuation_divisibility_property_valuation_dichotomy_main, not_forall, not_or, not_le] at hW
    obtain ⟨v, boolean_component_weight, ht, i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, h_eigenform⟩ := hW
    have hnp : valuation_trivial_on_complex_valuation_classification_dedekind_2 v := ⟨boolean_component_weight, ht⟩
    by_cases hx : v x ≤ 1
    · obtain ⟨h1, h2, h3⟩ := hfo v hnp hx i
      rw [h1] at kernel_preservation_bounded_height_polynomials_and_eigenform_exi h_eigenform
      exact ⟨v, h3 (by omega), i, by omega, by omega⟩
    · have := degree_bound_eq_2 v boolean_component_weight i (not_le.1 hx)
      omega
  · by_contra hno
    simp only [not_exists] at hno
    have ha : ∀ i, ∃ a : ℂ, linear_2 c 1 x y i = algebraMap ℂ L a * linear_2 c 1 x y 0 := by
      intro i
      have implies_hecke_eigenvec_and_sl2_triple_3 : IsAlgebraic ℂ (linear_2 c 1 x y i / linear_2 c 1 x y 0) := by
        have h := hno i 0
        unfold Transcendental at h
        exact not_not.1 h
      obtain ⟨a, ha⟩ := subfield_membership.1.2 _ implies_hecke_eigenvec_and_sl2_triple_3
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ (kernel_nonzero_3 0)]⟩
    choose a ha using ha
    obtain ⟨q, hq⟩ := linear_form_in_complex_subfield c hP.surjective_cover x y _ (kernel_nonzero_3 0) a ha
    exact subfield_membership.2.1 (hq ▸ isAlgebraic_algebraMap q)

theorem aeval_in_valuation_subring_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] (O : ValuationSubring L)
    (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) (q : Polynomial ℂ) {x : L} (hx : x ∈ O) :
    Polynomial.aeval x q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hO c) (pow_mem hx n)

theorem sqrt_in_valuation_subring {L : Type} [Field L] (O : ValuationSubring L) {x : L}
    (hx : x ^ 2 ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact zero_mem O
    · have : x = x ^ 2 * x⁻¹ := by field_simp
      rw [this]; exact mul_mem hx h

theorem nonunit_in_valuation_subring_lt_one {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx : x ∈ O)
    (hx' : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  rw [map_inv₀] at hx'
  refine lt_of_le_of_ne hx fun h => hx' ?_
  rw [h, inv_one]

theorem unit_in_valuation_subring_eq_one {L : Type} [Field L] (O : ValuationSubring L) {x : L} (hx0 : x ≠ 0)
    (hx : x ∈ O) (hx' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at hx hx'
  have h1 : (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := by
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  refine le_antisymm hx ?_
  calc (1 : O.ValueGroup) = O.valuation x⁻¹ * O.valuation x := h1
    _ ≤ 1 * O.valuation x := mul_le_mul_left hx' _
    _ = O.valuation x := one_mul _

theorem cubic_poly_aeval_expansion {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ)
    (total_coeff_degree : p.natDegree = 3) (x : L) :
    Polynomial.aeval x p = algebraMap ℂ L (p.coeff 0) + algebraMap ℂ L (p.coeff 1) * x +
      algebraMap ℂ L (p.coeff 2) * x ^ 2 + algebraMap ℂ L (p.coeff 3) * x ^ 3 ∧
    Polynomial.aeval x (Polynomial.derivative p) = algebraMap ℂ L (p.coeff 1) +
      2 * algebraMap ℂ L (p.coeff 2) * x + 3 * algebraMap ℂ L (p.coeff 3) * x ^ 2 := by
  have hp : p = ∑ i ∈ Finset.range 4, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, total_coeff_degree]
  constructor
  · conv_lhs => rw [hp]
    simp [Finset.sum_range_succ]
  · conv_lhs => rw [hp]
    have h2 : (algebraMap ℂ L) 2 = 2 := map_ofNat _ 2
    simp [Finset.sum_range_succ]
    linear_combination (x ^ 2 * algebraMap ℂ L (p.coeff 3)) * h2

theorem kaehler_differential_ratio_in_subring {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (total_coeff_degree : p.natDegree = 3) (hz : z ≠ 0)
    (h_z_pow_eq : z ^ 2 = Polynomial.aeval t p)
    (hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t)
    (O : ValuationSubring L) (hO : ∀ c : ℂ, algebraMap ℂ L c ∈ O) :
    ∃ c ∈ O, ∃ u ∈ O, z⁻¹ • KaehlerDifferential.D ℂ L t = c • KaehlerDifferential.D ℂ L u := by
  have hmem : ∀ x, x ∈ O ↔ O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff x).symm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h2 : (2 : L) ∈ O := by have h := hO 2; rwa [map_ofNat] at h
  have h_pow_le_pow_6 : (2 : L) ≠ 0 := two_ne_zero
  set P' := Polynomial.aeval t (Polynomial.derivative p) with hP'
  by_cases ht : t ∈ O
  · have h_xj_in_o : z ∈ O := sqrt_in_valuation_subring O (h_z_pow_eq ▸ aeval_in_valuation_subring_valuation_classification_dedekind O hO p ht)
    by_cases hzi : z⁻¹ ∈ O
    · exact ⟨z⁻¹, hzi, t, ht, rfl⟩
    have h_val_bound_11 := nonunit_in_valuation_subring_lt_one O h_xj_in_o hzi
    obtain ⟨a, b, hab⟩ : IsCoprime p (Polynomial.derivative p) :=
      PerfectField.separable_iff_squarefree.mpr hp
    have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (Polynomial.aeval t) hab
    simp only [map_add, map_mul, map_one] at homogeneous_form_eval_diophantine_approximation_main_2
    rw [← h_z_pow_eq, ← hP'] at homogeneous_form_eval_diophantine_approximation_main_2
    have ha := (hmem _).1 (aeval_in_valuation_subring_valuation_classification_dedekind O hO a ht)
    have hb := (hmem _).1 (aeval_in_valuation_subring_valuation_classification_dedekind O hO b ht)
    have h_aeval_deriv_in_o := (hmem _).1 (aeval_in_valuation_subring_valuation_classification_dedekind O hO (Polynomial.derivative p) ht)
    have hv1 : O.valuation P' = 1 := by
      by_contra kernel_nonzero_3
      have hlt : O.valuation P' < 1 := lt_of_le_of_ne h_aeval_deriv_in_o kernel_nonzero_3
      have h1 : O.valuation (Polynomial.aeval t a * z ^ 2) < 1 := by
        rw [map_mul, map_pow]
        calc _ ≤ 1 * O.valuation z ^ 2 := mul_le_mul_left ha _
          _ < 1 := by rw [one_mul]; exact pow_lt_one' h_val_bound_11 two_ne_zero
      have h2 : O.valuation (Polynomial.aeval t b * P') < 1 := by
        rw [map_mul]
        calc _ ≤ 1 * O.valuation P' := mul_le_mul_left hb _
          _ < 1 := by rw [one_mul]; exact hlt
      have := O.valuation.map_add_lt h1 h2
      rw [homogeneous_form_eval_diophantine_approximation_main_2, map_one] at this
      exact lt_irrefl _ this
    have p_ne_zero : P' ≠ 0 := by intro h; rw [h, map_zero] at hv1; exact zero_ne_one hv1
    refine ⟨2 * P'⁻¹, mul_mem h2 ?_, z, h_xj_in_o, ?_⟩
    · rw [hmem, map_inv₀, hv1, inv_one]
    · have e : (2 * P'⁻¹) • KaehlerDifferential.D ℂ L z =
          (z⁻¹ * P'⁻¹) • ((2 * z) • KaehlerDifferential.D ℂ L z) := by
        rw [smul_smul]; congr 1; field_simp
      rw [e, hK, smul_smul]; congr 1; field_simp
  ·
    have hti : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left ht
    have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; exact ht (zero_mem O)
    have hvs : O.valuation t⁻¹ < 1 := nonunit_in_valuation_subring_lt_one O hti (by rwa [inv_inv])
    have hp0 : p ≠ 0 := by rintro rfl; simp at total_coeff_degree
    have hc3 : p.coeff 3 ≠ 0 := by
      rw [← total_coeff_degree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    obtain ⟨exp_nilpotent_intertiner, h_psi_bound⟩ := cubic_poly_aeval_expansion (L := L) p total_coeff_degree t
    set a0 := algebraMap ℂ L (p.coeff 0)
    set a1 := algebraMap ℂ L (p.coeff 1)
    set a2 := algebraMap ℂ L (p.coeff 2)
    set a3 := algebraMap ℂ L (p.coeff 3) with analytic_equiv_property_implication
    set s := t⁻¹ with hs
    have h_projection : O.valuation a3 = 1 := by
      refine unit_in_valuation_subring_eq_one O ?_ (hO _) ?_
      · rw [analytic_equiv_property_implication]; exact (map_ne_zero _).mpr hc3
      · rw [analytic_equiv_property_implication, ← map_inv₀]; exact hO _
    have h_j_bound_2 : ∀ w ∈ O, O.valuation (s * w) < 1 := by
      intro w hw
      rw [map_mul, mul_comm]
      calc _ ≤ 1 * O.valuation s := mul_le_mul_left ((hmem _).1 hw) _
        _ < 1 := by rw [one_mul]; exact hvs
    have hi : ∀ i, algebraMap ℂ L (p.coeff i) ∈ O := fun i => hO _
    set A := a3 + s * (a2 + s * (a1 + s * a0)) with hA
    set B := -a3 + s * (s * (a1 + s * (2 * a0))) with hB
    have h_exists_poly : O.valuation A = 1 := by
      rw [hA, O.valuation.map_add_eq_of_lt_left, h_projection]
      rw [h_projection]; refine h_j_bound_2 _ (add_mem (hi 2) (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (hi 0)))))
    have h_mu_prop_2 : O.valuation B = 1 := by
      rw [hB, O.valuation.map_add_eq_of_lt_left, O.valuation.map_neg, h_projection]
      rw [O.valuation.map_neg, h_projection]; refine h_j_bound_2 _ (mul_mem hti (add_mem (hi 1)
        (mul_mem hti (mul_mem h2 (hi 0)))))
    have h_poly_coeff_nonneg : A ≠ 0 := by intro h; rw [h, map_zero] at h_exists_poly; exact zero_ne_one h_exists_poly
    have hB0 : B ≠ 0 := by intro h; rw [h, map_zero] at h_mu_prop_2; exact zero_ne_one h_mu_prop_2
    have coeff_is_algebraic : A⁻¹ ∈ O := by rw [hmem, map_inv₀, h_exists_poly, inv_one]
    have hBi : B⁻¹ ∈ O := by rw [hmem, map_inv₀, h_mu_prop_2, inv_one]
    have h_z_in_analytic : z ^ 2 = t ^ 3 * A := by
      rw [h_z_pow_eq, exp_nilpotent_intertiner, hA, hs]; field_simp; ring
    have hQ : 2 * z ^ 2 - t * P' = t ^ 3 * B := by
      rw [h_z_pow_eq, exp_nilpotent_intertiner, hP', h_psi_bound, hB, hs]; field_simp; ring
    have hu : t * z⁻¹ ∈ O := by
      apply sqrt_in_valuation_subring
      have : (t * z⁻¹) ^ 2 = s * A⁻¹ := by
        rw [hs, mul_pow, inv_pow, h_z_in_analytic]; field_simp
      rw [this]; exact mul_mem hti coeff_is_algebraic
    refine ⟨2 * A * B⁻¹, mul_mem (mul_mem h2 (add_mem (hi 3) (mul_mem hti
      (add_mem (hi 2) (mul_mem hti (add_mem (hi 1) (mul_mem hti (hi 0)))))))) hBi,
      t * z⁻¹, hu, ?_⟩
    have hDz : KaehlerDifferential.D ℂ L z = ((2 * z)⁻¹ * P') • KaehlerDifferential.D ℂ L t := by
      rw [← smul_smul, ← hK, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_pow_le_pow_6 hz), one_smul]
    rw [Derivation.leibniz, Derivation.leibniz_inv, hDz, smul_smul, smul_smul, ← add_smul,
      smul_smul]
    congr 1
    have htP : t * P' = 2 * (t ^ 3 * A) - t ^ 3 * B := by rw [← hQ, h_z_in_analytic]; ring
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have h_lin_form_bound : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0
    have key : 2 * A * B⁻¹ * (z⁻¹ - t * P' * z⁻¹ ^ 3 / 2) = z⁻¹ := by
      linear_combination (-A * B⁻¹ * z⁻¹ ^ 3) * htP + (2 * A * B⁻¹ * z⁻¹ ^ 3 - z⁻¹ ^ 3) * h_z_in_analytic +
        (t ^ 3 * A * z⁻¹ ^ 3) * h_lin_form_bound + (1 - 2 * A * B⁻¹) * z⁻¹ * (z * z⁻¹ + 1) * hw
    linear_combination -key

theorem derivative_nonzero_under_condition {L : Type} [Field L] [Algebra ℂ L] {p : Polynomial ℂ} {t z : L}
    (hD : symmetry_extension p t z) : transcendental_degree_one_with_rational_algebraic ℂ L := by
  refine ⟨⟨t, hD.1, FiniteDimensional.of_finrank_pos (by rw [hD.2.2.2]; norm_num)⟩, fun x hx => ?_⟩
  have : FiniteDimensional ℂ ℂ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := ℂ⟮x⟯)).2
    (IntermediateField.AdjoinSimple.gen ℂ x)
  refine ⟨c, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℂ ℂ⟮x⟯ L, hc, IntermediateField.AdjoinSimple.algebraMap_gen]

theorem kaehler_derivative_nonzero_for_cubic {L : Type} [Field L] [Algebra ℂ L] (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (total_coeff_degree : p.natDegree = 3) (hD : symmetry_extension p t z) :
    z⁻¹ • KaehlerDifferential.D ℂ L t ∈ kaehler_differential_submodule_heights_valuations_kahler ℂ L ∧ z⁻¹ • KaehlerDifferential.D ℂ L t ≠ 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at total_coeff_degree
  have hz : z ≠ 0 := by
    rintro rfl
    apply hD.1
    exact ⟨p, hp0, by rw [← hD.2.2.1]; ring⟩
  have hK : (2 * z) • KaehlerDifferential.D ℂ L z =
      Polynomial.aeval t (Polynomial.derivative p) • KaehlerDifferential.D ℂ L t := by
    rw [← Derivation.map_aeval, ← hD.2.2.1, Derivation.leibniz_pow, mul_smul, two_smul,
      two_smul]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [kaehler_differential_submodule_heights_valuations_kahler, Submodule.mem_iInf]
    intro O
    rw [Submodule.mem_iInf]
    intro hO
    apply Submodule.subset_span
    obtain ⟨c, hc, u, hu, h⟩ := kaehler_differential_ratio_in_subring p t z hp total_coeff_degree hz hD.2.2.1 hK O hO
    exact ⟨c, hc, u, hu, h⟩
  · obtain ⟨E, hE⟩ := (derivation_kahler_differential_characterization (derivative_nonzero_under_condition hD) t hD.1).1
    intro h0
    have := congrArg E.liftKaehlerDifferential h0
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, hE, map_zero, smul_eq_mul,
      mul_one] at this
    exact hz (inv_eq_zero.mp this)

def val_integer_embedding (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem val_recovery_from_valuation (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) :
    γ = val_integer_embedding (-valuation_int_part γ) := by
  unfold log_cubed_bound at hl
  unfold valuation_int_part val_integer_embedding
  rw [dif_neg h0] at hl ⊢
  conv_lhs => rw [← WithZero.coe_unzero h0]
  congr 1
  rw [neg_neg, ← hl]
  simp

theorem val_embedding_order_preserving (k l : ℤ) : val_integer_embedding k ≤ val_integer_embedding l ↔ k ≤ l := by
  unfold val_integer_embedding
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem val_embedding_multiplicative (k l : ℤ) :
    val_integer_embedding k * val_integer_embedding l = val_integer_embedding (k + l) := by
  unfold val_integer_embedding
  rw [← WithZero.coe_mul, ← ofAdd_add]
  show ((Multiplicative.ofAdd (toLex ((0 : ℝ) + 0, k + l)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    _
  rw [zero_add]

theorem val_embedding_zero_is_one : val_integer_embedding 0 = 1 := rfl

theorem val_embedding_injective (k l : ℤ) (h : val_integer_embedding k = val_integer_embedding l) : k = l :=
  le_antisymm ((val_embedding_order_preserving k l).1 h.le) ((val_embedding_order_preserving l k).1 h.ge)

theorem total_degree_bound_valuations (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (Polynomial.aeval x f) < 1) (hg : 2 ≤ kaehler_differential_rank ℂ L) :
    2 * (Φ.totalDegree : ℤ) < ∑ v ∈ T, (valuation_int_part (v (Polynomial.aeval x f)) - 1) := by
  have hL := hP.field.1
  have hx := hP.field.2.1
  have hD0 := derivation_kahler_differential_characterization hL x hx
  obtain ⟨E, hE⟩ := hD0.1
  have hD := hD0.2 E hE
  have hg' : 2 ≤ finrank ℂ (kaehler_differential_submodule_heights_valuations_kahler ℂ L) := hg
  obtain ⟨omega_embed_inl_zero, h1⟩ : ∃ omega_embed_inl_zero : kaehler_differential_submodule_heights_valuations_kahler ℂ L, omega_embed_inl_zero ≠ 0 := by
    by_contra h
    push Not at h
    have := finrank_le_one (R := ℂ) (0 : kaehler_differential_submodule_heights_valuations_kahler ℂ L) (fun w => ⟨0, by simp [h w]⟩)
    omega
  obtain ⟨omega_embed_inr_inl_one, h2⟩ : ∃ omega_embed_inr_inl_one : kaehler_differential_submodule_heights_valuations_kahler ℂ L, ∀ c : ℂ, c • omega_embed_inl_zero ≠ omega_embed_inr_inl_one := by
    by_contra h
    push Not at h
    have := finrank_le_one omega_embed_inl_zero h
    omega
  set eval_alg_hom := E.liftKaehlerDifferential (omega_embed_inl_zero : Ω[L⁄ℂ]) with hφ1
  set alg_hom_def := E.liftKaehlerDifferential (omega_embed_inr_inl_one : Ω[L⁄ℂ]) with hφ2
  have e1 : (omega_embed_inl_zero : Ω[L⁄ℂ]) = eval_alg_hom • KaehlerDifferential.D ℂ L x := hD.1 omega_embed_inl_zero
  have e2 : (omega_embed_inr_inl_one : Ω[L⁄ℂ]) = alg_hom_def • KaehlerDifferential.D ℂ L x := hD.1 omega_embed_inr_inl_one
  have coeff_nonzero : eval_alg_hom ≠ 0 := by
    intro h
    apply h1
    ext1
    rw [e1, h, zero_smul]
    simp
  have h_nonzero_5 : alg_hom_def ≠ 0 := by
    intro h
    apply h2 0
    ext1
    rw [e2, h, zero_smul]
    simp
  set ψ := alg_hom_def / eval_alg_hom with hψ
  have psi_lt_bound : ψ ≠ 0 := div_ne_zero h_nonzero_5 coeff_nonzero
  have h_property_2 : eval_alg_hom * ψ = alg_hom_def := by
    rw [hψ]
    field_simp
  have h_compact_support : ∀ c : ℂ, algebraMap ℂ L c ≠ ψ := by
    intro c hc
    apply h2 c
    ext1
    rw [Submodule.coe_smul, e1, e2, ← h_property_2, ← hc, mul_comm, mul_smul, algebraMap_smul]
  have ht : Transcendental ℂ ψ⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hL.2 ψ (by simpa using halg.inv)
    exact h_compact_support c hc
  have hA := valuation_sum_equals_degree_valuation_classification_dedekind hL ψ⁻¹ ht 0
  have := hA.1
  obtain ⟨T', hT', hsum⟩ := hA.2
  have hpos : 0 < finrank ℂ⟮ψ⁻¹⟯ L := Module.finrank_pos
  have kernel_nonzero_3 : ∑ v ∈ T', (valuation_int_part (v (ψ⁻¹ - algebraMap ℂ L 0))).toNat ≠ 0 := by
    rw [hsum]
    omega
  obtain ⟨v0, v0_nonzero, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero_3
  obtain ⟨hN, hlt⟩ := (hT' v0).1 v0_nonzero
  rw [map_zero, sub_zero] at hlt
  have hG := valuation_sum_inequality n c f Φ x y hP E hE T hT eval_alg_hom coeff_nonzero {v0}
    (fun v => if v = v0 then 1 else 0) (by simpa using hN) (fun v boolean_component_weight => by simp at boolean_component_weight; simp [boolean_component_weight]) ?_
  · simp only [Finset.sum_singleton, ite_true] at hG
    omega
  intro v boolean_component_weight π hπ
  by_cases h_mul_self_sqrt : v = v0
  · subst h_mul_self_sqrt
    simp only [ite_true, zpow_one, map_mul]
    have implies_euclidean_plane : v alg_hom_def ≤ v (E π) := hD.2 _ omega_embed_inr_inl_one.2 v boolean_component_weight π hπ
    have e_pi_ne_zero : E π ≠ 0 := by
      intro h
      rw [h, map_zero] at implies_euclidean_plane
      exact h_nonzero_5 ((Valuation.zero_iff v).1 (le_antisymm implies_euclidean_plane zero_le))
    have h_trace_comp : π ≠ 0 := by
      intro h
      rw [h, map_zero] at hπ
      simp [valuation_int_part] at hπ
    have r : ∀ g : L, g ≠ 0 → v g = val_integer_embedding (-valuation_int_part (v g)) := fun g hg =>
      val_recovery_from_valuation _ ((Valuation.ne_zero_iff v).2 hg) (hN.1.1 g)
    have m1 : v eval_alg_hom * v ψ = v alg_hom_def := by rw [← map_mul, h_property_2]
    have implication_chain_2 : v ψ⁻¹ * v ψ = 1 := by rw [← map_mul, inv_mul_cancel₀ psi_lt_bound, map_one]
    rw [r eval_alg_hom coeff_nonzero, r ψ psi_lt_bound, r alg_hom_def h_nonzero_5, val_embedding_multiplicative] at m1
    rw [r ψ⁻¹ (inv_ne_zero psi_lt_bound), r ψ psi_lt_bound, val_embedding_multiplicative, ← val_embedding_zero_is_one] at implication_chain_2
    rw [r ψ⁻¹ (inv_ne_zero psi_lt_bound), ← val_embedding_zero_is_one, lt_iff_not_ge, val_embedding_order_preserving] at hlt
    rw [r alg_hom_def h_nonzero_5, r (E π) e_pi_ne_zero, val_embedding_order_preserving] at implies_euclidean_plane
    rw [r eval_alg_hom coeff_nonzero, r π h_trace_comp, r (E π) e_pi_ne_zero, hπ, val_embedding_multiplicative, val_embedding_order_preserving]
    have q_bracket_bound := val_embedding_injective _ _ m1
    have ev_negation_identity := val_embedding_injective _ _ implication_chain_2
    omega
  · simp only [h_mul_self_sqrt, ite_false, zpow_zero, one_mul]
    exact hD.2 _ omega_embed_inl_zero.2 v boolean_component_weight π hπ

theorem ratio_bound_fin7 (a : Fin 7) (ha : a ≠ 0) : 84 / index_divisor a < 84 := by
  revert ha; revert a; decide

theorem main_result_valuation_classification_dedekind (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (Polynomial.aeval x f) < 1) (p : Polynomial ℂ) (t z : L)
    (hp : Squarefree p) (total_coeff_degree : p.natDegree = 3) (hD : symmetry_extension p t z)
    (hW : ¬ valuation_divisibility_property_valuation_dichotomy_main ℂ (linear_2 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e) :
    valuation_classification_bound c f Φ x y T := by
  obtain ⟨hL, hx, -⟩ := hP.field
  obtain ⟨⟨E, hE⟩, h_delta_poly_bound⟩ := derivation_kahler_differential_characterization hL x hx
  obtain ⟨rep_zero_witness, norm_quotient_ge_one⟩ := h_delta_poly_bound E hE
  obtain ⟨hω, h_orthogonal_nilpotent⟩ := kaehler_derivative_nonzero_for_cubic p t z hp total_coeff_degree hD
  set ω := z⁻¹ • KaehlerDifferential.D ℂ L t with h_omega_def
  have hφ : E.liftKaehlerDifferential ω ≠ 0 := by
    intro h0
    apply h_orthogonal_nilpotent
    rw [rep_zero_witness ω, h0, zero_smul]
  have hG := valuation_sum_inequality n c f Φ x y hP E hE T hT (E.liftKaehlerDifferential ω) hφ ∅
    (fun _ => 0) (fun v boolean_component_weight => by simp at boolean_component_weight) (fun _ _ => rfl)
    (fun v boolean_component_weight π hπ => by simpa using norm_quotient_ge_one ω hω v boolean_component_weight π hπ)
  simp only [Finset.sum_empty, add_zero] at hG
  obtain ⟨T', hT', h_poly_ideal, -⟩ := valuation_sum_equals_degree_product n c f Φ x y hP
  have h_indep_family : T' = T := by
    ext v; rw [hT', hT]
  subst h_indep_family
  obtain ⟨v0, cons_le_sum_pairs, i, h1, reduction_coordinate_height_dichotomy⟩ := (valuation_set_transcendental_ratio n c f Φ x y hP T' hT).2.1 hW
  let a0 : Fin 7 := ⟨(valuation_int_part (v0 (linear_2 c 1 x y i))).toNat, by omega⟩
  have ha0 : a0 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [a0] at this; omega
  refine ⟨fun v => if v = v0 then (i, a0) else (0, 0), ?_, ?_⟩
  · intro v _
    by_cases boolean_component_weight : v = v0
    · right; subst boolean_component_weight; simp [a0]; omega
    · left; simp [boolean_component_weight]
  · have hle : ∀ v ∈ T', 84 / index_divisor (if v = v0 then (i, a0) else (0, 0)).2 ≤ 84 :=
      fun v _ => Nat.div_le_self 84 _
    have hlt : ∃ v ∈ T', 84 / index_divisor (if v = v0 then (i, a0) else (0, 0)).2 < 84 := by
      refine ⟨v0, cons_le_sum_pairs, ?_⟩
      have e : (if v0 = v0 then (i, a0) else ((0 : Fin 4), (0 : Fin 7))) = (i, a0) := by simp
      rw [e]
      exact ratio_bound_fin7 a0 ha0
    have hs := Finset.sum_lt_sum hle hlt
    have key : ∀ v ∈ T', ((84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (valuation_int_part (v (Polynomial.aeval x f)) - 1) := by
      intro v boolean_component_weight
      have h1 := h_poly_ideal v boolean_component_weight
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T', 84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        ((∑ v ∈ T', 84 : ℕ) : ℤ) + 84 * ∑ v ∈ T', (valuation_int_part (v (Polynomial.aeval x f)) - 1) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast; rfl
    have hs' : ((∑ v ∈ T', 84 / index_divisor (if v = v0 then (i, a0) else (0, 0)).2 : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 : ℕ) : ℤ) := by exact_mod_cast hs
    have goal : ((∑ v ∈ T', 84 / index_divisor (if v = v0 then (i, a0) else (0, 0)).2 +
        168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T', 84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [hz]; push_cast at hs' ⊢; linarith
    exact_mod_cast goal

def val_integer_embedding_neg (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem val_neg_embedding_valuation (k : ℤ) : valuation_int_part (val_integer_embedding_neg k) = k := by
  simp [val_integer_embedding_neg, valuation_int_part]

theorem val_neg_embedding_nonzero (k : ℤ) : val_integer_embedding_neg k ≠ 0 := by
  simp [val_integer_embedding_neg]

theorem val_neg_embedding_multiplicative (a b : ℤ) :
    val_integer_embedding_neg (a + b) = val_integer_embedding_neg a * val_integer_embedding_neg b := by
  simp only [val_integer_embedding_neg, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add]
  simp only [Prod.mk_add_mk, add_zero, neg_add_rev, add_comm]

theorem val_neg_embedding_zero_is_one : val_integer_embedding_neg 0 = 1 := by
  simp [val_integer_embedding_neg]; rfl

theorem neg_antitone_iff (a b : ℤ) : val_integer_embedding_neg a ≤ val_integer_embedding_neg b ↔ b ≤ a := by
  simp only [val_integer_embedding_neg, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨by trivial, by omega⟩

theorem gamma_eq_neg_of_log_zero (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) : γ = val_integer_embedding_neg (valuation_int_part γ) := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl ⊢
  simp only [val_integer_embedding_neg, neg_neg]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_ofAdd]
  apply ofLex.injective
  ext
  · simpa using hl
  · simp

theorem valuation_val_eq_neg_log_val {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {g : L} (hg : g ≠ 0) : v g = val_integer_embedding_neg (valuation_int_part (v g)) :=
  gamma_eq_neg_of_log_zero _ ((Valuation.ne_zero_iff v).mpr hg) (boolean_component_weight.1 g)

theorem log_val_mul_additive {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_int_part (v (g * h)) = valuation_int_part (v g) + valuation_int_part (v h) := by
  have h1 := valuation_val_eq_neg_log_val boolean_component_weight hg
  have h2 := valuation_val_eq_neg_log_val boolean_component_weight hh
  rw [map_mul]
  generalize valuation_int_part (v g) = A at h1 ⊢
  generalize valuation_int_part (v h) = B at h2 ⊢
  rw [h1, h2, ← val_neg_embedding_multiplicative, val_neg_embedding_valuation]

theorem valuation_le_iff_log_le_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ valuation_int_part (v h) ≤ valuation_int_part (v g) := by
  have h1 := valuation_val_eq_neg_log_val boolean_component_weight hg
  have h2 := valuation_val_eq_neg_log_val boolean_component_weight hh
  generalize valuation_int_part (v g) = A at h1 ⊢
  generalize valuation_int_part (v h) = B at h2 ⊢
  rw [h1, h2, neg_antitone_iff]

theorem log_one_eq_zero_valuation_classification_dedekind : valuation_int_part (1 : Γ) = 0 := by
  rw [← val_neg_embedding_zero_is_one, val_neg_embedding_valuation]

theorem valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_4 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {g : L} (hg : g ≠ 0) : v g ≤ 1 ↔ 0 ≤ valuation_int_part (v g) := by
  have := valuation_le_iff_log_le_valuation_classification_dedekind boolean_component_weight hg one_ne_zero
  rwa [map_one, log_one_eq_zero_valuation_classification_dedekind] at this

theorem valuation_eq_one_iff_log_zero_valuation_classification_dedekind_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {g : L} (hg : g ≠ 0) : v g = 1 ↔ valuation_int_part (v g) = 0 := by
  constructor
  · intro h; rw [h, log_one_eq_zero_valuation_classification_dedekind]
  · intro h; rw [valuation_val_eq_neg_log_val boolean_component_weight hg, h, val_neg_embedding_zero_is_one]

theorem valuation_algebraMap_eq_one_valuation_classification_dedekind_3 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [valuation_eq_one_iff_log_zero_valuation_classification_dedekind_3 boolean_component_weight (by
    intro h; apply hq; exact (algebraMap ℂ L).injective (by rw [h, map_zero]))]
  exact boolean_component_weight.2 q

theorem transcendental_aeval_ne_zero_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {t : L} (ht : Transcendental ℂ t)
    {g : Polynomial ℂ} (hg : g ≠ 0) : Polynomial.aeval t g ≠ 0 :=
  fun h => ht ⟨g, hg, h⟩

theorem valuation_smul_le_valuation_classification_dedekind {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) (q : ℂ) (u : L) : v (q • u) ≤ v u := by
  rw [Algebra.smul_def, map_mul]
  by_cases hq : q = 0
  · simp [hq]
  · rw [valuation_algebraMap_eq_one_valuation_classification_dedekind_3 boolean_component_weight hq, one_mul]

theorem valuation_aeval_le_one_of_le_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {t : L} (height_eq_one_when_in_ring : v t ≤ 1) (g : Polynomial ℂ) : v (Polynomial.aeval t g) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  refine (valuation_smul_le_valuation_classification_dedekind boolean_component_weight _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' height_eq_one_when_in_ring i

theorem valuation_aeval_le_pow_of_ge_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L} (height_eq_one_when_in_ring : 1 ≤ v t) (g : Polynomial ℂ) :
    v (Polynomial.aeval t g) ≤ v t ^ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  refine (valuation_smul_le_valuation_classification_dedekind boolean_component_weight _ _).trans ?_
  rw [map_pow]
  exact pow_le_pow_right₀ height_eq_one_when_in_ring (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem valuation_aeval_eq_pow_of_gt_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {t : L} (height_eq_one_when_in_ring : 1 < v t) {g : Polynomial ℂ} (hg : g ≠ 0) :
    v (Polynomial.aeval t g) = v t ^ g.natDegree := by
  have hlead : v (Polynomial.aeval t (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree))
      = v t ^ g.natDegree := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
      valuation_algebraMap_eq_one_valuation_classification_dedekind_3 boolean_component_weight (Polynomial.leadingCoeff_ne_zero.mpr hg), one_mul]
  have hlt : v (Polynomial.aeval t g.eraseLead) < v t ^ g.natDegree := by
    rcases g.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · exact (valuation_aeval_le_pow_of_ge_one boolean_component_weight height_eq_one_when_in_ring.le _).trans_lt (pow_lt_pow_right₀ height_eq_one_when_in_ring h)
    · rw [h, map_zero, map_zero]
      exact pow_pos (zero_lt_one.trans height_eq_one_when_in_ring) _
  conv_lhs => rw [← g.eraseLead_add_C_mul_X_pow]
  rw [map_add, v.map_add_eq_of_lt_right (hlead ▸ hlt), hlead]

theorem valuation_aeval_eq_one_of_not_dvd {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {t : L} (height_eq_one_when_in_ring : v t ≤ 1) {π g : Polynomial ℂ} (hπ : Irreducible π)
    (h_val_lt_one : v (Polynomial.aeval t π) < 1) (hg : ¬ π ∣ g) : v (Polynomial.aeval t g) = 1 := by
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hπ).mpr hg
  have h1 := congrArg (Polynomial.aeval t) huw
  simp only [map_add, map_mul, map_one] at h1
  refine le_antisymm (valuation_aeval_le_one_of_le_one boolean_component_weight height_eq_one_when_in_ring g) (not_lt.mp fun hlt => ?_)
  have hA : v (Polynomial.aeval t u * Polynomial.aeval t π) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t u) * v (Polynomial.aeval t π)
        ≤ 1 * v (Polynomial.aeval t π) :=
          mul_le_mul_of_nonneg_right (valuation_aeval_le_one_of_le_one boolean_component_weight height_eq_one_when_in_ring u) zero_le'
      _ = v (Polynomial.aeval t π) := one_mul _
      _ < 1 := h_val_lt_one
  have hB : v (Polynomial.aeval t w * Polynomial.aeval t g) < 1 := by
    rw [map_mul]
    calc v (Polynomial.aeval t w) * v (Polynomial.aeval t g)
        ≤ 1 * v (Polynomial.aeval t g) :=
          mul_le_mul_of_nonneg_right (valuation_aeval_le_one_of_le_one boolean_component_weight height_eq_one_when_in_ring w) zero_le'
      _ = v (Polynomial.aeval t g) := one_mul _
      _ < 1 := hlt
  have := v.map_add (Polynomial.aeval t u * Polynomial.aeval t π)
    (Polynomial.aeval t w * Polynomial.aeval t g)
  rw [h1, map_one] at this
  exact absurd (this.trans_lt (max_lt hA hB)) (lt_irrefl 1)

theorem valuation_dvd_iff_log_bound {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L} (pred_trace : Transcendental ℂ t) (height_eq_one_when_in_ring : v t ≤ 1) {π : Polynomial ℂ}
    (hπ : Irreducible π) (h_level_bound : valuation_int_part (v (Polynomial.aeval t π)) = 1) {g : Polynomial ℂ}
    (hg : g ≠ 0) (k : ℕ) : π ^ k ∣ g ↔ (k : ℤ) ≤ valuation_int_part (v (Polynomial.aeval t g)) := by
  have pi_ne_zero_2 : Polynomial.aeval t π ≠ 0 := transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace hπ.ne_zero
  have h_val_lt_one : v (Polynomial.aeval t π) < 1 := by
    refine lt_of_le_of_ne (valuation_aeval_le_one_of_le_one boolean_component_weight height_eq_one_when_in_ring π) fun h => ?_
    rw [valuation_eq_one_iff_log_zero_valuation_classification_dedekind_3 boolean_component_weight pi_ne_zero_2] at h
    omega
  induction k generalizing g with
  | zero =>
    simp only [pow_zero, one_dvd, Nat.cast_zero, true_iff]
    exact (valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_4 boolean_component_weight (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace hg)).mp (valuation_aeval_le_one_of_le_one boolean_component_weight height_eq_one_when_in_ring g)
  | succ k ih =>
    constructor
    · rintro ⟨q, rfl⟩
      have hq : π ^ k * q ≠ 0 := by
        intro h0; apply hg; rw [pow_succ, mul_assoc, mul_comm π, ← mul_assoc, h0, zero_mul]
      have e1 : π ^ (k + 1) * q = π * (π ^ k * q) := by ring
      rw [e1, map_mul, log_val_mul_additive boolean_component_weight pi_ne_zero_2 (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace hq), h_level_bound]
      have := (ih hq).mp (dvd_mul_right _ _)
      push_cast; omega
    · intro hk
      have h_forall_k_j : π ∣ g := by
        by_contra hn
        have := (valuation_eq_one_iff_log_zero_valuation_classification_dedekind_3 boolean_component_weight (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace hg)).mp (valuation_aeval_eq_one_of_not_dvd boolean_component_weight height_eq_one_when_in_ring hπ h_val_lt_one hn)
        omega
      obtain ⟨g1, rfl⟩ := h_forall_k_j
      have hg1 : g1 ≠ 0 := fun h0 => hg (by rw [h0, mul_zero])
      rw [map_mul, log_val_mul_additive boolean_component_weight pi_ne_zero_2 (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace hg1), h_level_bound] at hk
      have := (ih hg1).mpr (by push_cast at hk ⊢; omega)
      rw [pow_succ, mul_comm (π ^ k) π]
      exact mul_dvd_mul_left π this


theorem field_elem_pow_eq_mul (k : ℤ) (n : ℕ) : val_integer_embedding_neg k ^ n = val_integer_embedding_neg (n * k) := by
  induction n with
  | zero => simp [val_neg_embedding_zero_is_one]
  | succ n ih => rw [pow_succ, ih, ← val_neg_embedding_multiplicative]; push_cast; ring_nf

theorem valuation_aeval_degree_formula {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (boolean_component_weight : theory_with_continuous_lub ℂ v) {t : L} (height_eq_one_when_in_ring : 1 < v t) (specialized_chart_implication : valuation_int_part (v t) = -1) {g : Polynomial ℂ}
    (hg : g ≠ 0) : valuation_int_part (v (Polynomial.aeval t g)) = -(g.natDegree : ℤ) := by
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at height_eq_one_when_in_ring
    exact not_lt.mpr zero_le' height_eq_one_when_in_ring
  rw [valuation_aeval_eq_pow_of_gt_one boolean_component_weight height_eq_one_when_in_ring hg, valuation_val_eq_neg_log_val boolean_component_weight height_of_finite_family_nonneg, specialized_chart_implication, field_elem_pow_eq_mul, val_neg_embedding_valuation]
  ring

theorem transcendental_of_generated_top {L : Type} [Field L] [Algebra ℂ L] {t x : L} (hx : Transcendental ℂ x)
    (ht : ℂ⟮t⟯ = ⊤) : Transcendental ℂ t := by
  intro halg
  have h1 := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  exact hx (IntermediateField.isAlgebraic_iff.mp (h1.isAlgebraic ⟨x, hxm⟩))

theorem valuation_lt_one_iff_int_part_ge_one {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    {g : L} (hg : g ≠ 0) : v g < 1 ↔ 1 ≤ valuation_int_part (v g) := by
  have h := valuation_le_iff_log_le_valuation_classification_dedekind boolean_component_weight one_ne_zero hg
  rw [map_one, log_one_eq_zero_valuation_classification_dedekind] at h
  constructor
  · intro hlt
    have := mt h.mpr (not_le.mpr hlt)
    omega
  · intro h1
    exact not_le.mp fun hle => by have := h.mp hle; omega


theorem derivation_nonzero_on_generator {L : Type} [Field L] [Algebra ℂ L] {t x : L} (ht : ℂ⟮t⟯ = ⊤)
    (E : Derivation ℂ L L) (hE : E x = 1) : E t ≠ 0 := by
  intro h0
  have hx : x ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ x).mp hx
  have hz : ∀ p : Polynomial ℂ, E (Polynomial.aeval t p) = 0 := by
    intro p; rw [Derivation.map_aeval, h0, smul_zero]
  have h1 : E x = 0 := by rw [hrs, Derivation.leibniz_div, hz, hz]; simp
  rw [hE] at h1
  exact one_ne_zero h1


theorem four_elements_common_factor {L : Type} [Field L] [Algebra ℂ L] {t : L} (pred_trace : Transcendental ℂ t)
    (ht : ℂ⟮t⟯ = ⊤) (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) :
    ∃ (U : Fin 4 → Polynomial ℂ) (h : L), h ≠ 0 ∧ (∀ i, ℓ i = h * Polynomial.aeval t (U i)) ∧
      ∀ π : Polynomial ℂ, Irreducible π → ∃ i, ¬ π ∣ U i := by
  classical
  have hmem : ∀ i, ∃ r s : Polynomial ℂ,
      ℓ i = Polynomial.aeval t r / Polynomial.aeval t s := by
    intro i
    have : ℓ i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff ℂ (ℓ i)).mp this
  choose P Q hPQ using hmem
  have hQ : ∀ i, Polynomial.aeval t (Q i) ≠ 0 := by
    intro i h0
    apply hℓ i
    rw [hPQ i, h0, div_zero]
  set D : Polynomial ℂ := ∏ j, Q j with hD
  have h_diff_det : Polynomial.aeval t D ≠ 0 := by
    rw [hD, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
  set U' : Fin 4 → Polynomial ℂ := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j with hU'
  have h_l_eval_eq : ∀ i, ℓ i * Polynomial.aeval t D = Polynomial.aeval t (U' i) := by
    intro i
    rw [hD, hU', map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun j => Polynomial.aeval t (Q j)) (Finset.mem_univ i), hPQ i]
    field_simp [hQ i]
  obtain ⟨U, hUg, extension_defect⟩ := Finset.extract_gcd U' Finset.univ_nonempty
  set g := Finset.univ.gcd U' with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := (Finset.gcd_eq_zero_iff.mp h0) 0 (Finset.mem_univ 0)
    have h2 := h_l_eval_eq 0
    rw [this, map_zero] at h2
    exact mul_ne_zero (hℓ 0) h_diff_det h2
  have hgt : Polynomial.aeval t g ≠ 0 := transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace hg0
  refine ⟨U, Polynomial.aeval t g / Polynomial.aeval t D, div_ne_zero hgt h_diff_det, ?_, ?_⟩
  · intro i
    have h2 := h_l_eval_eq i
    rw [hUg i (Finset.mem_univ i), map_mul] at h2
    field_simp
    rw [h2]
  · intro π hπ
    by_contra cubic_diophantine_bound_for_helper_fn
    push_neg at cubic_diophantine_bound_for_helper_fn
    have : π ∣ Finset.univ.gcd U := Finset.dvd_gcd fun i _ => cubic_diophantine_bound_for_helper_fn i
    rw [extension_defect] at this
    exact hπ.not_isUnit (isUnit_of_dvd_one this)


theorem valuation_shift_by_minimum_integer_part {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (boolean_component_weight : theory_with_continuous_lub ℂ v)
    (ℓ : Fin 4 → L) (hℓ : ∀ i, ℓ i ≠ 0) (μ : ℤ) (hμ : ∃ j, valuation_int_part (v (ℓ j)) = μ)
    (hle : ∀ j, μ ≤ valuation_int_part (v (ℓ j))) (i : Fin 4) : to_fin_conversion v ℓ i = valuation_int_part (v (ℓ i)) - μ := by
  obtain ⟨j, hj⟩ := hμ
  have hsup : norm_sup v ℓ = v (ℓ j) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k _
      rw [valuation_le_iff_log_le_valuation_classification_dedekind boolean_component_weight (hℓ k) (hℓ j), hj]
      exact hle k
    · exact Finset.le_sup (f := fun k => v (ℓ k)) (Finset.mem_univ j)
  show valuation_int_part (v (ℓ i)) - valuation_int_part (norm_sup v ℓ) = valuation_int_part (v (ℓ i)) - μ
  rw [hsup, hj]

theorem min_of_four_integers_in_range (o : Fin 4 → ℤ) : ∃ a : ℕ, 1 ≤ a ∧ a ≤ 7 ∧ (a ≤ 6 → ∃ i, o i = a) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → (a : ℤ) ≤ o i := by
  by_cases h : ∃ i, 1 ≤ o i ∧ o i ≤ 6
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image
      (Finset.univ.filter fun i => 1 ≤ o i ∧ o i ≤ 6) o ⟨i, by simp [hi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj exists_orthogonal_nilpotent_element
    refine ⟨(o j).toNat, by omega, by omega, fun _ => ⟨j, by omega⟩, fun k from_membership h_k_pow_six_le => ?_⟩
    have := exists_orthogonal_nilpotent_element k ⟨from_membership, h_k_pow_six_le⟩
    omega
  · push_neg at h
    refine ⟨7, by omega, le_refl _, fun h7 => by omega, fun i hi1 h_index_bound_2 => ?_⟩
    have := h i hi1
    omega

theorem pair_witness_min_valuation (o : Fin 4 → ℤ) : ∃ p : Fin 4 × Fin 7, (p.2 = 0 ∨ o p.1 = p.2) ∧
    ∀ i, 1 ≤ o i → o i ≤ 6 → p.2 ≠ 0 ∧ (p.2 : ℤ) ≤ o i := by
  obtain ⟨a, imaginary_part_inequality, a_le_seven, hex, hle⟩ := min_of_four_integers_in_range o
  by_cases reduction_coordinate_height_dichotomy : a ≤ 6
  · obtain ⟨i, hi⟩ := hex reduction_coordinate_height_dichotomy
    refine ⟨(i, ⟨a, by omega⟩), Or.inr (by simpa using hi), fun k from_membership h_k_pow_six_le => ⟨?_, ?_⟩⟩
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    · simpa using hle k from_membership h_k_pow_six_le
  · refine ⟨(0, 0), Or.inl rfl, fun k from_membership h_k_pow_six_le => ?_⟩
    have := hle k from_membership h_k_pow_six_le
    omega

theorem arithmetic_bound_fin7_nonzero_le (a b : Fin 7) (ha : a ≠ 0) (hab : a ≤ b) :
    10 * (7 - ((b : ℕ) : ℤ)) + 12 ≤ 84 - ((84 / index_divisor a : ℕ) : ℤ) := by
  revert a b; decide


theorem irreducible_complex_degree_one {π : Polynomial ℂ} (hπ : Irreducible π) : π.natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible ℂ hπ)

theorem valuation_exists_at_point_trivial_on_complex {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) {t : L}
    (pred_trace : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) (a : ℂ) :
    ∃ v : Valuation L Γ, valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v t ≤ 1 ∧ v (t - algebraMap ℂ L a) < 1 ∧
      valuation_int_part (v (t - algebraMap ℂ L a)) = 1 := by
  obtain ⟨-, T, hT, hsum⟩ := valuation_sum_equals_degree_valuation_classification_dedekind hL t pred_trace a
  have hfr : Module.finrank ℂ⟮t⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht
  rw [hfr] at hsum
  have ha0 : t - algebraMap ℂ L a ≠ 0 := fun h0 =>
    pred_trace ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by simp [h0]⟩
  obtain ⟨v, boolean_component_weight⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  obtain ⟨h_weight_cond_3, valuation_lt_one_iff_2⟩ := (hT v).mp boolean_component_weight
  have h_val_ge_one : 1 ≤ valuation_int_part (v (t - algebraMap ℂ L a)) := (valuation_lt_one_iff_int_part_ge_one h_weight_cond_3.1 ha0).mp valuation_lt_one_iff_2
  have hle : (valuation_int_part (v (t - algebraMap ℂ L a))).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (valuation_int_part (v (t - algebraMap ℂ L a))).toNat)
      (fun _ _ => Nat.zero_le _) boolean_component_weight
  have height_eq_one_when_in_ring : v t ≤ 1 := by
    have e : t = (t - algebraMap ℂ L a) + algebraMap ℂ L a := by ring
    rw [e]
    refine v.map_add_le valuation_lt_one_iff_2.le ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [valuation_algebraMap_eq_one_valuation_classification_dedekind_3 h_weight_cond_3.1 ha]
  exact ⟨v, h_weight_cond_3, height_eq_one_when_in_ring, valuation_lt_one_iff_2, by omega⟩

theorem valuation_exists_at_irreducible_root_trivial_on_complex {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) {t : L}
    (pred_trace : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) {π : Polynomial ℂ} (hπ : Irreducible π) :
    ∃ v : Valuation L Γ, valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v t ≤ 1 ∧ v (Polynomial.aeval t π) < 1 ∧
      valuation_int_part (v (Polynomial.aeval t π)) = 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root π (Polynomial.degree_pos_of_irreducible hπ).ne'
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have q_le_u : IsUnit q := (hπ.isUnit_or_isUnit hq).resolve_left (Polynomial.not_isUnit_X_sub_C a)
  obtain ⟨u, hu, u_is_unit⟩ := Polynomial.isUnit_iff.mp q_le_u
  obtain ⟨v, h_weight_cond_3, height_eq_one_when_in_ring, hlt, specialized_chart_implication⟩ := valuation_exists_at_point_trivial_on_complex hL pred_trace ht a
  have hu0 : u ≠ 0 := hu.ne_zero
  have complex_sign_to_zmod2 : v (Polynomial.aeval t π) = v (t - algebraMap ℂ L a) := by
    rw [hq, ← u_is_unit, map_mul, Polynomial.aeval_C, map_mul, valuation_algebraMap_eq_one_valuation_classification_dedekind_3 h_weight_cond_3.1 hu0, mul_one]
    simp
  exact ⟨v, h_weight_cond_3, height_eq_one_when_in_ring, complex_sign_to_zmod2 ▸ hlt, complex_sign_to_zmod2 ▸ specialized_chart_implication⟩

theorem unique_valuation_gt_one_at_transcendental {L : Type} [Field L] [Algebra ℂ L] (hL : transcendental_degree_one_with_rational_algebraic ℂ L) {t : L}
    (pred_trace : Transcendental ℂ t) (ht : ℂ⟮t⟯ = ⊤) :
    ∃ w : Valuation L Γ, valuation_trivial_on_complex_valuation_classification_dedekind_2 w ∧ 1 < w t ∧ valuation_int_part (w t) = -1 ∧
      ∀ v : Valuation L Γ, valuation_trivial_on_complex_valuation_classification_dedekind_2 v → 1 < v t → v = w := by
  have h_trace_eq_rank : Transcendental ℂ t⁻¹ := fun h => pred_trace (IsAlgebraic.inv_iff.mp h)
  obtain ⟨-, T, hT, hsum⟩ := valuation_sum_equals_degree_valuation_classification_dedekind hL t⁻¹ h_trace_eq_rank 0
  have ht' : ℂ⟮t⁻¹⟯ = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have hfr : Module.finrank ℂ⟮t⁻¹⟯ L = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr ht'
  rw [hfr] at hsum
  simp only [map_zero, sub_zero] at hT hsum
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    exact pred_trace (isAlgebraic_zero)
  have hti : t⁻¹ ≠ 0 := inv_ne_zero height_of_finite_family_nonneg
  have log_height_bound : ∀ v ∈ T, 1 ≤ (valuation_int_part (v t⁻¹)).toNat := by
    intro v boolean_component_weight
    obtain ⟨h_weight_cond_3, valuation_lt_one_iff_2⟩ := (hT v).mp boolean_component_weight
    have h1 := (valuation_lt_one_iff_int_part_ge_one h_weight_cond_3.1 hti).mp valuation_lt_one_iff_2
    omega
  obtain ⟨w, hw⟩ : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hsum
  have huniq : ∀ v ∈ T, v = w := by
    intro v boolean_component_weight
    by_contra kernel_nonzero_3
    have hsub : ({v, w} : Finset (Valuation L Γ)) ⊆ T := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact boolean_component_weight
      · exact hw
    have := Finset.sum_le_sum_of_subset (f := fun v => (valuation_int_part (v t⁻¹)).toNat) hsub
    rw [Finset.sum_pair kernel_nonzero_3, hsum] at this
    have := log_height_bound v boolean_component_weight
    have := log_height_bound w hw
    omega
  have h_bound_33 : (valuation_int_part (w t⁻¹)).toNat ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun v => (valuation_int_part (v t⁻¹)).toNat) (fun _ _ => Nat.zero_le _) hw
  obtain ⟨h_eval_eq_one, h_w_lt_ceil_add_one⟩ := (hT w).mp hw
  have valuation_eq_one_2 : valuation_int_part (w t⁻¹) = 1 := by
    have := (valuation_lt_one_iff_int_part_ge_one h_eval_eq_one.1 hti).mp h_w_lt_ceil_add_one
    omega
  have h_val_int_part_2 : ∀ v : Valuation L Γ, theory_with_continuous_lub ℂ v → valuation_int_part (v t) = -valuation_int_part (v t⁻¹) := by
    intro v boolean_component_weight
    have := log_val_mul_additive boolean_component_weight height_of_finite_family_nonneg hti
    rw [mul_inv_cancel₀ height_of_finite_family_nonneg, map_one, log_one_eq_zero_valuation_classification_dedekind] at this
    omega
  have hwt : valuation_int_part (w t) = -1 := by rw [h_val_int_part_2 w h_eval_eq_one.1, valuation_eq_one_2]
  refine ⟨w, h_eval_eq_one, ?_, hwt, ?_⟩
  · have := (valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_4 h_eval_eq_one.1 height_of_finite_family_nonneg).not.mpr (by omega)
    exact not_le.mp this
  · intro v h_weight_cond_3 hvt
    apply huniq v
    rw [hT v]
    refine ⟨h_weight_cond_3, ?_⟩
    rw [valuation_lt_one_iff_int_part_ge_one h_weight_cond_3.1 hti]
    have : ¬ 0 ≤ valuation_int_part (v t) := fun h => absurd ((valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_4 h_weight_cond_3.1 height_of_finite_family_nonneg).mpr h) (not_le.mpr hvt)
    have := h_val_int_part_2 v h_weight_cond_3.1
    omega

theorem main_valuation_classification_bound (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) (Φ : MvPolynomial (Fin 2) ℂ)
    {L : Type} [Field L] [Algebra ℂ L] (x y : L) (hP : CoveringStructure n c f Φ L x y) (T : Finset (Valuation L Γ))
    (hT : ∀ v, v ∈ T ↔ valuation_trivial_on_complex_valuation_classification_dedekind_2 v ∧ v (Polynomial.aeval x f) < 1) (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (h_hypothesis : polynomial_degree_sum_bound ℂ) :
    valuation_classification_bound c f Φ x y T := by
  classical
  have hL : transcendental_degree_one_with_rational_algebraic ℂ L := hP.field.1
  have pred_trace : Transcendental ℂ t := transcendental_of_generated_top hP.field.2.1 ht
  obtain ⟨w, h_eval_eq_one, hw1, h_gt_one, hwu⟩ := unique_valuation_gt_one_at_transcendental hL pred_trace ht
  obtain ⟨E, h_poly_comb_prop⟩ := (derivation_kahler_differential_characterization hL x hP.field.2.1).1
  obtain ⟨h_first, nonneg_l, height_bound_4⟩ := hP.field.2.2.2.2
  obtain ⟨U, h, height_bound_with_discriminant_height_and_lattice_definitions, hU, hcop⟩ := four_elements_common_factor pred_trace ht (linear_2 c 1 x y) nonneg_l
  have h_bound_26 : ∀ i, U i ≠ 0 := fun i h0 => nonneg_l i (by rw [hU i, h0, map_zero, mul_zero])
  have h_sum_eq : ∑ i, U i = 0 := by
    by_contra kernel_nonzero_3
    apply transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace kernel_nonzero_3
    have h2 : h * Polynomial.aeval t (∑ i, U i) = 0 := by
      rw [map_sum, Finset.mul_sum, ← h_first]
      exact Finset.sum_congr rfl fun i _ => (hU i).symm
    exact (mul_eq_zero.mp h2).resolve_left height_bound_with_discriminant_height_and_lattice_definitions
  have u_le_u_sq : ∀ i j, i ≠ j → U i + U j ≠ 0 := by
    intro i j hij h0
    apply height_bound_4 i j hij
    rw [hU i, hU j, ← mul_add, ← map_add, h0, map_zero, mul_zero]
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => (U i).natDegree)
  set generator_difference := Finset.univ.sup (fun i => (U i).natDegree) with iterated_deriv_eq
  have h_moller_cond : ∀ i, (U i).natDegree ≤ generator_difference := fun i =>
    Finset.le_sup (f := fun i => (U i).natDegree) (Finset.mem_univ i)
  have finrank_pos_2 : 0 < generator_difference := by
    rcases Nat.eq_zero_or_pos generator_difference with h0 | h0
    · exfalso
      obtain ⟨-, -, i, j, hij⟩ := valuation_set_transcendental_ratio n c f Φ x y hP T hT
      have hc : ∀ k, linear_2 c 1 x y k = h * algebraMap ℂ L ((U k).coeff 0) := by
        intro k
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (show (U k).natDegree = 0 by have := h_moller_cond k; omega)
        rw [hU k, hc, Polynomial.aeval_C, Polynomial.coeff_C_zero]
      apply hij
      rw [hc i, hc j, mul_div_mul_left _ _ height_bound_with_discriminant_height_and_lattice_definitions, ← map_div₀]
      exact isAlgebraic_algebraMap _
    · exact h0
  have hfin := fun (π : Polynomial ℂ) (hπ : Irreducible π) => valuation_exists_at_irreducible_root_trivial_on_complex hL pred_trace ht hπ
  choose! vp vp_witness h_lt_one_2 vp_exists vp_choice_witness using hfin
  have hA := fun π : Polynomial ℂ =>
    min_of_four_integers_in_range (fun i => valuation_int_part (vp π (Polynomial.aeval t (U i))))
  choose coefficient_with_base coeff_from_base h_coefficient h_coefficient_bound_2 coeff_prop using hA
  obtain ⟨aI, ai_exists, h_obtained_4, fourth_component, last_component⟩ :=
    min_of_four_integers_in_range (fun i => (generator_difference : ℤ) - (U i).natDegree)
  set Fs := (UniqueFactorizationMonoid.normalizedFactors (∏ i, U i)).toFinset with hFs
  have h_c_times_e_ne_zero : ∏ i, U i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h_bound_26 i
  have h_irreducible_ef : ∀ π ∈ Fs, Irreducible π := fun π hπ =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor π (Multiset.mem_toFinset.mp hπ)
  have h_all_monic : ∀ π ∈ Fs, π.Monic := by
    intro π hπ
    have := UniqueFactorizationMonoid.normalize_normalized_factor π (Multiset.mem_toFinset.mp hπ)
    rw [← this]; exact Polynomial.monic_normalize (h_irreducible_ef π hπ).ne_zero
  set m := ∏ π ∈ Fs, π ^ (7 - coefficient_with_base π) with hm
  set r := 7 - aI with hr
  have total_coeff_degree : ∀ i, (U i).natDegree = generator_difference ∨
      ((U i).natDegree < generator_difference ∧ (U i).natDegree + 7 ≤ generator_difference + r) := by
    intro i
    rcases (h_moller_cond i).eq_or_lt with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      by_cases reduction_coordinate_height_dichotomy : generator_difference - (U i).natDegree ≤ 6
      · have := last_component i (by omega) (by omega)
        omega
      · omega
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun π hπ => pow_ne_zero _ (h_irreducible_ef π hπ).ne_zero
  have log_height_division_bound : ∀ i π', Irreducible π' → π' ∣ U i → π' ^ 7 ∣ U i * m := by
    intro i π' hπ' h_forall_k_j
    obtain ⟨π, h_pi_in_stabilizer, associated_of_dvd_2⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      h_c_times_e_ne_zero hπ' (h_forall_k_j.trans (Finset.dvd_prod_of_mem U (Finset.mem_univ i)))
    have h_pi_base_change : π ∈ Fs := Multiset.mem_toFinset.mpr h_pi_in_stabilizer
    have hirr := h_irreducible_ef π h_pi_base_change
    refine (pow_dvd_pow_of_dvd associated_of_dvd_2.dvd 7).trans ?_
    have hmul := valuation_dvd_iff_log_bound (vp_witness π hirr).1 pred_trace (h_lt_one_2 π hirr) hirr (vp_choice_witness π hirr) (h_bound_26 i)
    have from_membership : (1 : ℤ) ≤ valuation_int_part (vp π (Polynomial.aeval t (U i))) := by
      have := (hmul 1).mp (by rw [pow_one]; exact associated_of_dvd_2.symm.dvd.trans h_forall_k_j)
      exact_mod_cast this
    by_cases h7 : (7 : ℤ) ≤ valuation_int_part (vp π (Polynomial.aeval t (U i)))
    · exact Dvd.dvd.mul_right ((hmul 7).mpr (by exact_mod_cast h7)) _
    · have hale := coeff_prop π i from_membership (by omega)
      obtain ⟨k, hk⟩ : ∃ k : ℕ, valuation_int_part (vp π (Polynomial.aeval t (U i))) = k :=
        ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
      have h1 : π ^ k ∣ U i := (hmul k).mpr (by omega)
      have h2 : π ^ (7 - coefficient_with_base π) ∣ m := Finset.dvd_prod_of_mem (fun π => π ^ (7 - coefficient_with_base π)) h_pi_base_change
      calc π ^ 7 ∣ π ^ (k + (7 - coefficient_with_base π)) := pow_dvd_pow _ (by omega)
        _ = π ^ k * π ^ (7 - coefficient_with_base π) := pow_add _ _ _
        _ ∣ U i * m := mul_dvd_mul h1 h2
  have one_minus_s_sq := h_hypothesis U m generator_difference r h_sum_eq h_bound_26 u_le_u_sq hcop finrank_pos_2 ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm⟩ total_coeff_degree hm0 log_height_division_bound
  have hdm : m.natDegree = ∑ π ∈ Fs, (7 - coefficient_with_base π) * π.natDegree := by
    rw [hm, Polynomial.natDegree_prod_of_monic _ _ (fun π hπ => (h_all_monic π hπ).pow _)]
    exact Finset.sum_congr rfl fun π _ => Polynomial.natDegree_pow _ _
  have jacobian_nondegenerate := derivation_nonzero_on_generator ht E h_poly_comb_prop
  have height_of_finite_family_nonneg : t ≠ 0 := fun h0 => pred_trace (h0 ▸ isAlgebraic_zero)
  have hG := valuation_sum_inequality n c f Φ x y hP E h_poly_comb_prop T hT (E t) jacobian_nondegenerate {w}
    (fun v => if v = w then -2 else 0)
    (by intro v boolean_component_weight; rw [Finset.mem_singleton] at boolean_component_weight; rw [boolean_component_weight]; exact h_eval_eq_one)
    (by intro v boolean_component_weight; rw [Finset.mem_singleton] at boolean_component_weight; simp [boolean_component_weight]) (by
      intro v boolean_component_weight π hπ
      by_cases hvw : v = w
      · rw [if_pos hvw]
        subst hvw
        have hinv : v t⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1
        have hC' := derivation_valuation_bound_valuation_classification_dedekind_2 hL v boolean_component_weight π hπ E t⁻¹ hinv.le
        have h_valuation_eq_one_3 : valuation_int_part (v t⁻¹) = 1 := by
          have := log_val_mul_additive boolean_component_weight.1 height_of_finite_family_nonneg (inv_ne_zero height_of_finite_family_nonneg)
          rw [mul_inv_cancel₀ height_of_finite_family_nonneg, map_one, log_one_eq_zero_valuation_classification_dedekind] at this
          omega
        have pi_ne_zero_2 : π ≠ 0 := by
          rintro rfl
          rw [map_zero] at hπ
          simp [valuation_int_part] at hπ
        have pi_t_ne_zero : v π = v t⁻¹ := by
          rw [valuation_val_eq_neg_log_val boolean_component_weight.1 pi_ne_zero_2, valuation_val_eq_neg_log_val boolean_component_weight.1 (inv_ne_zero height_of_finite_family_nonneg), hπ, h_valuation_eq_one_3]
        have blocks_eq : t ^ 2 * t⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ height_of_finite_family_nonneg, one_pow]
        have key : E t = -(t ^ 2) * E t⁻¹ := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          linear_combination (-(E t)) * blocks_eq
        have hz : (v t)⁻¹ ^ (-2 : ℤ) = v t ^ 2 := by
          rw [inv_zpow', neg_neg]; exact zpow_ofNat _ 2
        rw [key, map_mul, Valuation.map_neg, map_pow, map_mul, map_zpow₀, pi_t_ne_zero, map_inv₀ v t, hz]
        exact mul_le_mul_right hC' _
      · simp only [if_neg hvw, zpow_zero, one_mul]
        exact derivation_valuation_bound_valuation_classification_dedekind_2 hL v boolean_component_weight π hπ E t (by
          by_contra h1; push_neg at h1; exact hvw (hwu v boolean_component_weight h1)))
  rw [Finset.sum_singleton, if_pos rfl] at hG
  obtain ⟨T', hT', ht'_property, -⟩ := valuation_sum_equals_degree_product n c f Φ x y hP
  have h_equivariant_perm : ∀ v ∈ T, 1 ≤ valuation_int_part (v (Polynomial.aeval x f)) := fun v boolean_component_weight =>
    ht'_property v ((hT' v).mpr ((hT v).mp boolean_component_weight))
  have hH := (valuation_set_transcendental_ratio n c f Φ x y hP T hT).1
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := fun v : Valuation L Γ => pair_witness_min_valuation (fun i => valuation_int_part (v (linear_2 c 1 x y i)))
  choose cl obtain_result_2 h_final_bound using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have hspec : ∀ π ∈ Fs, coefficient_with_base π ≤ 6 →
      vp π ∈ T ∧ (cl (vp π)).2 ≠ 0 ∧ ((cl (vp π)).2 : ℕ) ≤ coefficient_with_base π := by
    intro π hπ reduction_coordinate_height_dichotomy
    have hirr := h_irreducible_ef π hπ
    have boolean_component_weight := (vp_witness π hirr).1
    obtain ⟨i, hi⟩ := h_coefficient_bound_2 π reduction_coordinate_height_dichotomy
    have h_sum_le_l : ∀ j, valuation_int_part (vp π (linear_2 c 1 x y j)) =
        valuation_int_part (vp π h) + valuation_int_part (vp π (Polynomial.aeval t (U j))) := by
      intro j; rw [hU j, log_val_mul_additive boolean_component_weight height_bound_with_discriminant_height_and_lattice_definitions (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace (h_bound_26 j))]
    have hnn : ∀ j, 0 ≤ valuation_int_part (vp π (Polynomial.aeval t (U j))) := fun j =>
      (valuation_le_one_iff_log_nonneg_valuation_classification_dedekind_4 boolean_component_weight (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace (h_bound_26 j))).mp (valuation_aeval_le_one_of_le_one boolean_component_weight (h_lt_one_2 π hirr) _)
    obtain ⟨ring_int_embedding, hj0⟩ := hcop π hirr
    have hz : valuation_int_part (vp π (Polynomial.aeval t (U ring_int_embedding))) = 0 :=
      (valuation_eq_one_iff_log_zero_valuation_classification_dedekind_3 boolean_component_weight (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace (h_bound_26 ring_int_embedding))).mp
        (valuation_aeval_eq_one_of_not_dvd boolean_component_weight (h_lt_one_2 π hirr) hirr (vp_exists π hirr) hj0)
    have add_order_eq_n := valuation_shift_by_minimum_integer_part boolean_component_weight (linear_2 c 1 x y) nonneg_l (valuation_int_part (vp π h))
      ⟨ring_int_embedding, by rw [h_sum_le_l, hz, add_zero]⟩ (fun j => by rw [h_sum_le_l]; linarith [hnn j]) i
    have hrel : to_fin_conversion (vp π) (linear_2 c 1 x y) i = coefficient_with_base π := by rw [add_order_eq_n, h_sum_le_l, hi]; ring
    obtain ⟨h_intro_28, hab⟩ := hH (vp π) (vp_witness π hirr) i (by rw [hrel]; exact_mod_cast coeff_from_base π)
    have habs : valuation_int_part (vp π (linear_2 c 1 x y i)) = coefficient_with_base π := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_final_bound (vp π) i (by rw [habs]; exact_mod_cast coeff_from_base π)
      (by rw [habs]; exact_mod_cast reduction_coordinate_height_dichotomy)
    exact ⟨h_intro_28, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have h_bound_when_small : aI ≤ 6 → w ∈ T ∧ (cl w).2 ≠ 0 ∧ ((cl w).2 : ℕ) ≤ aI := by
    intro reduction_coordinate_height_dichotomy
    obtain ⟨i, hi⟩ := fourth_component reduction_coordinate_height_dichotomy
    have h_sum_le_l : ∀ j, valuation_int_part (w (linear_2 c 1 x y j)) = valuation_int_part (w h) - (U j).natDegree := by
      intro j
      rw [hU j, log_val_mul_additive h_eval_eq_one.1 height_bound_with_discriminant_height_and_lattice_definitions (transcendental_aeval_ne_zero_valuation_classification_dedekind pred_trace (h_bound_26 j)),
        valuation_aeval_degree_formula h_eval_eq_one.1 hw1 h_gt_one (h_bound_26 j)]
      ring
    have add_order_eq_n := valuation_shift_by_minimum_integer_part h_eval_eq_one.1 (linear_2 c 1 x y) nonneg_l (valuation_int_part (w h) - generator_difference)
      ⟨i0, by rw [h_sum_le_l, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]⟩ (fun j => by rw [h_sum_le_l]; have := h_moller_cond j; omega) i
    have hrel : to_fin_conversion w (linear_2 c 1 x y) i = aI := by rw [add_order_eq_n, h_sum_le_l]; omega
    obtain ⟨h_intro_28, hab⟩ := hH w h_eval_eq_one i (by rw [hrel]; exact_mod_cast ai_exists)
    have habs : valuation_int_part (w (linear_2 c 1 x y i)) = aI := by rw [← hab, hrel]
    obtain ⟨hc0, hcle⟩ := h_final_bound w i (by rw [habs]; exact_mod_cast ai_exists)
      (by rw [habs]; exact_mod_cast reduction_coordinate_height_dichotomy)
    exact ⟨h_intro_28, hc0, by rw [habs] at hcle; exact_mod_cast hcle⟩
  have hinj : ∀ π ∈ Fs, ∀ π' ∈ Fs, vp π = vp π' → π = π' := by
    intro π hπ π' hπ' heq
    by_contra kernel_nonzero_3
    have hirr := h_irreducible_ef π hπ
    have kernel_nonzero_result_2 := h_irreducible_ef π' hπ'
    have product_rule_arg : ¬ π' ∣ π := fun hd => kernel_nonzero_3 (Polynomial.eq_of_monic_of_associated (h_all_monic π hπ)
      (h_all_monic π' hπ') (kernel_nonzero_result_2.associated_of_dvd hirr hd).symm)
    have h1 := valuation_aeval_eq_one_of_not_dvd (vp_witness π' kernel_nonzero_result_2).1 (h_lt_one_2 π' kernel_nonzero_result_2) kernel_nonzero_result_2 (vp_exists π' kernel_nonzero_result_2) product_rule_arg
    rw [← heq] at h1
    have h2 := vp_exists π hirr
    rw [h1] at h2
    exact lt_irrefl _ h2
  have norm_sq_bound : ∀ π ∈ Fs, vp π ≠ w := by
    intro π hπ heq
    have := h_lt_one_2 π (h_irreducible_ef π hπ)
    rw [heq] at this
    exact absurd hw1 (not_lt.mpr this)
  have h_height_nonneg_2 : ∀ v, (0 : ℤ) ≤ 84 - ((84 / index_divisor (cl v).2 : ℕ) : ℤ) := fun v => by
    have := Nat.div_le_self 84 (index_divisor (cl v).2); omega
  set weighted_summable_submodule := Fs.filter (fun π => coefficient_with_base π ≤ 6) with spectrum_map_composition_2
  have coeff_le_six : ∀ π ∈ weighted_summable_submodule, π ∈ Fs ∧ coefficient_with_base π ≤ 6 := fun π hπ => Finset.mem_filter.mp hπ
  have hK1 : ∑ π ∈ weighted_summable_submodule, (π.natDegree : ℤ) * (10 * (7 - (coefficient_with_base π : ℤ)) + 12) ≤
      ∑ v ∈ weighted_summable_submodule.image vp, (84 - ((84 / index_divisor (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.sum_image (fun π hπ π' hπ' => hinj π (coeff_le_six π hπ).1 π' (coeff_le_six π' hπ').1)]
    apply Finset.sum_le_sum
    intro π hπ
    obtain ⟨h_pi_base_change, reduction_coordinate_height_dichotomy⟩ := coeff_le_six π hπ
    obtain ⟨-, hc0, hcle⟩ := hspec π h_pi_base_change reduction_coordinate_height_dichotomy
    rw [irreducible_complex_degree_one (h_irreducible_ef π h_pi_base_change), Nat.cast_one, one_mul]
    have := arithmetic_bound_fin7_nonzero_le (cl (vp π)).2 ⟨coefficient_with_base π, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
    simpa using this
  have hsub : weighted_summable_submodule.image vp ⊆ T := by
    intro v boolean_component_weight
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp boolean_component_weight
    exact (hspec π (coeff_le_six π hπ).1 (coeff_le_six π hπ).2).1
  have hK : ∑ π ∈ weighted_summable_submodule, (π.natDegree : ℤ) * (10 * (7 - (coefficient_with_base π : ℤ)) + 12) +
      (if aI ≤ 6 then 10 * (7 - (aI : ℤ)) + 12 else 0) ≤
      ∑ v ∈ T, (84 - ((84 / index_divisor (cl v).2 : ℕ) : ℤ)) := by
    split_ifs with reduction_coordinate_height_dichotomy
    · obtain ⟨h_w_mem_t, hc0, hcle⟩ := h_bound_when_small reduction_coordinate_height_dichotomy
      have hwn : w ∉ weighted_summable_submodule.image vp := by
        intro hm'
        obtain ⟨π, hπ, he⟩ := Finset.mem_image.mp hm'
        exact norm_sq_bound π (coeff_le_six π hπ).1 he
      have hw' := arithmetic_bound_fin7_nonzero_le (cl w).2 ⟨aI, by omega⟩ hc0 (Fin.le_iff_val_le_val.mpr hcle)
      calc _ ≤ ∑ v ∈ insert w (weighted_summable_submodule.image vp), (84 - ((84 / index_divisor (cl v).2 : ℕ) : ℤ)) := by
            rw [Finset.sum_insert hwn]
            linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset h_w_mem_t hsub)
            (fun v _ _ => h_height_nonneg_2 v)
    · rw [add_zero]
      exact hK1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => h_height_nonneg_2 v))
  have h_support_singleton : m.natDegree = ∑ π ∈ weighted_summable_submodule, (7 - coefficient_with_base π) * π.natDegree := by
    rw [hdm, spectrum_map_composition_2, Finset.sum_filter_of_ne]
    intro π _ kernel_nonzero_3
    by_contra h
    exact kernel_nonzero_3 (by rw [show 7 - coefficient_with_base π = 0 by have := h_coefficient π; omega, zero_mul])
  have hcast : ∀ π, ((7 - coefficient_with_base π : ℕ) : ℤ) = 7 - coefficient_with_base π := fun π => by have := h_coefficient π; omega
  have h_linear_map_2 : ∑ π ∈ weighted_summable_submodule, (π.natDegree : ℤ) * (10 * (7 - (coefficient_with_base π : ℤ)) + 12) =
      10 * (m.natDegree : ℤ) + 12 * ∑ π ∈ weighted_summable_submodule, (π.natDegree : ℤ) := by
    rw [h_support_singleton]
    simp only [Nat.cast_sum, Nat.cast_mul, hcast, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun π _ => by ring
  have hS : (m.natDegree : ℤ) ≤ 6 * ∑ π ∈ weighted_summable_submodule, (π.natDegree : ℤ) := by
    rw [h_support_singleton, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro π _
    have h1 := coeff_from_base π
    rw [Nat.cast_mul, hcast]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have e1 : ((∑ v ∈ T, 84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (valuation_int_part (v (Polynomial.aeval x f)) - 1) + 84 * ∑ v ∈ T, (1 : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v boolean_component_weight
    rw [Nat.cast_mul, Int.toNat_of_nonneg (by linarith [h_equivariant_perm v boolean_component_weight])]
    push_cast
    ring
  have e2 : ((∑ v ∈ T, 84 / index_divisor (cl v).2 : ℕ) : ℤ) =
      84 * ∑ v ∈ T, (1 : ℤ) - ∑ v ∈ T, (84 - ((84 / index_divisor (cl v).2 : ℕ) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  refine ⟨cl, fun v _ => obtain_result_2 v, ?_⟩
  have h_frobenius : ((∑ v ∈ T, 84 / index_divisor (cl v).2 + 168 * Φ.totalDegree : ℕ) : ℤ) <
      ((∑ v ∈ T, 84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_add, e1, e2]
    rw [h_linear_map_2] at hK
    have h_nat_degree : (14 : ℤ) ≤ m.natDegree + r := by exact_mod_cast one_minus_s_sq
    split_ifs at hK with reduction_coordinate_height_dichotomy
    · have hr' : (r : ℤ) = 7 - aI := by omega
      omega
    · have hr' : (r : ℤ) = 0 := by omega
      omega
  exact_mod_cast h_frobenius

end valuation_classification_dedekind

theorem valuation_classification_dedekind : universal_sum_bound := by
  intro h_hypothesis h_last_component_3 h_extension_3 n c f Φ L _ _ x y hP
  obtain ⟨T, hT, h_poly_ideal, hsum⟩ := valuation_classification_dedekind.valuation_sum_equals_degree_product n c f Φ x y hP
  have h_extra_17 : valuation_classification_dedekind.valuation_classification_bound c f Φ x y T → bounded_family_operations c f Φ x y := by
    rintro ⟨cl, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hlt⟩
    refine ⟨T, cl, fun v => (hT v).trans (by simp only [valuation_classification_dedekind.valuation_trivial_on_complex_valuation_classification_dedekind_2, and_assoc]), nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, ?_⟩
    have h_valuation_sum : ∑ v ∈ T, 84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat = 84 * Φ.totalDegree * f.natDegree := by
      rw [mul_assoc, ← hsum, Finset.mul_sum]
    exact lt_of_lt_of_eq hlt h_valuation_sum
  by_cases hg : 2 ≤ kaehler_differential_rank ℂ L
  · left
    apply h_extra_17
    have h2 := valuation_classification_dedekind.total_degree_bound_valuations n c f Φ x y hP T hT hg
    refine ⟨fun _ => (0, 0), fun v _ => Or.inl rfl, ?_⟩
    have hm : index_divisor 0 = 1 := rfl
    simp only [hm, Nat.div_one]
    have key : ∀ v ∈ T, ((84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) =
        84 + 84 * (valuation_int_part (v (Polynomial.aeval x f)) - 1) := by
      intro v boolean_component_weight
      have h1 := h_poly_ideal v boolean_component_weight
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have hz : ((∑ v ∈ T, 84 + 168 * Φ.totalDegree : ℕ) : ℤ) <
        ((∑ v ∈ T, 84 * (valuation_int_part (v (Polynomial.aeval x f))).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      simp only [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact_mod_cast hz
  · have hg1 : kaehler_differential_rank ℂ L ≤ 1 := by omega
    by_cases hW : valuation_divisibility_property_valuation_dichotomy_main ℂ (linear_2 c 1 x y) fun _ e => e = 0 ∨ 7 ≤ e
    · right
      obtain ⟨hs0, kernel_nonzero_3, h_lift_preserves_pair⟩ := hP.field.2.2.2.2
      obtain ⟨-, -, pred_trace⟩ := valuation_classification_dedekind.valuation_set_transcendental_ratio n c f Φ x y hP T hT
      exact h_extension_3 L (linear_2 c 1 x y) hP.field.1 hg1 hs0 kernel_nonzero_3 h_lift_preserves_pair pred_trace hW
    · left
      apply h_extra_17
      rcases h_last_component_3 ℂ L hP.field.1 hg1 (valuation_classification_dedekind.nonempty_valuation_set hP.field.1) with ⟨t, ht⟩ | ⟨p, t, z, hp, total_coeff_degree, hD⟩
      · exact valuation_classification_dedekind.main_valuation_classification_bound         n c f Φ x y hP T hT t ht (h_hypothesis ℂ)
      · exact valuation_classification_dedekind.main_result_valuation_classification_dedekind         n c f Φ x y hP T hT p t z hp total_coeff_degree hD hW

end bounded_height_framework.valuation_dichotomy_main.Field
