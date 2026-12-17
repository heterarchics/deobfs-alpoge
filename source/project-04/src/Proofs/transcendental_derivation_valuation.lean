import Proofs.valuation_pullback_scaling

namespace E291425
open IntermediateField
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [transcendental_extension_class_derivation_conductor_valuation k Φ]
  [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] [Field L] [Algebra k L] [transcendental_extension_class_derivation_conductor_valuation k L]

namespace transcendental_derivation_valuation_2

omit [IsAlgClosed k] in
theorem exists_map_global : ∃ D : Derivation k Φ Φ, D ≠ 0 := by
  obtain ⟨y, hy, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := Set.range fun _ : Unit => y)
    (algebraicIndependent_unique_type_iff.2 hy).to_subtype_range
  let f : MvPolynomial t k →ₐ[k] Φ := MvPolynomial.aeval Subtype.val
  let g : MvPolynomial t k →ₐ[k] TrivSqZeroExt Φ Φ := MvPolynomial.aeval fun s => .inl s.1 + .inr 1
  have hfg : (TrivSqZeroExt.fstHom k Φ Φ).comp g = f := MvPolynomial.algHom_ext fun s => by simp [f, g]
  let _ : Algebra (MvPolynomial t k) Φ := f.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial t k) (TrivSqZeroExt Φ Φ) := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t k) Φ := (faithfulSMul_iff_algebraMap_injective _ _).2 hb.1
  have : Algebra.IsAlgebraic (MvPolynomial t k) Φ :=
    (Algebra.isAlgebraic_ringHom_iff_of_comp_eq hb.1.aevalEquiv (RingEquiv.refl Φ)
      (RingHom.ext fun p => hb.1.algebraMap_aevalEquiv p)).1 hb.isAlgebraic
  let _ := FractionRing.liftAlgebra (MvPolynomial t k) Φ
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial t k)) Φ :=
    (IsFractionRing.comap_isAlgebraic_iff (A := MvPolynomial t k)).1 inferInstance
  have := Algebra.FormallyEtale.of_isSeparable (FractionRing (MvPolynomial t k)) Φ
  have := Algebra.FormallySmooth.comp (MvPolynomial t k) (FractionRing (MvPolynomial t k)) Φ
  obtain ⟨φ, h1⟩ : ∃ φ : Φ →ₐ[MvPolynomial t k] TrivSqZeroExt Φ Φ, ∀ x, (φ x).fst = x :=
    ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id _ Φ)
      ⟨(TrivSqZeroExt.fstHom k Φ Φ).toRingHom, AlgHom.congr_fun hfg⟩ (fun x => ⟨.inl x, rfl⟩)
      ⟨2, TrivSqZeroExt.kerIdeal_sq Φ Φ⟩⟩
  have h2 : ∀ p, φ (f p) = g p := φ.commutes
  refine ⟨Derivation.mk' ⟨⟨fun x => (φ x).snd, fun a b => by simp⟩, fun c x => ?_⟩ fun a b => by simp [h1, mul_comm],
    fun h => ?_⟩
  · have := h2 (algebraMap k _ c)
    rw [f.commutes, g.commutes] at this
    simp [Algebra.smul_def, this, TrivSqZeroExt.algebraMap_eq_inl']
  · have h3 : (φ y).snd = 0 := DFunLike.congr_fun h y
    simpa [f, g, h3] using congrArg TrivSqZeroExt.snd (h2 (.X ⟨y, ht ⟨(), rfl⟩⟩))

theorem derivation_vanishes_on_transcendental_kernel {M : Type} [AddCommGroup M] [Module k M] [Module Φ M] [IsScalarTower k Φ M] (D : Derivation k Φ M)
    {t : Φ} (ht : Transcendental k t) (h : D t = 0) (x : Φ) : D x = 0 := by
  have hE : ∀ a ∈ k⟮t⟯, D a = 0 := fun a ha => by
    induction ha using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => exact D.map_algebraMap c
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have hp : ∀ p : Polynomial k⟮t⟯, D (Polynomial.aeval x p) = Polynomial.aeval x p.derivative • D x := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial n a =>
      have ha : D (algebraMap k⟮t⟯ Φ a) = 0 := hE a a.2
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz, ha,
        smul_zero, add_zero, Derivation.leibniz_pow, map_mul, map_natCast, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul]
  have := transcendental_extension_finite_dimensional ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have h1 := hp (minpoly k⟮t⟯ x)
  rw [minpoly.aeval, map_zero] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left
    (Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable k⟮t⟯ x) (minpoly.aeval _ x))

theorem nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 {D : Derivation k Φ Φ} (hD : D ≠ 0) {t : Φ} (ht : Transcendental k t) : D t ≠ 0 :=
  fun h => hD (Derivation.ext (derivation_vanishes_on_transcendental_kernel D ht h))

omit [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem valuation_of_transcendental_is_transcendental (v : surjective_valuation_structure k Φ) : Transcendental k v.pair_AD_satisfies := transcendental_iff_not_in_k.2 fun c h => by
  have := v.log_valuation_of_preimage_eq_one
  rw [h, v.valuation_algebra_map_eq_zero] at this
  exact zero_ne_one this

open scoped algebraAdjoinAdjoin in
theorem inverse_bounded {t : Φ} (ht : Transcendental k t) : ∃ W : Finset Φ, ∀ (D : Derivation k Φ Φ) (v : surjective_valuation_structure k Φ)
    (n : ℤ), v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp (D t) n → (∀ ω ∈ W, v.valuation_bound_by_exp (D ω) n) → ∀ u, v.valuation_bound_by_exp u 0 → v.valuation_bound_by_exp (D u) n := by
  classical
  have := transcendental_extension_finite_dimensional ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ Φ
    (integralClosure (Algebra.adjoin k {t}) Φ)).fg_top
  refine ⟨s.image Subtype.val, fun D v n fatou_component h_diff_det hW u hu => ?_⟩
  have hint : ∀ b, IsIntegral (Algebra.adjoin k {t}) b → v.valuation_bound_by_exp b 0 := fun b hb => (integral_iff_valuation_subring ht b).1 hb v fatou_component
  have hmul : ∀ a b, v.valuation_bound_by_exp a 0 → v.valuation_bound_by_exp b 0 → v.valuation_bound_by_exp (D a) n → v.valuation_bound_by_exp (D b) n → v.valuation_bound_by_exp (D (a * b)) n := fun a b h1 h2 h3 h4 => by
    simpa using (h1.mul h4).add (h2.mul h3)
  have h_poly_coeff_nonneg : ∀ a ∈ Algebra.adjoin k {t}, v.valuation_bound_by_exp a 0 := fun a ha =>
    hint a (isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k {t})))
  have hA : ∀ a ∈ Algebra.adjoin k {t}, v.valuation_bound_by_exp (D a) n := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.1 hx]
    | algebraMap c => rw [D.map_algebraMap]; exact v.zero_all n
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y h1 h2 hx hy => exact hmul x y (h_poly_coeff_nonneg x h1) (h_poly_coeff_nonneg y h2) hx hy
  have hB : ∀ b : integralClosure (Algebra.adjoin k {t}) Φ, v.valuation_bound_by_exp (D b) n := fun b => by
    have hb : b ∈ Submodule.span (Algebra.adjoin k {t}) (s : Set _) := hs ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx => exact hW _ (Finset.mem_image_of_mem _ hx)
    | zero => rw [Subalgebra.coe_zero, map_zero]; exact v.zero_all n
    | add x y _ _ hx hy => rw [Subalgebra.coe_add, map_add]; exact hx.add hy
    | smul a x _ hx => exact hmul a x (h_poly_coeff_nonneg _ a.2) (hint _ x.2) (hA _ a.2) hx
  obtain ⟨b, r, hb, hr, hr1, e⟩ := v.valuation_fraction_decomposition ht fatou_component hu
  have h1 : r * D u = D b - u * D r := by rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  refine surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (u := r) (m := 0) ?_ fun h => ?_
  · rw [h1]
    exact (by simpa using hB ⟨b, hb⟩ : v.valuation_bound_by_exp (D b) (0 + n)).sub_2 (hu.mul (hB ⟨r, hr⟩))
  · have h2 := surjective_valuation_structure.valuation_bound_by_exp.sub_2 h hr1
    rw [sub_sub_cancel, v.le_valuation_iff_int one_ne_zero, v.valuation_zero_eq_zero_valuation_log_properties] at h2
    omega

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem valuation_of_power_transcendental_derivation_valuation_2 (v : surjective_valuation_structure k Φ) (n : ℤ) : v.valuation_bound_by_exp (v.pair_AD_satisfies ^ n) n := by simpa using v.at_valuation (v.pair_AD_satisfies ^ n)

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem split (v : surjective_valuation_structure k Φ) (D : Derivation k Φ Φ) (u : Φ) (n : ℤ) : D u =
    algebraMap k Φ n * (u * v.pair_AD_satisfies ^ (-1 : ℤ) * D v.pair_AD_satisfies) + v.pair_AD_satisfies ^ n * D (u * v.pair_AD_satisfies ^ (-n)) := by
  have h0 := v.preimage_of_exp_neg_one_ne_zero
  have h1 := zpow_ne_zero n h0
  rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ h0, zpow_neg, zpow_neg, zpow_one, map_intCast]
  simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field_simp
  ring

theorem exists_derivation_normalizing_transcendental {t : Φ} (ht : Transcendental k t) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ D t = 1 := by
  obtain ⟨D, hD⟩ := exists_map_global (k := k) (Φ := Φ)
  have h : ((D t)⁻¹ • D) t = 1 := inv_mul_cancel₀ (nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 hD ht)
  exact ⟨(D t)⁻¹ • D, fun e => zero_ne_one ((DFunLike.congr_fun e t).symm.trans h), h⟩

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem valuation_invariant_under_constant_shift_transcendental_derivation_valuation_2 (t : Φ) (c : k) : max_fiber_cardinality k (t - algebraMap k Φ c) = max_fiber_cardinality k t :=
  congrArg (fun E : IntermediateField k Φ => Module.finrank E Φ) (le_antisymm
    (adjoin_simple_le_iff.2 (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
    (adjoin_simple_le_iff.2 (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k Φ c)) (IntermediateField.algebraMap_mem _ c))))

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem valuation_shift_uniqueness {v : surjective_valuation_structure k Φ} {t : Φ} {c c' : k} (h : v.valuation_bound_by_exp (t - algebraMap k Φ c) 1)
    (h' : v.valuation_bound_by_exp (t - algebraMap k Φ c') 1) : c = c' := by
  have := h'.sub_2 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.algebraMap_val_ge_one_iff_eq_zero, sub_eq_zero] at this

omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem valuation_shift_implies_zero_valuation {v : surjective_valuation_structure k Φ} {t : Φ} {c : k} (h : v.valuation_bound_by_exp (t - algebraMap k Φ c) 1) : v.valuation_bound_by_exp t 0 := by
  simpa using (h.mono zero_le_one).add (v.algebraMap_val_nonneg c)

end transcendental_derivation_valuation_2
open transcendental_derivation_valuation_2

theorem ne_zero_derivation_conductor_valuation : shift_deriv k Φ ≠ 0 := by
  rw [shift_deriv, dif_pos exists_map_global]
  exact exists_map_global.choose_spec

theorem derivation_kernel_is_constants {D : Derivation k Φ Φ} (hD : D ≠ 0) (u : Φ) : D u = 0 ↔ ∃ c : k, u = algebraMap k Φ c :=
  ⟨fun h => by_contra fun hc => nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 hD (transcendental_iff_not_in_k.2 (not_exists.1 hc)) h,
    fun ⟨c, h⟩ => h ▸ D.map_algebraMap c⟩

theorem surjective_valuation_structure.valuation_of_derivation_on_zero_valued (v : surjective_valuation_structure k Φ) (D : Derivation k Φ Φ) {u : Φ} (hu : v.valuation_bound_by_exp u 0) : v.valuation_bound_by_exp (D u) (v.derivation_from_valuation D) := by
  obtain ⟨W, hW⟩ := inverse_bounded (valuation_of_transcendental_is_transcendental v)
  have h1 : v.valuation_bound_by_exp v.pair_AD_satisfies 1 := by simpa using valuation_of_power_transcendental_derivation_valuation_2 v 1
  have hτ : v.valuation_bound_by_exp (D v.pair_AD_satisfies) (v.derivation_from_valuation D) := v.at_valuation _
  obtain ⟨j, hj⟩ := Finite.exists_le fun ω : W => (v.derivation_from_valuation D - v.to_fin_conversion (D ω)).toNat
  have h2 := hW D v (v.derivation_from_valuation D - j) (h1.mono zero_le_one) (hτ.mono (by omega)) fun ω hω =>
    (v.at_valuation _).mono (by have : (v.derivation_from_valuation D - v.to_fin_conversion (D ω)).toNat ≤ j := hj ⟨ω, hω⟩; omega)
  clear hj
  induction j with
  | zero => simpa using h2 u hu
  | succ j ih =>
    refine ih fun a ha => ?_
    obtain ⟨c, hc⟩ := v.valuation_shift_to_positive ha
    have h3 := hc.mul (valuation_of_power_transcendental_derivation_valuation_2 v (-1))
    have h4 := split v D (a - algebraMap k Φ c) 1
    rw [map_sub, D.map_algebraMap, sub_zero] at h4
    rw [h4]
    exact (((v.algebraMap_val_nonneg _).mul (h3.mul hτ)).mono (by omega)).add (((valuation_of_power_transcendental_derivation_valuation_2 v 1).mul (h2 _ h3)).mono (by omega))

theorem surjective_valuation_structure.valuation_of_derivation_general (v : surjective_valuation_structure k Φ) (D : Derivation k Φ Φ) {u : Φ} {n : ℤ} (hu : v.valuation_bound_by_exp u n) :
    v.valuation_bound_by_exp (D u) (n - 1 + v.derivation_from_valuation D) := by
  rw [split v D u n]
  have hτ : v.valuation_bound_by_exp (D v.pair_AD_satisfies) (v.derivation_from_valuation D) := v.at_valuation _
  exact (((v.algebraMap_val_nonneg _).mul ((hu.mul (valuation_of_power_transcendental_derivation_valuation_2 v (-1))).mul hτ)).mono (by omega)).add
    (((valuation_of_power_transcendental_derivation_valuation_2 v n).mul (v.valuation_of_derivation_on_zero_valued D ((hu.mul (valuation_of_power_transcendental_derivation_valuation_2 v (-n))).mono (by omega)))).mono (by omega))

theorem surjective_valuation_structure.valuation_of_nonzero_derivation_exact (v : surjective_valuation_structure k Φ) {D : Derivation k Φ Φ} (hD : D ≠ 0) {u : Φ} (hu : v.to_fin_conversion u ≠ 0) :
    D u ≠ 0 ∧ v.to_fin_conversion (D u) = v.to_fin_conversion u - 1 + v.derivation_from_valuation D := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ v.valuation_one_eq_zero_valuation_log_properties)
  have hτ := nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 hD (valuation_of_transcendental_is_transcendental v)
  have h1 := zpow_ne_zero (-1 : ℤ) v.preimage_of_exp_neg_one_ne_zero
  have hn : algebraMap k Φ (v.to_fin_conversion u) ≠ 0 := (map_ne_zero _).2 (Int.cast_ne_zero.2 hu)
  have h2 : ¬ v.valuation_bound_by_exp (D u) (v.to_fin_conversion u + v.derivation_from_valuation D) := fun h => by
    have h3 := h.sub_2 ((valuation_of_power_transcendental_derivation_valuation_2 v (v.to_fin_conversion u)).mul
      (v.valuation_of_derivation_on_zero_valued D (((v.at_valuation u).mul (valuation_of_power_transcendental_derivation_valuation_2 v (-v.to_fin_conversion u))).mono (by omega))))
    rw [← sub_eq_iff_eq_add.2 (split v D u (v.to_fin_conversion u)) |>.symm, v.le_valuation_iff_int (mul_ne_zero hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ)),
      v.valuation_mul_eq_add_valuation_log_properties hn (mul_ne_zero (mul_ne_zero hu0 h1) hτ), v.valuation_mul_eq_add_valuation_log_properties (mul_ne_zero hu0 h1) hτ, v.valuation_mul_eq_add_valuation_log_properties hu0 h1, v.valuation_algebra_map_eq_zero,
      v.valuation_pow_int_valuation_log_properties, v.log_valuation_of_preimage_eq_one, surjective_valuation_structure.derivation_from_valuation] at h3
    omega
  have h0 : D u ≠ 0 := fun h => h2 (h ▸ v.zero_all _)
  have h4 := (v.le_valuation_iff_int h0).1 (v.valuation_of_derivation_general D (v.at_valuation u))
  rw [v.le_valuation_iff_int h0] at h2
  exact ⟨h0, by omega⟩

theorem finite_nonzero_derivations_on_valuations (D : Derivation k Φ Φ) : {v : surjective_valuation_structure k Φ | v.derivation_from_valuation D ≠ 0}.Finite := by
  by_cases hD : D = 0
  · simp [hD, surjective_valuation_structure.derivation_from_valuation]
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
  obtain ⟨W, hW⟩ := inverse_bounded ht
  refine (((nonzero_valuation_set_finite (k := k) t).union (nonzero_valuation_set_finite (D t))).union
    (W.finite_toSet.biUnion fun ω _ => nonzero_valuation_set_finite (D ω))).subset fun v fatou_component => by_contra fun h => fatou_component ?_
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_not, Finset.mem_coe] at h
  have h0 : v.valuation_bound_by_exp t 0 := h.1.1 ▸ v.at_valuation t
  have h1 := hW D v 0 h0 (h.1.2 ▸ v.at_valuation _) (fun ω hω => h.2 ω hω ▸ v.at_valuation _) v.pair_AD_satisfies
    ((by simpa using valuation_of_power_transcendental_derivation_valuation_2 v 1 : v.valuation_bound_by_exp v.pair_AD_satisfies 1).mono zero_le_one)
  have h2 := (v.le_valuation_iff_int (nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 hD ht)).1 (v.valuation_of_derivation_on_zero_valued D h0)
  exact le_antisymm (h2.trans h.1.2.le) ((v.le_valuation_iff_int (nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 hD (valuation_of_transcendental_is_transcendental v))).1 h1)

theorem conductor_as_sum_of_valuations {D : Derivation k Φ Φ} (hD : D ≠ 0) : alg_hom_eval k Φ = ∑ᶠ v : surjective_valuation_structure k Φ, v.derivation_from_valuation D := by
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
  have h0 := nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 (ne_zero_derivation_conductor_valuation (k := k) (Φ := Φ)) ht
  have hg := div_ne_zero (nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 hD ht) h0
  have h1 : ∀ v : surjective_valuation_structure k Φ, v.derivation_from_valuation D = v.to_fin_conversion (D t / shift_deriv k Φ t) + v.derivation_from_valuation (shift_deriv k Φ) := fun v => by
    have h2 : D v.pair_AD_satisfies = D t / shift_deriv k Φ t * shift_deriv k Φ v.pair_AD_satisfies := sub_eq_zero.1
      (derivation_vanishes_on_transcendental_kernel (D - (D t / shift_deriv k Φ t) • shift_deriv k Φ) ht (sub_eq_zero.2 (div_mul_cancel₀ _ h0).symm) v.pair_AD_satisfies)
    rw [surjective_valuation_structure.derivation_from_valuation, h2, v.valuation_mul_eq_add_valuation_log_properties hg (nonzero_derivation_nonzero_on_transcendental_transcendental_derivation_valuation_2 ne_zero_derivation_conductor_valuation (valuation_of_transcendental_is_transcendental v)), surjective_valuation_structure.derivation_from_valuation]
  rw [finsum_congr h1, finsum_add_distrib (nonzero_valuation_set_finite _) (finite_nonzero_derivations_on_valuations _), finsum_val_eq_zero, zero_add, alg_hom_eval]

theorem valuation_conductor_inequality (φ : E →ₐ[k] L) (S : Finset (surjective_valuation_structure k L)) :
    ∑ w ∈ S, ((top_index φ w : ℤ) - 1) ≤ rank_in_subset φ * alg_hom_eval k E - alg_hom_eval k L := by
  classical
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := E)
  obtain ⟨D, hD, h_diff_det⟩ := exists_derivation_normalizing_transcendental ht
  obtain ⟨D', hD', h_singleton_seq⟩ := exists_derivation_normalizing_transcendental (k := k) (t := φ t) (transcendental_iff_not_in_k.2 fun c h =>
    transcendental_iff_not_in_k.1 ht c (φ.injective (h.trans (φ.commutes c).symm)))
  have hcomm : ∀ u, D' (φ u) = φ (D u) := fun u => by
    let _ : Algebra E L := φ.toRingHom.toAlgebra
    have : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
    refine sub_eq_zero.1 (derivation_vanishes_on_transcendental_kernel (D'.compAlgebraMap E - (Algebra.linearMap E L).compDer D) ht ?_ u)
    change D' (φ t) - φ (D t) = 0
    rw [h_diff_det, h_singleton_seq, map_one, sub_self]
  have key : ∀ w, (top_index φ w : ℤ) - 1 = top_index φ w * (project_2 φ w).derivation_from_valuation D - w.derivation_from_valuation D' := fun w => by
    have h1 := valuation_pullback_formula φ w (project_2 φ w).pair_AD_satisfies
    have h2 := valuation_scaling_factor_pos φ w
    rw [surjective_valuation_structure.log_valuation_of_preimage_eq_one, mul_one] at h1
    have h3 := (w.valuation_of_nonzero_derivation_exact hD' (u := φ (project_2 φ w).pair_AD_satisfies) (by omega)).2
    rw [hcomm, valuation_pullback_formula, h1] at h3
    rw [surjective_valuation_structure.derivation_from_valuation, h3]
    ring
  obtain ⟨T, analytic_approx, iterated_tower_bounds_2⟩ : ∃ T : Finset (surjective_valuation_structure k E), (∀ v : surjective_valuation_structure k E, v.derivation_from_valuation D ≠ 0 → v ∈ T) ∧
      ∀ w, w ∈ S ∨ w.derivation_from_valuation D' ≠ 0 → project_2 φ w ∈ T :=
    ⟨(finite_nonzero_derivations_on_valuations D).toFinset ∪ (S ∪ (finite_nonzero_derivations_on_valuations D').toFinset).image (project_2 φ),
      fun v fatou_component => Finset.mem_union_left _ ((finite_nonzero_derivations_on_valuations D).mem_toFinset.2 fatou_component), fun w hw => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_union.2 (hw.imp_right (finite_nonzero_derivations_on_valuations D').mem_toFinset.2)))⟩
  have hmem : ∀ w, project_2 φ w ∈ T → w ∈ T.biUnion (fiber_of_p φ) := fun w h => Finset.mem_biUnion.2 ⟨_, h, mem_pullback_fiber_finset_iff.2 rfl⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := T.biUnion (fiber_of_p φ)) (fun w hw => hmem w (iterated_tower_bounds_2 w (.inl hw)))
    fun w _ _ => by have := valuation_scaling_factor_pos φ w; omega).trans (le_of_eq ?_)
  rw [conductor_as_sum_of_valuations hD, conductor_as_sum_of_valuations hD', finsum_eq_sum_of_support_subset _ (s := T) analytic_approx,
    finsum_eq_sum_of_support_subset _ (s := T.biUnion (fiber_of_p φ)) fun w hw => hmem w (iterated_tower_bounds_2 w (.inr hw)),
    Finset.sum_congr rfl fun w _ => key w, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w h1 h2 =>
      h ((mem_pullback_fiber_finset_iff.1 h1).symm.trans (mem_pullback_fiber_finset_iff.1 h2))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← sum_reindex_interval_to_range φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [mem_pullback_fiber_finset_iff.1 hw]

theorem transcendental_conductor_formula : ∃ (t : Φ) (C : Finset k) (S : Finset (surjective_valuation_structure k Φ)), Transcendental k t ∧
    (∀ v : surjective_valuation_structure k Φ, ∀ c ∈ C, v.valuation_bound_by_exp (t - algebraMap k Φ c) 1 → v ∈ S) ∧
      alg_hom_eval k Φ = S.card - ((C.card : ℤ) - 2) * max_fiber_cardinality k t := by
  classical
  have hres : ∀ t : Φ, ∃ r : surjective_valuation_structure k Φ → k, ∀ v : surjective_valuation_structure k Φ, v.valuation_bound_by_exp t 0 → v.valuation_bound_by_exp (t - algebraMap k Φ (r v)) 1 := fun t => by
    choose! r hr using fun (v : surjective_valuation_structure k Φ) (fatou_component : v.valuation_bound_by_exp t 0) => v.valuation_shift_to_positive fatou_component
    exact ⟨r, hr⟩
  have add_order_eq_n : ∀ {t : Φ} {D : Derivation k Φ Φ}, D ≠ 0 → D t = 1 → ∀ (v : surjective_valuation_structure k Φ) (c : k),
      v.to_fin_conversion (t - algebraMap k Φ c) ≠ 0 → v.derivation_from_valuation D = 1 - v.to_fin_conversion (t - algebraMap k Φ c) := fun {t D} hD h v c h0 => by
    have := (v.valuation_of_nonzero_derivation_exact hD h0).2
    rw [map_sub, h, D.map_algebraMap, sub_zero, v.valuation_zero_eq_zero_valuation_log_properties] at this
    omega
  obtain ⟨t, ht, degree_bound_eq_3⟩ : ∃ t : Φ, Transcendental k t ∧ ∀ v : surjective_valuation_structure k Φ, -1 ≤ v.to_fin_conversion t := by
    obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
    obtain ⟨D, hD, h_diff_det⟩ := exists_derivation_normalizing_transcendental ht
    obtain ⟨r, hr⟩ := hres t
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((finite_nonzero_derivations_on_valuations D).toFinset.image r)
    refine ⟨(t - algebraMap k Φ c)⁻¹, transcendental_iff_not_in_k.2 fun a h => transcendental_iff_not_in_k.1 ht (a⁻¹ + c) ?_, fun v => ?_⟩
    · rw [map_add, map_inv₀, ← h, inv_inv, sub_add_cancel]
    · rw [v.valuation_inv_eq_neg]
      by_contra h
      have h1 : v.valuation_bound_by_exp (t - algebraMap k Φ c) 1 := (v.at_valuation _).mono (by omega)
      have h2 := add_order_eq_n hD h_diff_det v c (by omega)
      exact hc (Finset.mem_image.2 ⟨v, (finite_nonzero_derivations_on_valuations D).mem_toFinset.2 (show v.derivation_from_valuation D ≠ 0 by omega),
        valuation_shift_uniqueness (hr v (valuation_shift_implies_zero_valuation h1)) h1⟩)
  obtain ⟨D, hD, h_diff_det⟩ := exists_derivation_normalizing_transcendental ht
  obtain ⟨r, hr⟩ := hres t
  have kernel_nonzero : ∀ c, t - algebraMap k Φ c ≠ 0 := fun c => sub_ne_zero.2 (transcendental_iff_not_in_k.1 ht c)
  obtain ⟨C, hC⟩ : ∃ C : Finset k, ∀ v : surjective_valuation_structure k Φ, v.derivation_from_valuation D ≠ 0 → r v ∈ C :=
    ⟨(finite_nonzero_derivations_on_valuations D).toFinset.image r, fun v fatou_component => Finset.mem_image_of_mem _ ((finite_nonzero_derivations_on_valuations D).mem_toFinset.2 fatou_component)⟩
  have hfin : {v : surjective_valuation_structure k Φ | ∃ c ∈ C, v.valuation_bound_by_exp (t - algebraMap k Φ c) 1}.Finite :=
    (C.finite_toSet.biUnion fun c _ => nonzero_valuation_set_finite (k := k) (t - algebraMap k Φ c)).subset fun v ⟨c, hc, h⟩ =>
      Set.mem_biUnion hc (ne_of_gt (zero_lt_one.trans_le ((v.le_valuation_iff_int (kernel_nonzero c)).1 h)))
  obtain ⟨S, hS⟩ : ∃ S : Finset (surjective_valuation_structure k Φ), ∀ v : surjective_valuation_structure k Φ, v ∈ S ↔ ∃ c ∈ C, v.valuation_bound_by_exp (t - algebraMap k Φ c) 1 :=
    ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩
  refine ⟨t, C, S, ht, fun v c hc h => (hS v).2 ⟨c, hc, h⟩, ?_⟩
  have hmax : ∀ (v : surjective_valuation_structure k Φ) c, ¬ v.valuation_bound_by_exp (t - algebraMap k Φ c) 1 → max (v.to_fin_conversion (t - algebraMap k Φ c)) 0 = 0 :=
    fun v c h => by
    rw [v.le_valuation_iff_int (kernel_nonzero c)] at h
    omega
  have height_of_finite_family_nonneg : t ≠ 0 := by simpa using kernel_nonzero 0
  have key : ∀ v : surjective_valuation_structure k Φ, v.derivation_from_valuation D = 2 * max (-v.to_fin_conversion t) 0 + (if v ∈ S then 1 else 0) -
      ∑ c ∈ C, max (v.to_fin_conversion (t - algebraMap k Φ c)) 0 := fun v => by
    by_cases fatou_component : v ∈ S
    · obtain ⟨c, hc, h⟩ := (hS v).1 fatou_component
      have h1 := (v.le_valuation_iff_int (kernel_nonzero c)).1 h
      have h2 := (v.le_valuation_iff_int height_of_finite_family_nonneg).1 (valuation_shift_implies_zero_valuation h)
      rw [if_pos fatou_component, Finset.sum_eq_single_of_mem c hc fun c' _ e => hmax v c' fun h' => e (valuation_shift_uniqueness h' h),
        add_order_eq_n hD h_diff_det v c (by omega)]
      omega
    · rw [if_neg fatou_component, Finset.sum_eq_zero fun c hc => hmax v c fun h => fatou_component ((hS v).2 ⟨c, hc, h⟩)]
      by_cases h0 : v.valuation_bound_by_exp t 0
      · have h1 := (v.le_valuation_iff_int height_of_finite_family_nonneg).1 h0
        have h2 : v.derivation_from_valuation D = 0 := by_contra fun h => fatou_component ((hS v).2 ⟨_, hC v h, hr v h0⟩)
        omega
      · have h1 := add_order_eq_n hD h_diff_det v 0
        have h2 := degree_bound_eq_3 v
        rw [v.le_valuation_iff_int height_of_finite_family_nonneg] at h0
        rw [map_zero, sub_zero] at h1
        omega
  obtain ⟨T, analytic_approx, iterated_tower_bounds_2, implies_chain_step⟩ : ∃ T : Finset (surjective_valuation_structure k Φ), S ⊆ T ∧ (∀ v : surjective_valuation_structure k Φ, v.derivation_from_valuation D ≠ 0 → v ∈ T) ∧
      ∀ v : surjective_valuation_structure k Φ, v.to_fin_conversion t ≠ 0 → v ∈ T :=
    ⟨S ∪ ((finite_nonzero_derivations_on_valuations D).toFinset ∪ (nonzero_valuation_set_finite t).toFinset), Finset.subset_union_left,
      fun v h => Finset.mem_union_right _ (Finset.mem_union_left _ ((finite_nonzero_derivations_on_valuations D).mem_toFinset.2 h)),
      fun v h => Finset.mem_union_right _ (Finset.mem_union_right _ ((nonzero_valuation_set_finite t).mem_toFinset.2 h))⟩
  have e1 := finsum_neg_val_eq (k := k) t
  rw [finsum_eq_sum_of_support_subset _ (s := T) fun v fatou_component => implies_chain_step v fun h => fatou_component (by simp [h])] at e1
  have e2 : ∀ c ∈ C, ∑ v ∈ T, max (v.to_fin_conversion (t - algebraMap k Φ c)) 0 = max_fiber_cardinality k t := fun c hc => by
    rw [← valuation_invariant_under_constant_shift_transcendental_derivation_valuation_2 t c, ← finsupp_sum_valuation_equals_degree, finsum_eq_sum_of_support_subset _ (s := T) fun v fatou_component =>
      analytic_approx ((hS v).2 ⟨c, hc, by_contra fun h => fatou_component (hmax v c h)⟩)]
  rw [conductor_as_sum_of_valuations hD, finsum_eq_sum_of_support_subset _ (s := T) iterated_tower_bounds_2, Finset.sum_congr rfl fun v _ => key v,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, Finset.sum_comm, Finset.sum_congr rfl e2,
    Finset.sum_ite_mem, Finset.inter_eq_right.2 analytic_approx]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

end E291425
