import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality
import Proofs.galois_unit_homomorphism
import Proofs.galois_unit_group_bounds
import Proofs.congruence_unit_subgroup
import Proofs.ramification_ideal_bounds
import Proofs.permutation_action_invariants
import Proofs.neumann_series_quotients
import Proofs.endomorphism_subgroup_transfer

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma maximal_ideal_ne_bot_galois_divisor_group (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)

private noncomputable def height_one_spectrum_of_maximal (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, maximal_ideal_ne_bot_galois_divisor_group Q hQ⟩

private lemma unit_in_zero_ball_has_val_one (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ congruence_unit_subgroup M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [unit_membership_in_congruence_subgroup] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3

private lemma all_val_one_implies_torsion_unit (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ image_of_oeM_units M := by
  have boolean_component_weight : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (boolean_component_weight v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha

private lemma torsion_unit_has_val_one (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ image_of_oeM_units M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u

omit [NumberField K] [IsGalois K M] in
private lemma galois_equivariance_int_valuation (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]

omit [NumberField K] [IsGalois K M] in
private lemma galois_equivariance_valuation (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (galois_unit_homomorphism K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((galois_unit_homomorphism K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, galois_equivariance_int_valuation σ v w hw a, galois_equivariance_int_valuation σ v w hw b]

private lemma add_subgroup_finite_index {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have valuation_bound_submodule_2 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) valuation_bound_submodule_2
      have h2 := Int.emod_lt (f x) valuation_bound_submodule_2
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) valuation_bound_submodule_2
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma add_monoid_end_iso_invariant {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (alg_equiv_2 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = alg_equiv_2 (e a)) :
    (finite_kernel_image_at_n σA n ↔ finite_kernel_image_at_n alg_equiv_2 n) ∧ rational_cardinality_ratio σA n = rational_cardinality_ratio alg_equiv_2 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := equivariant_endo_quotient_iso σA alg_equiv_2 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold rational_cardinality_ratio
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private lemma equivariant_lift_to_generated (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have h_log_height_nonneg_2 : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (maximal_ideal_ne_bot_galois_divisor_group Q hQ)
  obtain ⟨k, hk, house_pow_le_pow_house⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, h_log_height_nonneg_2⟩)).exists_pow_eq_one
  have h_top_le_preimage : Q ^ k ≠ ⊥ := pow_ne_zero k (maximal_ideal_ne_bot_galois_divisor_group Q hQ)
  have q_pow_nonzero_div : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero h_top_le_preimage
  have left_kernel_of_one_minus_eps : (⟨Q ^ k, q_pow_nonzero_div⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, h_log_height_nonneg_2⟩ ^ k :=
    Subtype.ext (by simp)
  have main_conjunction_third_group_holds : ClassGroup.mk0 (⟨Q ^ k, q_pow_nonzero_div⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [left_kernel_of_one_minus_eps, map_pow, house_pow_le_pow_house]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff q_pow_nonzero_div).1 main_conjunction_third_group_holds).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply h_top_le_preimage
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' kernel_nonzero_2 hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact kernel_nonzero_2 (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm

private abbrev maximal_ideals_over_finset (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma galois_preserves_maximality (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

private lemma galois_fixes_contraction (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

omit [NumberField K] [IsGalois K M] in
private lemma maximal_ideals_over_finset_finite (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (maximal_ideals_over_finset K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, h_q_lt_two_pow⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) h_q_lt_two_pow ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype

private lemma ramification_index_divides_degree (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    fiber_cardinality_over_ideal K M p ∣ Module.finrank K M := by
  have h_set_eq_singleton : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : fiber_cardinality_over_ideal K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [fiber_cardinality_over_ideal, ← h_set_eq_singleton, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl

private noncomputable def gal_action_on_prime_ideals_perm (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (maximal_ideals_over_finset K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, galois_preserves_maximality σ⁻¹ Q.1 Q.2.1, by rw [galois_fixes_contraction]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, galois_preserves_maximality σ Q.1 Q.2.1, by rw [galois_fixes_contraction]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)

private lemma gal_action_perm_power (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : maximal_ideals_over_finset K M S) :
    ((gal_action_on_prime_ideals_perm S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

theorem product_formula_finrank (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    finite_kernel_image_at_n (endomorphism_on_additive_quotient (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (image_of_oeM_units M) (galAction_preserves_S_unit_group S σ)
        (galAction_preserves_integral_units σ)) (Module.finrank K M) ∧
      rational_cardinality_ratio (endomorphism_on_additive_quotient (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (image_of_oeM_units M) (galAction_preserves_S_unit_group S σ)
        (galAction_preserves_integral_units σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / fiber_cardinality_over_ideal K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (maximal_ideals_over_finset K M S) := maximal_ideals_over_finset_finite S hS
  have : Fintype (maximal_ideals_over_finset K M S) := Fintype.ofFinite _
  have existence_of_differentiable_determinant_function : ∀ Q : maximal_ideals_over_finset K M S, (image_of_oeM_units M).subgroupOf (unit_group_avoiding_ideals K M S) ≤
      ((height_one_spectrum_of_maximal Q.1 Q.2.1).valuationOfNeZero.comp (unit_group_avoiding_ideals K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact torsion_unit_has_val_one _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : maximal_ideals_over_finset K M S → (unit_group_avoiding_ideals K M S ⧸ (image_of_oeM_units M).subgroupOf (unit_group_avoiding_ideals K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (existence_of_differentiable_determinant_function Q)
  let F : Additive (unit_group_avoiding_ideals K M S ⧸ (image_of_oeM_units M).subgroupOf (unit_group_avoiding_ideals K M S)) →+
      (maximal_ideals_over_finset K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have h_inj_on : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply all_val_one_implies_torsion_unit
    intro v
    by_cases h_mem_set_3 : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, h_mem_set_3⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [unit_group_avoiding_ideals, Subgroup.mem_iInf] at hy2
      exact unit_in_zero_ball_has_val_one v _ (hy2 v.asIdeal ⟨v.isMaximal, h_mem_set_3⟩)
  have hequiv : ∀ q, F (endomorphism_on_additive_quotient (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (image_of_oeM_units M)
      (galAction_preserves_S_unit_group S σ) (galAction_preserves_integral_units σ) q) = permutation_action_on_functions (gal_action_on_prime_ideals_perm S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (galois_equivariance_valuation σ (height_one_spectrum_of_maximal (σ⁻¹ • Q.1) (galois_preserves_maximality σ⁻¹ Q.1 Q.2.1))
      (height_one_spectrum_of_maximal Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  have hR : ∀ f ∈ F.range, permutation_action_on_functions (gal_action_on_prime_ideals_perm S σ) f ∈ F.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective h_inj_on
  have he : ∀ a, e (endomorphism_on_additive_quotient (galois_unit_homomorphism K M σ) (unit_group_avoiding_ideals K M S) (image_of_oeM_units M)
      (galAction_preserves_S_unit_group S σ) (galAction_preserves_integral_units σ) a) =
        restrict_endomorphism_to_subgroup_galois_divisor_group (permutation_action_on_functions (gal_action_on_prime_ideals_perm S σ)) F.range hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : F.range.FiniteIndex := by
    choose a ha0 h_log_deriv h_gen using fun Q : maximal_ideals_over_finset K M S => equivariant_lift_to_generated Q.1 Q.2.1
    have kernel_nonzero_2 : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : maximal_ideals_over_finset K M S → Mˣ := fun Q => Units.mk0 _ (kernel_nonzero_2 Q)
    have h_det_bound_4 : ∀ (Q : maximal_ideals_over_finset K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v boolean_component_weight
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (h_gen Q v.asIdeal v.isPrime boolean_component_weight)
    have h_filtration_preserved : ∀ Q : maximal_ideals_over_finset K M S, (height_one_spectrum_of_maximal Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (height_one_spectrum_of_maximal Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (h_log_deriv Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have cc_mul_w2_in : ∀ Q, u Q ∈ unit_group_avoiding_ideals K M S := by
      intro Q
      simp only [unit_group_avoiding_ideals, Subgroup.mem_iInf]
      rintro Q' ⟨h_nat_degree_2, mem_erase_right⟩
      have hne' : Q' ≠ Q.1 := fun h => mem_erase_right (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, h_gen Q Q' h_nat_degree_2.isPrime hne',
        (Ideal.ne_top_iff_one _).1 h_nat_degree_2.ne_top, by simp [u], by simp⟩
    let c : maximal_ideals_over_finset K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((height_one_spectrum_of_maximal Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine add_subgroup_finite_index F.range c (fun Q h => h_filtration_preserved Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, cc_mul_w2_in Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (h_det_bound_4 Q (height_one_spectrum_of_maximal Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : maximal_ideals_over_finset K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (gal_action_on_prime_ideals_perm S σ Q) = c' Q := fun Q => Subtype.ext (galois_fixes_contraction σ⁻¹ Q.1)
  have h_pi_pow_ne_zero : gal_action_on_prime_ideals_perm S σ ^ Module.finrank K M = 1 := by
    have nonunit_preservation : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [gal_action_perm_power, inv_pow, nonunit_preservation, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, p_eq_maximal_ideal, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, p_eq_maximal_ideal, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have h_valuation_filtration : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (gal_action_on_prime_ideals_perm S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have h_nonvanish : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 h_nonvanish)
    exact ⟨i, Subtype.ext (by rw [gal_action_perm_power, hi, hτ])⟩
  have last_component_7 : ∀ p : S, Nat.card {Q : maximal_ideals_over_finset K M S // c' Q = p} = fiber_cardinality_over_ideal K M p.1 := by
    intro p
    rw [fiber_cardinality_over_ideal]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨h_det_eq_3, h_finite_dim_5, h_q_exists⟩ := permutation_determinant_formula (gal_action_on_prime_ideals_perm S σ) (Module.finrank K M) hn h_pi_pow_ne_zero c' hc'
    hsurj h_valuation_filtration
  have power_subgroup_transfer := end_power_subgroup_transfer (permutation_action_on_functions (gal_action_on_prime_ideals_perm S σ)) (Module.finrank K M) h_det_eq_3 F.range
    (restrict_endomorphism_to_subgroup_galois_divisor_group (permutation_action_on_functions (gal_action_on_prime_ideals_perm S σ)) F.range hR) (fun _ => rfl)
  have hcong := add_monoid_end_iso_invariant _ _ (Module.finrank K M) e he
  refine ⟨hcong.1.2 (power_subgroup_transfer.1.2 h_finite_dim_5), ?_⟩
  rw [hcong.2, power_subgroup_transfer.2, h_q_exists, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [last_component_7 p, Nat.cast_div (ramification_index_divides_degree p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (ramification_index_bounds (M := M) p.1 hp).1; omega)).ne'

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
