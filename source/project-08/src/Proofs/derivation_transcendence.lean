module
public import Proofs.wronskian_bracket_expansion

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial

section section_start_13

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private lemma derivation_quotient_product_rule (D : Derivation k K K) {u : K} (h_dual_deriv_2 : D u ≠ 0) (g : K) :
    D (u * g) / D u = g + u * (D g / D u) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private lemma derivation_quotient_rule_heights_valuations_kahler (D : Derivation k K K) (r : K) {h : K} (h0 : h ≠ 0) :
    D (r / h) = h⁻¹ * (D r - r / h * D h) := by
  have e := D.leibniz (r / h) h
  rw [div_mul_cancel₀ r h0, smul_eq_mul, smul_eq_mul] at e
  rw [e, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

private theorem derivation_divisibility_criterion (D : Derivation k K K) (O : Subring K) (S : Set K) (u : K)
    (hu : u ∈ O) (h_dual_deriv_2 : D u ≠ 0) (comap_witness : S ⊆ O)
    (hgen : ∀ f ∈ O, ∃ r ∈ S, ∃ h ∈ S, h ≠ 0 ∧ h⁻¹ ∈ O ∧ f = r / h)
    (hres : ∀ r ∈ S, ∃ q : k[X], (∃ g ∈ O, aeval r q = u * g) ∧ aeval r (derivative q) ≠ 0 ∧
      (aeval r (derivative q))⁻¹ ∈ O)
    (hbound : ∃ N : ℕ, ∀ f ∈ O, u ^ N * (D f / D u) ∈ O) : ∀ f ∈ O, D f / D u ∈ O := by
  obtain ⟨N, hN⟩ := hbound
  have step : ∀ n : ℕ, (∀ f ∈ O, u ^ (n + 1) * (D f / D u) ∈ O) →
      ∀ f ∈ O, u ^ n * (D f / D u) ∈ O := by
    intro n hn
    have hS : ∀ r ∈ S, u ^ n * (D r / D u) ∈ O := by
      intro r hr
      obtain ⟨q, ⟨g, hg, denominator_exists⟩, zero_character_bounded_denominator, h_ratio_in_o⟩ := hres r hr
      have h2 := derivation_quotient_product_rule D h_dual_deriv_2 g
      rw [← denominator_exists, Derivation.map_aeval, smul_eq_mul] at h2
      have e : u ^ n * (D r / D u) =
          (aeval r (derivative q))⁻¹ * (u ^ n * g + u ^ (n + 1) * (D g / D u)) := by
        have e2 : u ^ n * g + u ^ (n + 1) * (D g / D u) =
            u ^ n * (aeval r (derivative q) * D r / D u) := by
          rw [h2]; ring
        rw [e2]
        field_simp
      rw [e]
      exact O.mul_mem h_ratio_in_o (O.add_mem (O.mul_mem (O.pow_mem hu n) hg) (hn g hg))
    intro f hf
    obtain ⟨r, hr, h, hh, h0, hinv, rfl⟩ := hgen f hf
    have e : u ^ n * (D (r / h) / D u) =
        h⁻¹ * (u ^ n * (D r / D u)) - r * h⁻¹ * h⁻¹ * (u ^ n * (D h / D u)) := by
      rw [derivation_quotient_rule_heights_valuations_kahler D r h0]
      field_simp
    rw [e]
    exact O.sub_mem (O.mul_mem hinv (hS r hr))
      (O.mul_mem (O.mul_mem (O.mul_mem (comap_witness hr) hinv) hinv) (hS h hh))
  have cubic_diophantine_bound_for_helper_fn : ∀ j : ℕ, ∀ f ∈ O, u ^ (N - j) * (D f / D u) ∈ O := by
    intro j
    induction j with
    | zero => simpa using hN
    | succ j ih =>
      rcases Nat.lt_or_ge j N with hj | hj
      · have e : N - j = N - (j + 1) + 1 := by omega
        rw [e] at ih
        exact step _ ih
      · have e : N - (j + 1) = N - j := by omega
        rw [e]
        exact ih
  intro f hf
  simpa using cubic_diophantine_bound_for_helper_fn N f hf

end section_start_13

section Closure
open Module IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem transcendental_is_basis (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) {t : K}
    (ht : Transcendental k t) :
    IsTranscendenceBasis k (fun _ : Unit => t) := by
  obtain ⟨⟨t₀, ht₀, hfin⟩, -⟩ := hK
  have hx₀ : AlgebraicIndependent k (fun _ : Unit => t₀) :=
    algebraicIndependent_unique_type_iff.mpr ht₀
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t₀)) K := by
    rw [Set.range_const]
    exact isAlgebraic_adjoin_iff_top.mp inferInstance
  have hb₀ : IsTranscendenceBasis k (fun _ : Unit => t₀) :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hx₀, halg⟩
  have hx : AlgebraicIndependent k (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  exact hx.isTranscendenceBasis_of_trdeg_le_of_finite hb₀.cardinalMk_eq_trdeg.symm.le

private theorem transcendental_finite_dimensional_heights_valuations_kahler (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) {t : K}
    (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have halg : Algebra.IsAlgebraic k⟮t⟯ K := by
    have := (transcendental_is_basis hK ht).isAlgebraic_field
    rwa [Set.range_const] at this
  obtain ⟨⟨t₀, -, hfin⟩, -⟩ := hK
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := k⟮t₀⟯) (M := K)
  set S : Set K := insert t₀ (Set.range s) with hS
  have h_finite_2 : S.Finite := (Set.finite_range s).insert t₀
  have hfd : FiniteDimensional k⟮t⟯ (adjoin k⟮t⟯ S) := by
    have := h_finite_2.to_subtype
    exact finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  have htop : adjoin k⟮t⟯ S = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    have hy : y ∈ Submodule.span k⟮t₀⟯ (Set.range s) := by rw [hs]; trivial
    have hsub : ∀ c : k⟮t₀⟯, (c : K) ∈ adjoin k⟮t⟯ S := by
      intro c
      refine adjoin_induction (F := k) (s := {t₀}) (p := fun x _ => x ∈ adjoin k⟮t⟯ S)
        ?_ ?_ ?_ ?_ ?_ c.2
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        exact subset_adjoin _ _ (hx ▸ Set.mem_insert _ _)
      · intro x
        rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K]
        exact IntermediateField.algebraMap_mem _ _
      · intro x y _ _ hx hy; exact add_mem hx hy
      · intro x _ hx; exact inv_mem hx
      · intro x y _ _ hx hy; exact mul_mem hx hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact subset_adjoin _ _ (Set.mem_insert_of_mem _ hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => rw [Algebra.smul_def]; exact mul_mem (hsub c) hx
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := k⟮t⟯) (E := K)).toLinearEquiv.finiteDimensional

private theorem inverse_transcendental_not_integral {t : K} (ht : Transcendental k t) :
    ¬ IsIntegral (Algebra.adjoin k {t}) t⁻¹ := by
  intro hint
  have e := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have hmem : t⁻¹ ∈ k⟮t⟯ := inv_mem (mem_adjoin_simple_self k t)
  have hint' : IsIntegral (Algebra.adjoin k {t}) (⟨t⁻¹, hmem⟩ : k⟮t⟯) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k {t}) k⟮t⟯ K)
      (algebraMap k⟮t⟯ K).injective).mp hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have hy2 : (y : K) ∈ (aeval t : k[X] →ₐ[k] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
  obtain ⟨g, hg⟩ := hy2
  change aeval t g = (y : K) at hg
  have hy' : (y : K) = t⁻¹ := congrArg Subtype.val hy
  have bounded_integral_power_and_root : aeval t (X * g - 1) = 0 := by
    rw [map_sub, map_mul, aeval_X, map_one, hg, hy', mul_inv_cancel₀ ht.ne_zero, sub_self]
  have h0 : X * g - 1 = 0 := by
    by_contra kernel_nonzero
    exact ht ⟨_, kernel_nonzero, bounded_integral_power_and_root⟩
  simpa using congrArg (coeff · 0) h0

private theorem dedekind_ring_from_integral_module [CharZero k] (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) {t : K}
    (ht : Transcendental k t) {m : ℕ} (ω : Fin (m + 1) → K)
    (hω : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔
      ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) :
    ∃ R : Subalgebra k K, (∀ f : K, f ∈ R ↔ IsIntegral (Algebra.adjoin k {t}) f) ∧
      IsDedekindDomain R ∧ IsFractionRing R K ∧ Algebra.FiniteType k R ∧
      ∀ p : Ideal R, p.IsMaximal → p ≠ ⊥ := by
  classical
  set A := Algebra.adjoin k {t}
  have e := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : FiniteDimensional k⟮t⟯ K := transcendental_finite_dimensional_heights_valuations_kahler hK ht
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h_valuation_elem : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A k⟮t⟯ K
  have fraction_surj : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K
  refine ⟨(integralClosure A K).restrictScalars k, fun f => Iff.rfl, h_valuation_elem, fraction_surj, ?_, ?_⟩
  · rw [← Subalgebra.fg_iff_finiteType]
    refine ⟨insert t (Finset.univ.image ω), ?_⟩
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro x hx
      rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      rcases hx with rfl | ⟨l, rfl⟩
      · exact isIntegral_algebraMap (R := A) (x := (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : A))
      · exact (hω _).mpr ⟨fun l' => if l' = l then 1 else 0, by
          simp [apply_ite (aeval t), ite_mul]⟩
    · intro f hf
      obtain ⟨c, rfl⟩ := (hω f).mp hf
      refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
      · exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
          (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
          (Polynomial.aeval_mem_adjoin_singleton k t)
      · exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  · rintro p hp rfl
    have subfield_membership : IsField ((integralClosure A K).restrictScalars k) :=
      Ring.isField_iff_maximal_bot.mpr hp
    have log_bound_4 : t ∈ (integralClosure A K).restrictScalars k :=
      isIntegral_algebraMap (R := A) (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : A))
    obtain ⟨b, hb⟩ := subfield_membership.mul_inv_cancel (a := ⟨t, log_bound_4⟩)
      (by intro h; exact ht.ne_zero (congrArg Subtype.val h))
    have hbt : (b : K) = t⁻¹ :=
      (inv_eq_of_mul_eq_one_right (congrArg Subtype.val hb)).symm
    exact inverse_transcendental_not_integral ht (hbt ▸ b.2)

end Closure

section theory_with_continuous_lub

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

private lemma localization_subalgebra_membership {A : Type} [CommRing A] [Algebra A K] [IsFractionRing A K]
    (S : Submonoid A) (hS : S ≤ nonZeroDivisors A) (x : K) :
    x ∈ Localization.subalgebra.ofField K S hS ↔
      ∃ (a s : A) (_ : s ∈ S), x = algebraMap A K a * (algebraMap A K s)⁻¹ := Iff.rfl

private theorem valuation_subring_existence_heights_valuations_kahler (R : Subalgebra k K) [IsDedekindDomain R]
    [IsFractionRing R K]
    [Algebra.FiniteType k R] (p : Ideal R) [p.IsMaximal] (hp : p ≠ ⊥) :
    ∃ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) ∧ (∀ r : R, (r : K) ∈ O) ∧
      (∀ h : R, h ∉ p → (h : K)⁻¹ ∈ O) ∧ (∀ f ∈ O, ∃ r h : R, h ∉ p ∧ f = r / h) ∧
      ∃ u ∈ O, u ≠ 0 ∧ u⁻¹ ∉ O ∧ (∀ f ∈ O, f⁻¹ ∉ O → ∃ g ∈ O, f = u * g) ∧
        (∀ x : K, ∃ N : ℕ, u ^ N * x ∈ O) ∧
        ∀ r : R, ∃ q : k[X], (∃ g ∈ O, aeval (r : K) q = u * g) ∧ aeval (r : K) (derivative q) ≠ 0 ∧
          (aeval (r : K) (derivative q))⁻¹ ∈ O := by
  have hS : p.primeCompl ≤ nonZeroDivisors R := Ideal.primeCompl_le_nonZeroDivisors p
  set L := Localization.subalgebra.ofField K p.primeCompl hS with hL
  have : IsLocalization.AtPrime L p := Localization.subalgebra.isLocalization_ofField K _ hS
  have : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp L
  have hcoe : ∀ r : R, ((algebraMap R L r : L) : K) = (r : K) := fun r => rfl
  have hr_applied : ∀ r : R, (r : K) ∈ L := fun r => (algebraMap R L r).2
  let O : ValuationSubring K :=
    { L.toSubring with
      mem_or_inv_mem' := fun x => by
        rcases ValuationRing.isInteger_or_isInteger L x with ⟨y, hy⟩ | ⟨y, hy⟩
        · exact Or.inl (hy ▸ y.2)
        · exact Or.inr (hy ▸ y.2) }
  have hO : ∀ x : K, x ∈ O ↔ x ∈ L := fun x => Iff.rfl
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible L
  have hmax : IsLocalRing.maximalIdeal L = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have log_height_division_bound : ∀ y : L, ¬ IsUnit y → ∃ g : L, y = ϖ * g := by
    intro y hy
    have : y ∈ Ideal.span {ϖ} := hmax ▸ (IsLocalRing.mem_maximalIdeal y).2 hy
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨g, by rw [← hg, mul_comm]⟩
  have hinv : ∀ h : R, h ∉ p → (h : K)⁻¹ ∈ O := by
    intro h hh
    rw [hO, hL, localization_subalgebra_membership]
    exact ⟨1, h, hh, by simp⟩
  have h_varpi_ne_zero : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  refine ⟨O, fun c => ?_, fun r => hr_applied r, hinv, fun f hf => ?_, (ϖ : K), ϖ.2, h_varpi_ne_zero, ?_, ?_, ?_, ?_⟩
  · rw [hO]
    simpa using hr_applied (algebraMap k R c)
  · rw [hO, hL, localization_subalgebra_membership] at hf
    obtain ⟨a, s, hs, rfl⟩ := hf
    exact ⟨a, s, hs, by rw [div_eq_mul_inv]; rfl⟩
  · intro h
    apply hϖ.not_isUnit
    exact ⟨⟨ϖ, ⟨(ϖ : K)⁻¹, h⟩, Subtype.ext (by simp [h_varpi_ne_zero]), Subtype.ext (by simp [h_varpi_ne_zero])⟩, rfl⟩
  · intro f hf hf'
    obtain ⟨g, hg⟩ := log_height_division_bound ⟨f, hf⟩ fun hu => hf' (by
      obtain ⟨v, boolean_component_weight⟩ := hu
      have hfv : f = ((v : L) : K) := by rw [boolean_component_weight]
      have nat_abs_bound : ((v : L) : K) * (((v⁻¹ : Lˣ) : L) : K) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      have : f⁻¹ = ((v⁻¹ : Lˣ) : L) := by
        rw [hfv]
        exact (eq_inv_of_mul_eq_one_right nat_abs_bound).symm
      exact this ▸ (((v⁻¹ : Lˣ) : L)).2)
    exact ⟨g, g.2, by simpa using congrArg Subtype.val hg⟩
  · intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := L) x
    have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
    obtain ⟨n, v, boolean_component_weight⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible corollary_Q hϖ
    refine ⟨n, ?_⟩
    have nat_abs_bound : ((v : L) : K) * (((v⁻¹ : Lˣ) : L) : K) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
    have : (ϖ : K) ^ n * (algebraMap L K a / algebraMap L K b) =
        ((a * ((v⁻¹ : Lˣ) : L) : L) : K) := by
      change (ϖ : K) ^ n * ((a : K) / (b : K)) = _
      rw [boolean_component_weight, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]
      have cons_le_sum_pairs : ((v : L) : K) ≠ 0 := fun h => by simp [h] at nat_abs_bound
      rw [eq_inv_of_mul_eq_one_right nat_abs_bound]
      field_simp
    rw [this]
    exact Subtype.property _
  · intro r
    let F := R ⧸ p
    let _ : Field F := Ideal.Quotient.field p
    have : Algebra.FiniteType k F :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p)
        (Ideal.Quotient.mkₐ_surjective k p)
    have : Module.Finite k F := finite_of_finite_type_of_isJacobsonRing k F
    have hint : IsIntegral k (Ideal.Quotient.mk p r) := Algebra.IsIntegral.isIntegral _
    set q := minpoly k (Ideal.Quotient.mk p r)
    have hsep : q.Separable := (minpoly.irreducible hint).separable
    have main_conjunction_third_group_holds : ∀ P : k[X], Ideal.Quotient.mk p (aeval r P) = aeval (Ideal.Quotient.mk p r) P := by
      intro P
      rw [← Ideal.Quotient.mkₐ_eq_mk k, Polynomial.aeval_algHom_apply]
    have hq : aeval r q ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, main_conjunction_third_group_holds]
      exact minpoly.aeval k _
    have hq' : aeval r (derivative q) ∉ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, main_conjunction_third_group_holds]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval k _)
    have complex_sign_to_zmod2 : ∀ P : k[X], aeval (r : K) P = ((aeval r P : R) : K) := fun P =>
      Polynomial.aeval_algHom_apply R.val r P
    refine ⟨q, ?_, ?_, ?_⟩
    · have norm_sq_eq_2 : ¬ IsUnit (algebraMap R L (aeval r q)) := by
        rw [IsLocalization.AtPrime.isUnit_to_map_iff L p]
        exact fun h => h hq
      obtain ⟨g, hg⟩ := log_height_division_bound _ norm_sq_eq_2
      refine ⟨g, g.2, ?_⟩
      rw [complex_sign_to_zmod2, ← hcoe, hg, Subalgebra.coe_mul]
    · rw [complex_sign_to_zmod2]
      intro h
      exact hq' (by rw [show aeval r (derivative q) = 0 from Subtype.ext h]; exact p.zero_mem)
    · rw [complex_sign_to_zmod2]
      exact hinv _ hq'

end theory_with_continuous_lub

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem span_triple_product_closure {ι : Type} (O : ValuationSubring K) (e : ι → K)
    {x y z : K} (hx : x ∈ Submodule.span O (Set.range e)) (hy : y ∈ Submodule.span O (Set.range e))
    (hz : z ∈ Submodule.span O (Set.range e)) :
    x * y * z ∈ Submodule.span O (Set.range (triple_product_heights_valuations_kahler e)) := by
  have h := Submodule.mul_mem_mul (Submodule.mul_mem_mul hx hy) hz
  rw [Submodule.span_mul_span, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  exact ⟨(i, j, l), rfl⟩

theorem wronskian_expansion_main_result : wronskian_expansion_property := by
  intro k K _ _ _ _ t m ω D s s' hK ht h_diff_det_2 hω hs hs'
  set e : Option (Fin (m + 1)) → K := fun j => j.elim 1 fun l' => D (ω l') with he
  obtain ⟨R, hR, h_closure, h_intro_25, h_obtain_2, hbot⟩ := dedekind_ring_from_integral_module hK ht ω hω
  have h_coeff_bounded_2 : ∀ q : k[X], aeval t q ∈ R := fun q => (hR _).2 (by
    have hq : aeval t q ∈ Algebra.adjoin k {t} := Polynomial.aeval_mem_adjoin_singleton k t
    exact isIntegral_algebraMap (x := (⟨_, hq⟩ : Algebra.adjoin k {t})))
  have h_tau_2 : ∀ l, ω l ∈ R := fun l => (hR _).2 ((hω _).2 ⟨Pi.single l 1, by
    simp [Pi.single_apply]⟩)
  have coproduct_pair_prop : ∀ O : ValuationSubring K, (∀ r : R, (r : K) ∈ O) → ∀ r ∈ R,
      D r ∈ Submodule.span O (Set.range e) := by
    intro O h_o_exists r hr
    obtain ⟨c, rfl⟩ := (hω r).1 ((hR r).1 hr)
    have hmem : ∀ x ∈ O, ∀ j, x * e j ∈ Submodule.span O (Set.range e) := fun x hx j =>
      Submodule.smul_mem _ (⟨x, hx⟩ : O) (Submodule.subset_span ⟨j, rfl⟩)
    rw [map_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    have h1 := hmem _ (h_o_exists ⟨_, h_coeff_bounded_2 (c l)⟩) (some l)
    have h2 := hmem _ (mul_mem (h_o_exists ⟨_, h_tau_2 l⟩) (h_o_exists ⟨_, h_coeff_bounded_2 (derivative (c l))⟩)) none
    have h3 : D (aeval t (c l) * ω l) =
        aeval t (c l) * e (some l) + ω l * aeval t (derivative (c l)) * e none := by
      simp [e, Derivation.leibniz, Derivation.map_aeval, h_diff_det_2]
    rw [h3]
    exact Submodule.add_mem _ h1 h2
  have := h_closure
  have := h_intro_25
  have := h_obtain_2
  set constant_x_pow_p_minus_1 := triple_product_heights_valuations_kahler e with htp
  set special_element_condition_special_element_closure_congruence := s * D s' - s' * D s with hWr
  suffices hW : special_element_condition_special_element_closure_congruence ∈ Submodule.span R (Set.range constant_x_pow_p_minus_1) by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hW
    choose c hc using fun i => (hω (a i)).1 ((hR _).1 (a i).2)
    refine ⟨fun l i => c i l, ?_⟩
    rw [← ha]
    simp only [Subalgebra.smul_def, smul_eq_mul, hc, Finset.sum_mul]
    rw [Finset.sum_comm]
  by_contra hW
  set M := Submodule.span R (Set.range constant_x_pow_p_minus_1) with hM
  let I : Ideal R := M.comap (LinearMap.toSpanSingleton R K special_element_condition_special_element_closure_congruence)
  have hI : I ≠ ⊤ := by
    intro h
    apply hW
    have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
    simpa [I] using h1
  obtain ⟨p, pm_intertwining, hIp⟩ := Ideal.exists_le_maximal I hI
  have := pm_intertwining
  obtain ⟨O, h_valuation_le_one, h_o_exists, hinv, hgen, u, h_u_good, hu0, u_inv_in_o, log_height_division_bound, continuous_on_ball, hres⟩ :=
    valuation_subring_existence_heights_valuations_kahler R p (hbot p pm_intertwining)
  suffices hloc : ∃ h : R, h ∉ p ∧ (h : K) * special_element_condition_special_element_closure_congruence ∈ M by
    obtain ⟨h, hp, hh⟩ := hloc
    exact hp (hIp (by simpa [I, Subalgebra.smul_def] using hh))
  have kernel_nonzero : ∀ h : R, h ∉ p → (h : K) ≠ 0 := fun h hp h0 => hp (by
    have : h = 0 := Subtype.ext h0
    rw [this]
    exact p.zero_mem)
  have t_in_o : t ∈ O := by simpa using h_o_exists ⟨_, h_coeff_bounded_2 X⟩
  have h_w_bound_2 : 1 + t * u ∈ O := add_mem (one_mem O) (mul_mem t_in_o h_u_good)
  obtain ⟨v, w, h_w_in_o, hw0, h_inv_in_o_3, hvw, h_etale_chart⟩ : ∃ v w : K, w ∈ O ∧ w ≠ 0 ∧ w⁻¹ ∈ O ∧ v = u * w ∧
      D v ≠ 0 := by
    by_cases h : D u = 0
    · have hw0 : 1 + t * u ≠ 0 := by
        intro h0
        apply u_inv_in_o
        have : u⁻¹ = -t := by
          field_simp
          linear_combination h0
        rw [this]
        exact neg_mem t_in_o
      refine ⟨u * (1 + t * u), 1 + t * u, h_w_bound_2, hw0, ?_, rfl, ?_⟩
      · by_contra hc
        obtain ⟨g, hg, hgu⟩ := log_height_division_bound _ h_w_bound_2 hc
        apply u_inv_in_o
        have : u⁻¹ = g - t := by
          field_simp
          linear_combination hgu
        rw [this]
        exact sub_mem hg t_in_o
      · simp [Derivation.leibniz, h, h_diff_det_2, hu0]
    · exact ⟨u, 1, (one_mem O), one_ne_zero, by simp, by ring, h⟩
  have h_val_psi_iff : v ∈ O := hvw ▸ mul_mem h_u_good h_w_in_o
  have h_exists_poly_2 : ∀ r : R, ∃ q : k[X], (∃ g ∈ O, aeval (r : K) q = v * g) ∧
      aeval (r : K) (derivative q) ≠ 0 ∧ (aeval (r : K) (derivative q))⁻¹ ∈ O := by
    intro r
    obtain ⟨q, ⟨g, hg, denominator_exists⟩, h1, h2⟩ := hres r
    refine ⟨q, ⟨w⁻¹ * g, mul_mem h_inv_in_o_3 hg, ?_⟩, h1, h2⟩
    rw [denominator_exists, hvw]
    field_simp
  have v_power_x_in_o : ∀ x : K, ∃ N : ℕ, v ^ N * x ∈ O := by
    intro x
    obtain ⟨N, hN⟩ := continuous_on_ball x
    refine ⟨N, ?_⟩
    have : v ^ N * x = w ^ N * (u ^ N * x) := by rw [hvw]; ring
    rw [this]
    exact mul_mem (pow_mem h_w_in_o N) hN
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ a ∈ O, ∀ x ∈ Submodule.span O (Set.range e),
      a * x ∈ Submodule.span O (Set.range e) := fun a ha x hx =>
    Submodule.smul_mem _ (⟨a, ha⟩ : O) hx
  have closed_under_d : ∀ f ∈ O, D f ∈ Submodule.span O (Set.range e) := by
    intro f hf
    obtain ⟨r, h, hp, rfl⟩ := hgen f hf
    have hi := hinv h hp
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc,
      ← mul_assoc]
    exact Submodule.sub_mem _
      (aeval_homogeneous_scaling_span_integrality_transcendence _ (mul_mem (pow_mem hi 2) (h_o_exists h)) _ (coproduct_pair_prop O h_o_exists _ r.2))
      (aeval_homogeneous_scaling_span_integrality_transcendence _ (mul_mem (pow_mem hi 2) (h_o_exists r)) _ (coproduct_pair_prop O h_o_exists _ h.2))
  have hbound : ∃ N : ℕ, ∀ f ∈ O, v ^ N * (D f / D v) ∈ O := by
    choose N hN using fun j => v_power_x_in_o (e j / D v)
    refine ⟨∑ j, N j, fun f hf => ?_⟩
    have key : ∀ x ∈ Submodule.span O (Set.range e), v ^ (∑ j, N j) * (x / D v) ∈ O := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        have hle : N j ≤ ∑ j, N j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have : v ^ (∑ j, N j) = v ^ (∑ j, N j - N j) * v ^ N j := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [this, mul_assoc]
        exact mul_mem (pow_mem h_val_psi_iff _) (hN j)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_div, mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        have : v ^ (∑ j, N j) * ((a • x) / D v) = a * (v ^ (∑ j, N j) * (x / D v)) := by
          rw [show a • x = (a : K) * x from rfl]
          ring
        rw [this]
        exact mul_mem a.2 hx
    exact key _ (closed_under_d f hf)
  have hδ : ∀ f ∈ O, D f / D v ∈ O := derivation_divisibility_criterion D O.toSubring {x | x ∈ R} v h_val_psi_iff h_etale_chart
    (fun x hx => h_o_exists ⟨x, hx⟩)
    (fun f hf => by
      obtain ⟨r, h, hp, rfl⟩ := hgen f hf
      exact ⟨r, r.2, h, h.2, kernel_nonzero h hp, hinv h hp, rfl⟩)
    (fun r hr => h_exists_poly_2 ⟨r, hr⟩) hbound
  have hreg : ∀ x : K, kaehler_differential_condition_heights_valuations_kahler k t x → x / D v ∈ O := by
    intro x hx
    have hx' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hx O) h_valuation_le_one
    have key := Submodule.span_induction
      (p := fun y _ => D.liftKaehlerDifferential y / D v ∈ O)
      (fun y hy => by
        obtain ⟨c, hc, u', hu', rfl⟩ := hy
        simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_div_assoc]
        exact mul_mem hc (hδ u' hu'))
      (by simp)
      (fun y z _ _ hy hz => by
        rw [map_add, add_div]
        exact add_mem hy hz)
      (fun a y _ hy => by
        rw [LinearMap.map_smul_of_tower, Algebra.smul_def, mul_div_assoc]
        exact mul_mem (h_valuation_le_one a) hy) hx'
    simpa [Derivation.liftKaehlerDifferential_comp_D, h_diff_det_2] using key
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s / D v := ⟨_, rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = s' / D v := ⟨_, rfl⟩
  have h_sigma_3 : σ ∈ O := hσ ▸ hreg s hs
  have sigma_in_ring : σ' ∈ O := hσ' ▸ hreg s' hs'
  have h_t_prop : special_element_condition_special_element_closure_congruence = (σ * (D σ' / D v) - σ' * (D σ / D v)) * (D v * D v * D v) := by
    have hs1 : s = σ * D v := by rw [hσ]; field_simp
    have pfaffian_as_determinant_of_submatrix : s' = σ' * D v := by rw [hσ']; field_simp
    rw [hWr, hs1, pfaffian_as_determinant_of_submatrix]
    simp only [Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have h_poly_ineq_2 := span_triple_product_closure O e (closed_under_d v h_val_psi_iff) (closed_under_d v h_val_psi_iff) (closed_under_d v h_val_psi_iff)
  have alg_map_in_oval : special_element_condition_special_element_closure_congruence ∈ Submodule.span O (Set.range constant_x_pow_p_minus_1) := by
    rw [h_t_prop]
    exact Submodule.smul_mem _ (⟨_, sub_mem (mul_mem h_sigma_3 (hδ σ' sigma_in_ring))
      (mul_mem sigma_in_ring (hδ σ h_sigma_3))⟩ : O) h_poly_ineq_2
  have hp1 : (1 : R) ∉ p := fun h1 => pm_intertwining.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have h_eval_lift_zero : ∀ x ∈ Submodule.span O (Set.range constant_x_pow_p_minus_1), ∃ h : R, h ∉ p ∧ (h : K) * x ∈ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, hp1, by simpa using Submodule.subset_span hx⟩
    | zero => exact ⟨1, hp1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨b, hb, hby⟩ := hy
      refine ⟨a * b, fun hab => (pm_intertwining.isPrime.mem_or_mem hab).elim ha hb, ?_⟩
      have : ((a * b : R) : K) * (x + y) = b • ((a : K) * x) + a • ((b : K) * y) := by
        simp only [Subalgebra.smul_def, smul_eq_mul, MulMemClass.coe_mul]
        ring
      rw [this]
      exact M.add_mem (M.smul_mem _ hax) (M.smul_mem _ hby)
    | smul c x _ hx =>
      obtain ⟨a, ha, hax⟩ := hx
      obtain ⟨r, h, hp, hc⟩ := hgen c c.2
      refine ⟨h * a, fun h_factor_nonzero => (pm_intertwining.isPrime.mem_or_mem h_factor_nonzero).elim hp ha, ?_⟩
      have : ((h * a : R) : K) * (c • x) = r • ((a : K) * x) := by
        rw [show c • x = (c : K) * x from rfl, hc, Subalgebra.smul_def, smul_eq_mul,
          MulMemClass.coe_mul]
        field_simp [kernel_nonzero h hp]
      rw [this]
      exact M.smul_mem _ hax
  exact h_eval_lift_zero special_element_condition_special_element_closure_congruence alg_map_in_oval
end Main

end valuation_height_bounds_4.heights_valuations_kahler
