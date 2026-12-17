import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace formally_unramified_valuation_decomposition

open IsLocalRing

theorem formally_unramified_prime_annihilator {k R : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.FormallyUnramified k R] (Q : Ideal R) [Q.IsPrime] {x : R} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x = 0 := by
  have := Algebra.FormallyUnramified.finite_of_free k (Localization.AtPrime Q)
  have hF : IsField (Localization.AtPrime Q) :=
    have := IsArtinianRing.of_finite k (Localization.AtPrime Q)
    have := Algebra.FormallyUnramified.isReduced_of_field k (Localization.AtPrime Q)
    IsArtinianRing.isField_of_isReduced_of_isLocalRing _
  have h0 : algebraMap R (Localization.AtPrime Q) x = 0 := by
    have hm : algebraMap R (Localization.AtPrime Q) x ∈
        maximalIdeal (Localization.AtPrime Q) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hx
    rw [isField_iff_maximalIdeal_eq.mp hF] at hm
    simpa using hm
  obtain ⟨⟨m, hm⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp h0
  exact ⟨m, hm, hm'⟩

theorem map_complement_finset {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] (J : Ideal B) [Algebra.FormallyUnramified O (B ⧸ J)]
    (Q : Ideal B) [Q.IsPrime] {x : B} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
  by_cases hI : J ⊔ (maximalIdeal O).map (algebraMap O B) ≤ Q
  · let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
    let S := B ⧸ J
    let R := S ⧸ (maximalIdeal O).map (algebraMap O S)
    let φ : B →+* R := (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk J)
    have hφ : Function.Surjective φ :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have existence_of_differentiable_determinant_function : ∀ y, φ y = 0 ↔ y ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
      intro y
      show Ideal.Quotient.mk _ (Ideal.Quotient.mk J y) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have : (maximalIdeal O).map (algebraMap O S) =
          ((maximalIdeal O).map (algebraMap O B)).map (Ideal.Quotient.mk J) := by
        rw [Ideal.map_map]; rfl
      rw [this, Ideal.mem_quotient_iff_mem_sup, sup_comm]
    have hk : RingHom.ker φ ≤ Q := fun y hy => hI ((existence_of_differentiable_determinant_function y).mp hy)
    have : (Q.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hk
    have : Algebra.FiniteType O R := Algebra.FiniteType.of_surjective
      ((Ideal.Quotient.mkₐ O _).comp (Ideal.Quotient.mkₐ O J))
      ((Ideal.Quotient.mkₐ_surjective O _).comp (Ideal.Quotient.mkₐ_surjective O J))
    have : Algebra.FiniteType (O ⧸ maximalIdeal O) R :=
      Algebra.FiniteType.of_restrictScalars_finiteType O _ R
    obtain ⟨t', ht', h0⟩ := formally_unramified_prime_annihilator (k := O ⧸ maximalIdeal O) (Q.map φ)
      (Ideal.mem_map_of_mem φ hx)
    obtain ⟨t, rfl⟩ := hφ t'
    refine ⟨t, fun h => ht' (Ideal.mem_map_of_mem φ h), (existence_of_differentiable_determinant_function _).mp ?_⟩
    rw [map_mul, h0]
  · obtain ⟨t, h_is_integral_6, h_subalgebra_incl⟩ := Set.not_subset.mp hI
    exact ⟨t, h_subalgebra_incl, Ideal.mul_mem_right x _ h_is_integral_6⟩

theorem unit_valuation_eq_one_formally_unramified_valuation_decomposition {K : Type} [Field K] {P : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ P)
    (h2 : x⁻¹ ∈ P) : P.valuation x = 1 := by
  have a1 := (P.valuation_le_one_iff x).mpr h1
  have a2 := (P.valuation_le_one_iff x⁻¹).mpr h2
  refine le_antisymm a1 (not_lt.mp fun h => ?_)
  have e : P.valuation x * P.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h3 : P.valuation x * P.valuation x⁻¹ ≤ P.valuation x :=
    mul_le_of_le_one_right zero_le a2
  rw [e] at h3
  exact absurd h (not_lt.mpr h3)

theorem mul_small_valuation_stays_small {K : Type} [Field K] {P : ValuationSubring K} {x y : K} (hx : x ∈ P)
    (hy : P.valuation y < 1) : P.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((P.valuation_le_one_iff x).mpr hx)) hy

theorem valuation_of_nonzero_integer_formally_unramified_valuation_decomposition (M : auxiliary_polynomial_system_height_bound_transcendence) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0) :
    P.valuation (algebraMap M.O M.K e) = 1 := by
  have coroot_commutes_with_other_e : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  refine unit_valuation_eq_one_formally_unramified_valuation_decomposition ((map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr coroot_commutes_with_other_e) (hP _) ?_
  rw [← map_inv₀]; exact hP _

def ideal_of_val_lt_one {M : auxiliary_polynomial_system_height_bound_transcendence} (P : ValuationSubring M.K) (A : Subalgebra M.O M.K)
    (h_sigma_3 : (A : Set M.K) ⊆ P) : Ideal A where
  carrier := {x | P.valuation x.1 < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    show P.valuation (x.1 + y.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show P.valuation (c.1 * x.1) < 1
    exact mul_small_valuation_stays_small (h_sigma_3 c.2) hx

def ideal_of_val_lt_one_via_rho {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ : pullback_context M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : good_chart_condition Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) : Ideal B where
  carrier := {x | Q.valuation (Γ.ρ ⟨x.1, hA.le (hBA x.2)⟩) < 1}
  zero_mem' := by
    show Q.valuation (Γ.ρ 0) < 1
    simp
  add_mem' {x y} hx hy := by
    show Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ + ⟨y.1, hA.le (hBA y.2)⟩)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Q.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show Q.valuation (Γ.ρ (⟨c.1, hA.le (hBA c.2)⟩ * ⟨x.1, hA.le (hBA x.2)⟩)) < 1
    rw [map_mul]
    have : Γ.ρ ⟨c.1, hA.le (hBA c.2)⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]; exact ⟨_, hBA c.2, rfl⟩
    exact mul_small_valuation_stays_small this hx

theorem valuation_bound_on_subalgebra {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ : pullback_context M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : good_chart_condition Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Q.valuation (Γ.ρ f) ≤ 1 := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact (Q.valuation_le_one_iff _).mpr this

instance prime_ideal_from_subalgebra {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ : pullback_context M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : good_chart_condition Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) :
    (ideal_of_val_lt_one_via_rho hA B hBA).IsPrime where
  ne_top' h := by
    have : (1 : B) ∈ ideal_of_val_lt_one_via_rho hA B hBA := h ▸ Submodule.mem_top
    change Q.valuation (Γ.ρ 1) < 1 at this
    simp at this
  mem_or_mem' {x y} h := by
    change Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ * ⟨y.1, hA.le (hBA y.2)⟩)) < 1 at h
    rw [map_mul, map_mul] at h
    by_contra hc
    push Not at hc
    have hx := le_antisymm (valuation_bound_on_subalgebra hA _ (hBA x.2)) (not_lt.mp hc.1)
    have hy := le_antisymm (valuation_bound_on_subalgebra hA _ (hBA y.2)) (not_lt.mp hc.2)
    change Q.valuation (Γ.ρ ⟨x.1, _⟩) = 1 at hx
    change Q.valuation (Γ.ρ ⟨y.1, _⟩) = 1 at hy
    rw [hx, hy, one_mul] at h
    exact lt_irrefl _ h

theorem rho_maps_into_valuation_subring {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ : pullback_context M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : good_chart_condition Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Γ.ρ f ∈ Q := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact this

theorem approx_scalar_family (M : auxiliary_polynomial_system_height_bound_transcendence) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0)
    {x : M.K} (hx : e • x ∈ P) : x ∈ P := by
  have coroot_commutes_with_other_e : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  have h1 : (algebraMap M.O M.K e)⁻¹ ∈ P := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]; exact hP _
  have h2 : algebraMap M.O M.K e ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr coroot_commutes_with_other_e
  have : x = (algebraMap M.O M.K e)⁻¹ * (e • x) := by
    rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [this]; exact P.mul_mem _ _ h1 hx

theorem formally_unramified_decomposition (b : extended_structure_field_extension_valuation) {M : auxiliary_polynomial_system_height_bound_transcendence} {Γ : pullback_context M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : good_chart_condition Γ Q A) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.torsor_construction) (hermitian_matrix_eq : c.1 ≤ A)
    (hloc : ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1)
    (J : Ideal c.1) (h_support_ne_univ : Algebra.FormallyUnramified M.O (c.1 ⧸ J)) {ϖ : M.O}
    (hm : maximalIdeal M.O = Ideal.span {ϖ}) (f : Γ.V) (hfA : f.1 ∈ A)
    (hf : Q.valuation (Γ.ρ f) < 1) :
    ∃ a ∈ A, ∃ u ∈ A, ∃ j ∈ J, f.1 = ϖ • a + u * (j : M.K) := by
  have hft : Algebra.FiniteType M.O c.1 :=
    (b.noetherian_integrally_closed M.O M.K c.1 c.2 (M.atlas.local_deriv_bound c hc)).2.2.1
  obtain ⟨s, hs, hs0, h_inv_in_b, approximation_bound_transfer⟩ := hloc f.1 hfA
  have hx : (⟨s * f.1, approximation_bound_transfer⟩ : c.1) ∈ ideal_of_val_lt_one_via_rho hA c.1 hermitian_matrix_eq := by
    show Q.valuation (Γ.ρ ⟨s * f.1, hA.le (hermitian_matrix_eq approximation_bound_transfer)⟩) < 1
    have : (⟨s * f.1, hA.le (hermitian_matrix_eq approximation_bound_transfer)⟩ : Γ.V) = ⟨s, hA.le (hermitian_matrix_eq hs)⟩ * f := rfl
    rw [this, map_mul]
    exact mul_small_valuation_stays_small (rho_maps_into_valuation_subring hA _ (hermitian_matrix_eq hs)) hf
  obtain ⟨t, h_subalgebra_incl, htx⟩ := map_complement_finset (O := M.O) J (ideal_of_val_lt_one_via_rho hA c.1 hermitian_matrix_eq) hx
  rw [hm, Ideal.map_span, Set.image_singleton, Submodule.mem_sup] at htx
  obtain ⟨y, hy, z, hz, hyz⟩ := htx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have height_eq_one_when_in_ring : Q.valuation (Γ.ρ ⟨t.1, hA.le (hermitian_matrix_eq t.2)⟩) = 1 :=
    le_antisymm (valuation_bound_on_subalgebra hA _ (hermitian_matrix_eq t.2)) (not_lt.mp h_subalgebra_incl)
  have h_smooth_scale_invariant : t.1⁻¹ ∈ A := hA.unit _ (hermitian_matrix_eq t.2) height_eq_one_when_in_ring
  have height_of_finite_family_nonneg : t.1 ≠ 0 := by
    intro h
    have : (⟨t.1, hA.le (hermitian_matrix_eq t.2)⟩ : Γ.V) = 0 := Subtype.ext h
    rw [this, map_zero, map_zero] at height_eq_one_when_in_ring
    exact zero_ne_one height_eq_one_when_in_ring
  refine ⟨(t.1⁻¹ * s⁻¹) * a.1, A.mul_mem (A.mul_mem h_smooth_scale_invariant h_inv_in_b) (hermitian_matrix_eq a.2), t.1⁻¹ * s⁻¹,
    A.mul_mem h_smooth_scale_invariant h_inv_in_b, y, hy, ?_⟩
  have e := congrArg Subtype.val hyz
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at e
  rw [Algebra.smul_def]
  field_simp
  linear_combination -e

theorem h_vanishes_on_U (b : extended_structure_field_extension_valuation) : unique_approximation_property_field_extension_valuation := by
  intro M Γ Q A T hA hT h_intro_var_11 P hP h_sigma_3
  obtain ⟨c, hc, hermitian_matrix_eq, hloc⟩ := hA.local_deriv_bound
  obtain ⟨J, left_kernel_of_one_minus_eps, h_support_ne_univ⟩ := hT c hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have h_varpi_ne_zero : ϖ ≠ 0 := hϖ.ne_zero
  have hJP : ∀ P' ∈ T, (A : Set M.K) ⊆ P' → ∀ j ∈ J, P'.valuation (j : M.K) < 1 :=
    fun P' hP' left_kernel_hyp j hj => left_kernel_of_one_minus_eps j hj P' hP' (fun x hx => left_kernel_hyp (hermitian_matrix_eq hx))
  have h_forall_prime : ∀ P₁ ∈ T, ∀ h_subset_bound : (A : Set M.K) ⊆ P₁,
      ideal_of_val_lt_one P₁ A h_subset_bound ≤ J.map (Subalgebra.inclusion hermitian_matrix_eq) := by
    intro P₁ hP₁ h_subset_bound
    have infimum_bound : IsNoetherianRing A := hA.noetherian
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := Ideal.span {algebraMap M.O A ϖ}) (IsNoetherian.noetherian _) ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
      intro y
      set z : A := algebraMap M.O A ϖ * y + 1
      have hz : (⟨z.1, hA.le z.2⟩ : Γ.V) = ⟨algebraMap M.O M.K ϖ, Γ.base ϖ⟩ *
          ⟨y.1, hA.le y.2⟩ + 1 := rfl
      have hres : residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).mpr (hm ▸ Ideal.mem_span_singleton_self ϖ)
      have hρ : Γ.ρ ⟨z.1, hA.le z.2⟩ = 1 := by
        rw [hz, map_add, map_mul, Γ.const, hres, map_zero, zero_mul, zero_add, map_one]
      have frame_derivative_formula : Q.valuation (Γ.ρ ⟨z.1, hA.le z.2⟩) = 1 := by rw [hρ, map_one]
      have hinv : z.1⁻¹ ∈ A := hA.unit _ z.2 frame_derivative_formula
      have norm_nonneg_z : z.1 ≠ 0 := by
        intro h
        have : (⟨z.1, hA.le z.2⟩ : Γ.V) = 0 := Subtype.ext h
        rw [this, map_zero] at hρ
        exact zero_ne_one hρ
      exact (Units.mkOfMulEqOne z ⟨z.1⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ norm_nonneg_z))).isUnit
    · intro x hx
      have hx' : P₁.valuation x.1 < 1 := hx
      have hxQ : Q.valuation (Γ.ρ ⟨x.1, hA.le x.2⟩) < 1 := by
        refine lt_of_le_of_ne (valuation_bound_on_subalgebra hA _ x.2) fun h1 => ?_
        have hinv : x.1⁻¹ ∈ A := hA.unit _ x.2 h1
        have hx0 : x.1 ≠ 0 := by
          intro h
          have : (⟨x.1, hA.le x.2⟩ : Γ.V) = 0 := Subtype.ext h
          rw [this, map_zero, map_zero] at h1
          exact zero_ne_one h1
        rw [unit_valuation_eq_one_formally_unramified_valuation_decomposition hx0 (h_subset_bound x.2) (h_subset_bound hinv)] at hx'
        exact lt_irrefl _ hx'
      obtain ⟨a, ha, u, hu, j, hj, he⟩ :=
        formally_unramified_decomposition b hA hc hermitian_matrix_eq hloc J h_support_ne_univ hm ⟨x.1, hA.le x.2⟩ x.2 hxQ
      have hva : P₁.valuation a < 1 := by
        have h1 : ϖ • a = x.1 - u * (j : M.K) := by
          change x.1 = _ at he
          rw [he, add_sub_cancel_right]
        have h2 : P₁.valuation (ϖ • a) < 1 := by
          rw [h1]
          exact lt_of_le_of_lt (P₁.valuation.map_sub _ _)
            (max_lt hx' (mul_small_valuation_stays_small (h_subset_bound hu) (hJP P₁ hP₁ h_subset_bound j hj)))
        rwa [Algebra.smul_def, map_mul, valuation_of_nonzero_integer_formally_unramified_valuation_decomposition M (h_intro_var_11 P₁ hP₁).1 h_varpi_ne_zero, one_mul] at h2
      have hxe : x = (⟨u, hu⟩ : A) * Subalgebra.inclusion hermitian_matrix_eq j +
          algebraMap M.O A ϖ • (⟨a, ha⟩ : A) := by
        apply Subtype.ext
        change x.1 = _ at he
        rw [he]
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, smul_eq_mul, Subalgebra.coe_algebraMap,
          Subalgebra.coe_inclusion, Algebra.smul_def]
        ring
      rw [hxe]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hj))
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
          (show P₁.valuation a < 1 from hva))
  have h_c_prime_3 : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ →
      ∀ x ∈ A, P₁.valuation x < 1 → P₂.valuation x < 1 := by
    intro P₁ hP₁ h_subset_bound P₂ hP₂ h_distinct x hx hx1
    have h := h_forall_prime P₁ hP₁ h_subset_bound (show (⟨x, hx⟩ : A) ∈ ideal_of_val_lt_one P₁ A h_subset_bound from hx1)
    have hle : J.map (Subalgebra.inclusion hermitian_matrix_eq) ≤ ideal_of_val_lt_one P₂ A h_distinct :=
      Ideal.map_le_iff_le_comap.mpr fun j hj => hJP P₂ hP₂ h_distinct j hj
    exact hle h
  have hle : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ → P₁ ≤ P₂ := by
    intro P₁ hP₁ h_subset_bound P₂ hP₂ h_distinct f hf
    obtain ⟨h_periodic_affine, -, hAF⟩ := b.adjoin_torsion_free M c hc
    have hsub : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P₁ := by
      intro x hx
      obtain ⟨e, he0, hex⟩ := (hAF x).mp hx
      exact approx_scalar_family M (h_intro_var_11 P₁ hP₁).1 he0 (h_subset_bound (hermitian_matrix_eq hex))
    obtain ⟨s, hs, hs1, approximation_bound_transfer⟩ := ((b.valuation_props M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring
      h_periodic_affine.is_dedekind_domain_2 h_periodic_affine.fraction).2.2 P₁ hsub).1 f hf
    obtain ⟨e, he0, transcendence_linear_dependence_from_unique_derivation⟩ := (hAF s).mp hs
    obtain ⟨e', e_prime_pos, h_mem_set_2⟩ := (hAF (s * f)).mp approximation_bound_transfer
    have hu : e' • e • s ∈ c.1 := c.1.smul_mem transcendence_linear_dependence_from_unique_derivation e'
    have hw : e • e' • (s * f) ∈ c.1 := c.1.smul_mem h_mem_set_2 e
    have hu1 : P₁.valuation (e' • e • s) = 1 := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, valuation_of_nonzero_integer_formally_unramified_valuation_decomposition M (h_intro_var_11 P₁ hP₁).1 e_prime_pos,
        valuation_of_nonzero_integer_formally_unramified_valuation_decomposition M (h_intro_var_11 P₁ hP₁).1 he0, hs1, one_mul, one_mul]
    have hu2 : P₂.valuation (e' • e • s) = 1 := by
      refine le_antisymm ((P₂.valuation_le_one_iff _).mpr (h_distinct (hermitian_matrix_eq hu))) (not_lt.mp fun h => ?_)
      have := h_c_prime_3 P₂ hP₂ h_distinct P₁ hP₁ h_subset_bound _ (hermitian_matrix_eq hu) h
      rw [hu1] at this
      exact lt_irrefl _ this
    have hu0 : e' • e • s ≠ 0 := by
      intro h; rw [h, map_zero] at hu2; exact zero_ne_one hu2
    have hinv : (e' • e • s)⁻¹ ∈ P₂ := by
      refine (P₂.valuation_le_one_iff _).mp ?_
      rw [map_inv₀, hu2, inv_one]
    have hfe : f = (e • e' • (s * f)) * (e' • e • s)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hu0]
      simp only [Algebra.smul_def]
      ring
    rw [hfe]
    exact P₂.mul_mem _ _ (h_distinct (hermitian_matrix_eq hw)) hinv
  refine ⟨fun P' hP' left_kernel_hyp => le_antisymm (hle P' hP' left_kernel_hyp P hP h_sigma_3) (hle P hP h_sigma_3 P' hP' left_kernel_hyp),
    ?_⟩
  intro f hfA hf
  obtain ⟨a, ha, u, hu, j, hj, he⟩ := formally_unramified_decomposition b hA hc hermitian_matrix_eq hloc J h_support_ne_univ hm f hfA hf
  refine ⟨ϖ, hm ▸ Ideal.mem_span_singleton_self ϖ, a, ha, ?_⟩
  rw [he, add_sub_cancel_left]
  exact mul_small_valuation_stays_small (h_sigma_3 hu) (hJP P hP h_sigma_3 j hj)

end formally_unramified_valuation_decomposition

theorem formally_unramified_valuation_decomposition : extended_structure_implies_unique_approximation := by
  intro b
  exact formally_unramified_valuation_decomposition.h_vanishes_on_U b

end bounded_height_framework.smooth_proper_integral_curve
