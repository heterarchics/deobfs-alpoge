import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace formal_smoothness_dvr_valuation

open NumberField Module IntermediateField TensorProduct

theorem formally_smooth_tensor_product {R S k k' A : Type} [CommRing R] [CommRing S] [Algebra R S] [Field k]
    [Algebra R k] [Field k'] [CommRing A] [Algebra k' A] [Algebra.FormallySmooth k' A]
    (e : k ≃+* k') (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k' A (e (algebraMap R k r)))
    (T : Submonoid R) (hT : ∀ x : k, ∃ a, ∃ s ∈ T, x * algebraMap R k s = algebraMap R k a)
    (kernel_nonzero : ∀ s ∈ T, algebraMap R k s ≠ 0)
    (hsurj : ∀ y : A, ∃ b, ∃ s ∈ T, y * β (algebraMap R S s) = β b)
    (existence_of_differentiable_determinant_function : ∀ b, β b = 0 → (1 : k) ⊗ₜ[R] b = 0) :
    Algebra.FormallySmooth k (k ⊗[R] S) := by
  let : Algebra k k' := e.toRingHom.toAlgebra
  let : Algebra k A := ((algebraMap k' A).comp e.toRingHom).toAlgebra
  let : Algebra R A := ((algebraMap k A).comp (algebraMap R k)).toAlgebra
  have : IsScalarTower k k' A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R k A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k k' :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl : k ≃ₐ[k] k')
  have : Algebra.FormallySmooth k A := .comp k k' A
  let alg_hom_beta : S →ₐ[R] A := { β with commutes' := fun r => hc r }
  let morphism_data_spectral_diophantine_framework : k ⊗[R] S →ₐ[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId k A) alg_hom_beta fun _ _ => Commute.all _ _
  have hL : ∀ x b, morphism_data_spectral_diophantine_framework (x ⊗ₜ b) = algebraMap k A x * β b := fun x b => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have h_graded_ring_cond : ∀ s, β (algebraMap R S s) = algebraMap k A (algebraMap R k s) := fun s => hc s
  have normalize_to_unit_interval : ∀ z : k ⊗[R] S, ∃ b, ∃ s ∈ T, z = (algebraMap R k s)⁻¹ ⊗ₜ b := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      obtain ⟨a, s, hs, h⟩ := hT x
      refine ⟨a • b, s, hs, ?_⟩
      have hx : x = (algebraMap R k s)⁻¹ * algebraMap R k a := by
        rw [← h, mul_comm x, ← mul_assoc, inv_mul_cancel₀ (kernel_nonzero s hs), one_mul]
      rw [hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨b, s, hs, rfl⟩ := hx
      obtain ⟨b', s', hs', rfl⟩ := hy
      refine ⟨s' • b + s • b', s * s', T.mul_mem hs hs', ?_⟩
      have h1 : (algebraMap R k s)⁻¹ = algebraMap R k s' * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [kernel_nonzero s hs, kernel_nonzero s' hs']
      have h2 : (algebraMap R k s')⁻¹ = algebraMap R k s * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [kernel_nonzero s hs, kernel_nonzero s' hs']
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
        ← h1, ← h2]
  have bij : Function.Bijective morphism_data_spectral_diophantine_framework := by
    refine ⟨(injective_iff_map_eq_zero morphism_data_spectral_diophantine_framework).2 fun z hz => ?_, fun y => ?_⟩
    · obtain ⟨b, s, hs, rfl⟩ := normalize_to_unit_interval z
      rw [hL] at hz
      have hb : β b = 0 := by
        have h2 := congrArg (algebraMap k A (algebraMap R k s) * ·) hz
        simpa [← mul_assoc, ← map_mul, mul_inv_cancel₀ (kernel_nonzero s hs)] using h2
      have h1 := existence_of_differentiable_determinant_function b hb
      rw [show (algebraMap R k s)⁻¹ ⊗ₜ[R] b = (algebraMap R k s)⁻¹ • ((1 : k) ⊗ₜ[R] b) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], h1, smul_zero]
    · obtain ⟨b, s, hs, h⟩ := hsurj y
      refine ⟨(algebraMap R k s)⁻¹ ⊗ₜ b, ?_⟩
      rw [hL, ← h, h_graded_ring_cond, mul_comm y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (kernel_nonzero s hs), map_one,
        one_mul]
  exact .of_equiv (AlgEquiv.ofBijective morphism_data_spectral_diophantine_framework bij).symm

end formal_smoothness_dvr_valuation

namespace formal_smoothness_dvr_valuation

open NumberField Module IntermediateField TensorProduct

theorem finite_type_adjoin_integral_closure {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K)
    (h : Module.Finite (Algebra.adjoin R {t}) (integralClosure (Algebra.adjoin R {t}) K)) :
    Algebra.FiniteType R (convex_closure R t) := by
  have h1 : Algebra.FiniteType R (Algebra.adjoin R {t}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have h2 : Algebra.FiniteType R (integralClosure (Algebra.adjoin R {t}) K) :=
    h1.trans inferInstance
  let e : integralClosure (Algebra.adjoin R {t}) K ≃ₐ[R] convex_closure R t :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  exact h2.equiv e

end formal_smoothness_dvr_valuation

namespace formal_smoothness_dvr_valuation

open NumberField Module IntermediateField TensorProduct

theorem algebraic_closure_rank_condition_formal_smoothness_dvr_valuation (hc : Field.frame_element_transcendence) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    dedekind_fraction_ring_structure (convex_closure k t) := by
  obtain ⟨h1, h2, h3, -⟩ := hc k K t ht hfin
  refine ⟨finite_type_adjoin_integral_closure t h1, h2, ?_⟩
  have : FaithfulSMul (convex_closure k t) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine .of_field _ _ fun z => ?_
  obtain ⟨c, hc, hc0, hcz⟩ := h3 z
  refine ⟨⟨c * z, hcz⟩, ⟨c, isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {t}))⟩, ?_⟩
  change z = c * z / c
  rw [mul_div_cancel_left₀ _ hc0]

theorem algebra_is_smooth (hc : Field.frame_element_transcendence) (hs : smooth_algebras_and_standard_smooth_map) {k K : Type} [Field k] [PerfectField k]
    [Field K] [Algebra k K] (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.FormallySmooth k (convex_closure k t) :=
  (hs k K ⟨t, ht, hfin⟩ _ (algebraic_closure_rank_condition_formal_smoothness_dvr_valuation hc t ht hfin)).1.formallySmooth

end formal_smoothness_dvr_valuation

namespace formal_smoothness_dvr_valuation

open NumberField Module IntermediateField TensorProduct

section theory_with_continuous_lub
variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F} {O : Subring F}

theorem valuation_ring_eq_integer_subring (h : ∀ a, a ∈ O ↔ w a ≤ 1) : O = (w.maximalIdeal.valuation F).integer := by
  ext a
  rw [h, Valuation.mem_integer_iff, ← w.norm_embedding_eq, FinitePlace.norm_embedding',
    ← NNReal.coe_one, NNReal.coe_le_coe,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem adic_completion_is_dvr (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  obtain rfl := valuation_ring_eq_integer_subring h
  infer_instance

theorem localization_adjoin_instance (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsFractionRing O F := by
  obtain rfl := valuation_ring_eq_integer_subring h
  infer_instance

theorem dvr_prime_ideal_is_trivial_or_maximal {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) [I.IsPrime] : I = ⊥ ∨ I = IsLocalRing.maximalIdeal R := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · exact Or.inr (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance hI))

end theory_with_continuous_lub

section Red
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
  (D : Field.extension_data_valuation_ring_integral_closure F K g)

theorem rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.surjective_cover), RingHom.mem_ker]

theorem algebraMap_mem_V_iff_mem_O (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem rho_maps_algebra_map_to_range (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) :
    D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem surjective_reduction_map_exists : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V :=
    ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (algebraMap_mem_V_iff_mem_O D a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => rho_maps_algebra_map_to_range D (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_,
    fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (algebraMap_mem_V_iff_mem_O D a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem rho_phi_nonzero : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem valuation_phi_equals_one : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm
    (not_lt.1 fun h => rho_phi_nonzero D ((rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D _).2 h))

theorem phi_transcendental_and_finite_dim : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.complexity_degree.1.2 _ fun h => D.regular.1 (rho_maps_algebra_map_to_range D _ h)).imp_right And.left

theorem rho_phi_transcendental_and_finite_dim :
    Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.complexity_degree.2.2 _ D.regular.1).imp_right And.left

theorem adjoin_phi_subset_V {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (algebraMap_mem_V_iff_mem_O D a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem rho_maps_adjoin_to_adjoin (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := rho_maps_algebra_map_to_range D ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, adjoin_phi_subset_V D hx'⟩ ⟨y, adjoin_phi_subset_V D hy'⟩).symm ▸
      add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, adjoin_phi_subset_V D hx'⟩ ⟨y, adjoin_phi_subset_V D hy'⟩).symm ▸
      mul_mem (hx _) (hy _)

def adjoin_to_V_ring_hom : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => adjoin_phi_subset_V D f.2

theorem integral_adjoin_phi_in_V {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq (adjoin_to_V_ring_hom D) (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem rho_preserves_integrality_over_adjoin (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := (adjoin_to_V_ring_hom D).toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp (adjoin_to_V_ring_hom D)).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => rho_maps_adjoin_to_adjoin D _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def mem_inv_x : D.V :=
  ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, valuation_phi_equals_one, inv_one])⟩

theorem rho_inverse_phi : D.ρ (mem_inv_x D) = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using valuation_phi_equals_one D
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem adjoin_inv_eq_adjoin_kaehler_differential_adjoin {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : Field.extension_data_valuation_ring_integral_closure F K g := { D with
  φ := mem_inv_x D
  regular := by
    rw [rho_inverse_phi, adjoin_inv_eq_adjoin_kaehler_differential_adjoin, show (mem_inv_x D).1 = D.φ.1⁻¹ from rfl, adjoin_inv_eq_adjoin_kaehler_differential_adjoin]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end Red

end formal_smoothness_dvr_valuation

namespace formal_smoothness_dvr_valuation

open NumberField Module IntermediateField TensorProduct

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem subalgebra_inclusion_ring_hom_formal_smoothness_dvr_valuation {R k L : Type} [CommRing R] [CommRing k] [CommRing L] [Algebra R L] [Algebra k L]
    (S : Subalgebra R L) (A : Subalgebra k L) (h : ∀ x ∈ S, x ∈ A) : ∃ β : S →+* A, ∀ x, (β x : L) = x :=
  ⟨S.val.toRingHom.codRestrict A fun x => h x.1 x.2, fun _ => rfl⟩

theorem formally_smooth_from_ring_hom_conditions {R S k A : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Field k] [Algebra R k]
    [IsFractionRing R k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A] (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k A (algebraMap R k r))
    (hs : ∀ y, ∃ b, ∃ s ∈ nonZeroDivisors R, y * β (algebraMap R S s) = β b) (hz : ∀ b, β b = 0 → b = 0) :
    Algebra.FormallySmooth (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber S) := by
  refine formally_smooth_tensor_product (IsLocalization.algEquiv (nonZeroDivisors R) (⊥ : Ideal R).ResidueField k).toRingEquiv β
    (fun r => (hc r).trans (congrArg _ (AlgEquiv.commutes _ r).symm)) (nonZeroDivisors R) (fun x => ?_)
    (fun s hs => ?_) hs (fun b hb => ?_)
  · obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨a, s, s.2, h⟩
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  · rw [hz b hb, TensorProduct.tmul_zero]

theorem denominator_clearing_for_swap (E : field_extension_properties_structure) (D : Field.extension_data_valuation_ring_integral_closure F K g)
    (β : convex_closure D.O D.φ.1 →+* convex_closure F D.φ.1) (h : ∀ x, (β x : K) = x)
    (y : convex_closure F D.φ.1) : ∃ b, ∃ s ∈ nonZeroDivisors D.O,
      y * β (algebraMap D.O _ s) = β b := by
  obtain ⟨-, -, complex_sign_to_zmod2, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := E.regular F K g D
  obtain ⟨-, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat D.φ.1 (Set.mem_insert _ _)
  obtain ⟨a, ha⟩ := complex_sign_to_zmod2 y.1
  by_cases hy : y.1 ∈ D.V
  · refine ⟨⟨y.1, (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat y.1).2 ⟨hy, y.2⟩⟩, 1, one_mem _, Subtype.ext ?_⟩
    rw [map_one, map_one, mul_one, h]
  · have hy' : 1 < D.V.valuation y.1 := not_le.1 fun h => hy ((D.V.valuation_le_one_iff _).1 h)
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha; simp [ha] at hy'
    have hinv : algebraMap F K a⁻¹ ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← ha]
      exact (inv_lt_one_of_one_lt₀ hy').le
    have hs : a⁻¹ ∈ D.O := (algebraMap_mem_V_iff_mem_O D _).1 hinv
    have hb : algebraMap F K a⁻¹ * y.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    refine ⟨⟨_, (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _).2 ⟨hb, (convex_closure F D.φ.1).mul_mem (Subalgebra.algebraMap_mem _ a⁻¹) y.2⟩⟩,
      ⟨a⁻¹, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h' => ?_, Subtype.ext ?_⟩
    · exact inv_ne_zero ha0 ((Subtype.ext_iff.1 h').trans (ZeroMemClass.coe_zero _))
    · rw [MulMemClass.coe_mul, h, h, Subalgebra.coe_algebraMap,
        IsScalarTower.algebraMap_apply D.O F K, mul_comm]
      rfl

theorem ring_hom_injective_on_source (D : Field.extension_data_valuation_ring_integral_closure F K g)
    (β : convex_closure D.O D.φ.1 →+* convex_closure F D.φ.1) (h : ∀ x, (β x : K) = x)
    (b : convex_closure D.O D.φ.1) (hb : β b = 0) : b = 0 := by
  apply Subtype.ext
  rw [← h, hb, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

theorem formally_smooth_fraction_ring_case (E : field_extension_properties_structure) (hs : smooth_algebras_and_standard_smooth_map) (D : Field.extension_data_valuation_ring_integral_closure F K g) [IsFractionRing D.O F] :
    Algebra.FormallySmooth (⊥ : Ideal D.O).ResidueField
      ((⊥ : Ideal D.O).Fiber (convex_closure D.O D.φ.1)) := by
  obtain ⟨β, h⟩ := subalgebra_inclusion_ring_hom_formal_smoothness_dvr_valuation (convex_closure D.O D.φ.1) (convex_closure F D.φ.1)
    fun f hf => (((E.regular F K g D).2.2.2 D.φ.1 (Set.mem_insert _ _)).2 f |>.1 hf).2
  obtain ⟨pred_trace, hfin⟩ := phi_transcendental_and_finite_dim D
  have := algebra_is_smooth E.closure hs D.φ.1 pred_trace hfin
  refine formally_smooth_from_ring_hom_conditions (k := F) β (fun r => Subtype.ext ?_) (denominator_clearing_for_swap E D β h) (ring_hom_injective_on_source D β h)
  rw [h, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem formally_smooth_local_ring_case (E : field_extension_properties_structure) (hs : smooth_algebras_and_standard_smooth_map) (D : Field.extension_data_valuation_ring_integral_closure F K g)
    [IsLocalRing D.O] :
    Algebra.FormallySmooth (IsLocalRing.maximalIdeal D.O).ResidueField
      ((IsLocalRing.maximalIdeal D.O).Fiber (convex_closure D.O D.φ.1)) := by
  obtain ⟨hκ, -, complex_sign_to_zmod2, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := E.regular F K g D
  obtain ⟨-, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat D.φ.1 (Set.mem_insert _ _)
  have h_normal_form := E.surjective_cover F K g D
  obtain ⟨pred_trace, hfin⟩ := rho_phi_transcendental_and_finite_dim D
  have := algebra_is_smooth E.closure hs (D.ρ D.φ) pred_trace hfin
  obtain ⟨τ, hτ, rho_bound⟩ := surjective_reduction_map_exists D
  let m := IsLocalRing.maximalIdeal D.O
  let k := m.ResidueField
  have existence_of_differentiable_determinant_function : m ≤ RingHom.ker τ := (IsLocalRing.ker_eq_maximalIdeal τ hτ).ge
  have hunit : m.primeCompl ≤ (IsUnit.submonoid D.κ).comap τ := fun x hx => by
    have hu : IsUnit x := by
      by_contra h
      exact hx ((IsLocalRing.mem_maximalIdeal x).2 h)
    exact (IsUnit.mem_submonoid_iff _).2 (hu.map τ)
  let ℓ := Ideal.ResidueField.lift m τ existence_of_differentiable_determinant_function hunit
  have hℓ : ∀ r, ℓ (algebraMap D.O k r) = τ r := Ideal.ResidueField.lift_algebraMap _ _ _ hunit
  let e : k ≃+* D.κ := RingEquiv.ofBijective ℓ ⟨ℓ.injective, fun y => by
    obtain ⟨r, hr⟩ := hτ y
    exact ⟨algebraMap D.O k r, (hℓ r).trans hr⟩⟩
  let ι : convex_closure D.O D.φ.1 →+* D.V :=
    (convex_closure D.O D.φ.1).val.toRingHom.codRestrict D.V fun x => integral_adjoin_phi_in_V D x.2
  let β : convex_closure D.O D.φ.1 →+* convex_closure D.κ (D.ρ D.φ) :=
    (D.ρ.comp ι).codRestrict (convex_closure D.κ (D.ρ D.φ)) fun x => rho_preserves_integrality_over_adjoin D (ι x) x.2
  refine formally_smooth_tensor_product e β (fun r => Subtype.ext ?_) ⊥ (fun x => ?_) (fun s hs => ?_) (fun y => ?_)
    (fun b hb => ?_)
  · show D.ρ (ι (algebraMap D.O _ r)) =
      ((algebraMap D.κ (convex_closure D.κ (D.ρ D.φ)) (ℓ (algebraMap D.O k r)) :
        convex_closure D.κ (D.ρ D.φ)) : D.L)
    rw [Subalgebra.coe_algebraMap, hℓ]
    refine rho_bound r _ ?_
    show ((algebraMap D.O (convex_closure D.O D.φ.1) r : convex_closure D.O D.φ.1) : K) = _
    rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply D.O F K]
    rfl
  · obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective m x
    exact ⟨a, 1, one_mem _, by rw [map_one, mul_one, ha]⟩
  · rw [Submonoid.mem_bot.1 hs, map_one]
    exact one_ne_zero
  · obtain ⟨f, hf, hfy⟩ := (h_normal_form y.1).1 y.2
    refine ⟨⟨f.1, hf⟩, 1, one_mem _, ?_⟩
    rw [map_one, map_one, mul_one]
    exact Subtype.ext hfy.symm
  · have corollary_Q : D.ρ (ι b) = 0 := by
      have := congrArg Subtype.val hb
      rwa [ZeroMemClass.coe_zero] at this
    have boolean_component_weight : D.V.valuation b.1 < 1 := (rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D _).1 corollary_Q
    by_cases hz : b.1 = 0
    · rw [show b = 0 from Subtype.ext hz, TensorProduct.tmul_zero]
    obtain ⟨a, ha⟩ := complex_sign_to_zmod2 b.1
    have hvb : D.V.valuation b.1 ≠ 0 := by simpa using hz
    have ha0 : a ≠ 0 := fun h => hvb (by rw [ha, h, map_zero, map_zero])
    have vars_subset_v : algebraMap F K a ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, ← ha]; exact boolean_component_weight.le
    let a' : D.O := ⟨a, (algebraMap_mem_V_iff_mem_O D a).1 vars_subset_v⟩
    have ham : a' ∈ m := by
      change a' ∈ IsLocalRing.maximalIdeal D.O
      rw [← IsLocalRing.ker_eq_maximalIdeal τ hτ, RingHom.mem_ker]
      have h1 := rho_bound a' ⟨_, vars_subset_v⟩ rfl
      rw [(rho_zero_iff_valuation_lt_one_adjoin_valuation_ring_extension D _).2 (by rw [← ha]; exact boolean_component_weight)] at h1
      exact (algebraMap D.κ D.L).injective (h1.symm.trans (map_zero _).symm)
    have hV' : algebraMap F K a⁻¹ * b.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    let b' : convex_closure D.O D.φ.1 := ⟨_, (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _).2 ⟨hV', (convex_closure F D.φ.1).mul_mem
      (Subalgebra.algebraMap_mem _ a⁻¹) ((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat b.1).1 b.2).2⟩⟩
    have h_place_height_2 : b = a' • b' := Subtype.ext (by
      rw [SetLike.val_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply D.O F K]
      show b.1 = algebraMap F K a * (algebraMap F K a⁻¹ * b.1)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul])
    rw [h_place_height_2, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      (Ideal.algebraMap_residueField_eq_zero).2 ham, TensorProduct.zero_tmul]

theorem smooth_and_finite_integral_closure (E : field_extension_properties_structure) (hs : smooth_algebras_and_standard_smooth_map) (D : Field.extension_data_valuation_ring_integral_closure F K g) :
    Algebra.Smooth D.O (convex_closure D.O D.φ.1) ∧
      Module.Finite (Algebra.adjoin D.O {D.φ.1})
        (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) := by
  have hmem : ∀ a, a ∈ D.O ↔ D.w a ≤ 1 := fun a => (D.mem a).1
  have := adic_completion_is_dvr hmem
  have := localization_adjoin_instance hmem
  obtain ⟨-, -, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := E.regular F K g D
  obtain ⟨infimum_related_value, -⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat D.φ.1 (Set.mem_insert _ _)
  refine ⟨?_, infimum_related_value⟩
  have : Algebra.FinitePresentation D.O (convex_closure D.O D.φ.1) :=
    Algebra.FinitePresentation.of_finiteType.1 (finite_type_adjoin_integral_closure _ infimum_related_value)
  have : Module.Flat D.O (convex_closure D.O D.φ.1) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro b ⟨⟨r, hr⟩, h⟩
    have h2 : (r • b : convex_closure D.O D.φ.1) = 0 := h
    have h' : algebraMap D.O K r * b.1 = 0 := by
      have := congrArg Subtype.val h2
      rwa [SetLike.val_smul, ZeroMemClass.coe_zero, Algebra.smul_def] at this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd (Subtype.ext ((algebraMap F K).injective (h0.trans (map_zero _).symm)))
        (nonZeroDivisors.ne_zero hr)
    · exact (Submodule.mem_bot _).2 (Subtype.ext h0)
  refine Algebra.Smooth.of_formallySmooth_fiber fun I _ => ?_
  rcases dvr_prime_ideal_is_trivial_or_maximal I with rfl | rfl
  · exact formally_smooth_fraction_ring_case E hs D
  · exact formally_smooth_local_ring_case E hs D

end Main

end formal_smoothness_dvr_valuation


theorem prop_implication_chain_g_field_extension_valuation : smooth_integral_closure_implication := by
  intro E _ _ hs F K _ _ _ _ w O g hO hF h_main_bound
  obtain ⟨V, κ, L, _, _, _, ρ, φ, hV, hρ, hconst, hgen, hφ, total_coeff_degree⟩ := h_main_bound
  let D : Field.extension_data_valuation_ring_integral_closure F K g :=
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ
      mem := fun a => ⟨hO a, hV a⟩, surjective_cover := hρ, constants := hconst, complexity_degree := ⟨hF, hgen⟩
      regular := ⟨hφ, total_coeff_degree⟩ }
  refine ⟨φ.1, (formal_smoothness_dvr_valuation.phi_transcendental_and_finite_dim D).1, ?_⟩
  rintro ψ (rfl | rfl)
  · exact formal_smoothness_dvr_valuation.smooth_and_finite_integral_closure E hs D
  · exact formal_smoothness_dvr_valuation.smooth_and_finite_integral_closure E hs (formal_smoothness_dvr_valuation.swap D)

end bounded_height_framework.smooth_proper_integral_curve
