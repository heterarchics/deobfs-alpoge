module
public import Proofs.dual_height_implication
public import Proofs.krull_dim_finiteness
public import Proofs.derivation_valuation_ring

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain smooth_frame_approximation_height_bounds Topology

namespace iterated_avoidance_with_valuation

theorem locally_quasi_finite_specialization_injective {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyQuasiFinite f] {x y : X} (h : x ⤳ y)
    (e : f x = f y) : x = y := by
  haveI : DiscreteTopology (f ⁻¹' {f y}) := (f.isDiscrete_preimage_singleton (f y)).to_subtype
  have hs : (⟨x, e⟩ : f ⁻¹' {f y}) ⤳ ⟨y, rfl⟩ := IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val hs.eq

theorem noetherian_dim_one_finite_type (hD : noetherian_dim_one_krull_dim_finite) {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] (h : X ⟶ Spec (.of R)) [LocallyOfFiniteType h] [QuasiCompact h] :
    TopologicalSpace.NoetherianSpace X ∧ topologicalKrullDim X < ⊤ := by
  haveI : CompactSpace X :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := h) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian h }
  exact ⟨inferInstance, hD X R h inferInstance inferInstance⟩

theorem generic_point_fixed_by_specialization_injective (hPG : injective_map_has_periodic_point) {X : Scheme.{0}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤) (g : X ⟶ X)
    (hg : ∀ x y, x ⤳ y → g x = g y → x = y) : g (genericPoint X) = genericPoint X := by
  obtain ⟨x, m, hm, hx, hmax⟩ := hPG X g g.continuous hX hg
  obtain rfl : genericPoint X = x := hmax _ (genericPoint_specializes x)
  have key : ∀ k, g^[k + 1] (genericPoint X) = genericPoint X → g (genericPoint X) = genericPoint X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      rw [Function.iterate_succ_apply] at hk
      have := (genericPoint_specializes (g (genericPoint X))).map (g.continuous.iterate (k + 1))
      rw [hk] at this
      exact (this.antisymm (genericPoint_specializes _)).eq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact key k hx

variable {X : Scheme.{0}} [IsIntegral X]

def stalk_map_function_field (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) : X.functionField ⟶ X.functionField :=
  X.presheaf.stalkSpecializes (by rw [hg] : g (genericPoint X) ⤳ genericPoint X) ≫ g.stalkMap (genericPoint X)

theorem stalk_map_germ_compat (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) (V : X.Opens) [Nonempty V]
    [Nonempty (g ⁻¹ᵁ V)] (t : Γ(X, V)) :
    stalk_map_function_field g hg (X.germToFunctionField V t) = X.germToFunctionField (g ⁻¹ᵁ V) (g.app V t) := by
  have e : X.germToFunctionField V ≫ stalk_map_function_field g hg = g.app V ≫ X.germToFunctionField (g ⁻¹ᵁ V) := by
    simp only [Scheme.germToFunctionField, stalk_map_function_field]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  have := congrArg (fun q => q t) e
  simpa only [CommRingCat.comp_apply] using this

theorem iterate_stalk_map_preserves_point {K : Type} [Field K] {A : geometrically_integral_proper_over_spec K} {P : A.morphism_group (algebraMap K A.functionField_abelian_scheme_morphisms)}
    (hP : prime_avoids_spec_image P (RingHom.id _)) (N : ℕ)
    (hg : (𝟙 A.toOver ^ N).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    prime_avoids_spec_image (N • P) (stalk_map_function_field (𝟙 A.toOver ^ N).left hg).hom := by
  unfold prime_avoids_spec_image at hP ⊢
  have e1 : Additive.toMul (N • P) = Additive.toMul P ≫ 𝟙 A.toOver ^ N := by
    rw [MonObj.comp_pow, Category.comp_id]; rfl
  rw [e1, Over.comp_left, hP]
  simp [stalk_map_function_field, Spec.map_comp, Category.assoc]

theorem is_automorphism_mul (hPL : prime_extension_uniqueness) {K : Type} [Field K] {A : geometrically_integral_proper_over_spec K} {a b : ℕ}
    {φ ψ : A.functionField_abelian_scheme_morphisms →ₐ[K] A.functionField_abelian_scheme_morphisms} (ha : exists_prime_avoiding_iterated_hom A a φ) (hb : exists_prime_avoiding_iterated_hom A b ψ) :
    exists_prime_avoiding_iterated_hom A (a * b) (φ * ψ) := by
  obtain ⟨P, hP, h_in_annihilator⟩ := ha
  obtain ⟨Q, hQ, h_b_ne_zero_2⟩ := hb
  have L := hPL K A.functionField_abelian_scheme_morphisms A (algebraMap K _)
  obtain rfl : Q = P := (L.1 _ (RingHom.id_comp _)).unique hQ hP
  have hφ : (φ : A.functionField_abelian_scheme_morphisms →+* A.functionField_abelian_scheme_morphisms).comp (algebraMap K _) = algebraMap K _ := φ.comp_algebraMap
  have h1 := (L.2.2.2 A.functionField_abelian_scheme_morphisms φ (algebraMap K _) hφ).2 _ _ hQ
  have h2 := (L.2.2.2 A.functionField_abelian_scheme_morphisms φ (algebraMap K _) hφ).2 _ _ h_b_ne_zero_2
  rw [RingHom.comp_id] at h1
  have e : A.morphism_group_map (φ : A.functionField_abelian_scheme_morphisms →+* A.functionField_abelian_scheme_morphisms) hφ Q = a • Q := (L.1 _ hφ).unique h1 h_in_annihilator
  rw [map_nsmul, e, smul_smul, mul_comm b a] at h2
  exact ⟨Q, hQ, h2⟩

theorem is_automorphism_pow (hPL : prime_extension_uniqueness) {K : Type} [Field K] {A : geometrically_integral_proper_over_spec K} {n : ℕ}
    {φ : A.functionField_abelian_scheme_morphisms →ₐ[K] A.functionField_abelian_scheme_morphisms} (h : exists_prime_avoiding_iterated_hom A n φ) (k : ℕ) : exists_prime_avoiding_iterated_hom A (n ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    obtain ⟨P, hP, -⟩ := h
    exact ⟨P, hP, by rw [pow_zero, one_smul]; exact hP⟩
  | succ k ih => rw [pow_succ', pow_succ']; exact is_automorphism_mul hPL h ih

theorem stalk_map_preserves_norm {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : geometrically_integral_proper_over_spec L}
    (𝒩 : smooth_model_structure A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.build_monic_poly ≫ f = g ≫ 𝒩.build_monic_poly) {y : 𝒩.left}
    {x : A.functionField_abelian_scheme_morphisms} (hx : x ∈ 𝒩.germ_image_set (f y)) : stalk_map_function_field g hg x ∈ 𝒩.germ_image_set y := by
  obtain ⟨U, hU, kernel_nonzero, s, rfl⟩ := hx
  have gen : ∀ V : 𝒩.left.Opens, Nonempty (𝒩.build_monic_poly ⁻¹ᵁ V) → 𝒩.build_monic_poly (genericPoint _) ∈ V := fun V h =>
    ((genericPoint_spec _).mem_open_set_iff (𝒩.build_monic_poly ⁻¹ᵁ V).isOpen).mpr (by simpa using h)
  have pt : f (𝒩.build_monic_poly (genericPoint A.toOver.left)) = 𝒩.build_monic_poly (genericPoint _) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hg]
  have hne' : Nonempty (𝒩.build_monic_poly ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [pt] using gen U kernel_nonzero⟩⟩
  haveI := kernel_nonzero
  haveI : Nonempty (g ⁻¹ᵁ (𝒩.build_monic_poly ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [hg] using gen U kernel_nonzero⟩⟩
  refine ⟨f ⁻¹ᵁ U, hU, hne', f.app U s, ?_⟩
  rw [stalk_map_germ_compat]
  have key : ∀ (a b : A.toOver.left ⟶ 𝒩.left) (_ : a = b) (ha : genericPoint _ ∈ a ⁻¹ᵁ U)
      (hb : genericPoint _ ∈ b ⁻¹ᵁ U), A.toOver.left.presheaf.germ (a ⁻¹ᵁ U) _ ha (a.app U s) =
        A.toOver.left.presheaf.germ (b ⁻¹ᵁ U) _ hb (b.app U s) := by
    rintro a _ rfl _ _; rfl
  exact key (g ≫ 𝒩.build_monic_poly) (𝒩.build_monic_poly ≫ f) e.symm _ _

theorem iterate_stalk_map_preserves_norm {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : geometrically_integral_proper_over_spec L}
    (𝒩 : smooth_model_structure A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.build_monic_poly ≫ f = g ≫ 𝒩.build_monic_poly)
    (φ : A.functionField_abelian_scheme_morphisms →ₐ[L] A.functionField_abelian_scheme_morphisms) (hφ : ∀ x, φ x = stalk_map_function_field g hg x) (k : ℕ) :
    ∀ {y : 𝒩.left} {x : A.functionField_abelian_scheme_morphisms}, x ∈ 𝒩.germ_image_set (f^[k] y) → (φ ^ k) x ∈ 𝒩.germ_image_set y := by
  induction k with
  | zero => intro y x hx; simpa using hx
  | succ k ih =>
    intro y x hx
    rw [Function.iterate_succ_apply] at hx
    rw [pow_succ', AlgHom.mul_apply, hφ]
    exact stalk_map_preserves_norm 𝒩 f g hg e (ih hx)

theorem automorphism_preserves_valuation_ring_iff {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 K)) (O : Subalgebra (𝓞 K) F) (hO : is_adic_ring_condition K O)
    (hw : ∀ c : K, algebraMap K F c ∈ O ↔ w.valuation K c ≤ 1) (φ : F →ₐ[K] F) (h : ∀ x ∈ O, φ x ∈ O) (x : F) :
    φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, h x⟩
  by_cases x0 : x = 0
  · rw [x0]; exact O.zero_mem
  obtain ⟨c, c0, h1, h2⟩ := valuation_height_one_bounds.valuation_subring_fractional_approximation_valuation_height_one_bounds_2 K F w O hO hw x x0
  have h_obtained_2 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr c0
  have hc : algebraMap K F c ∈ O := by
    have := O.mul_mem hx (h _ h2)
    rwa [← map_mul, mul_div_cancel₀ _ x0, AlgHom.commutes] at this
  have : x = algebraMap K F c * (x / algebraMap K F c) := by field_simp
  rw [this]
  exact O.mul_mem hc h1

theorem exists_periodic_point_over_closed_point (hPG : injective_map_has_periodic_point) {X S : Scheme.{0}} (p : X ⟶ S) (f : X ⟶ X)
    [LocallyQuasiFinite f] (hf : f ≫ p = p) [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤)
    (s : S) (hs : IsClosed ({s} : Set S)) (kernel_nonzero : ∃ x, p x = s) :
    ∃ (z : X) (m : ℕ), p z = s ∧ 0 < m ∧ f^[m] z = z ∧ ∀ y, y ⤳ z → p y = p z → y = z := by
  have hY : IsClosed (p ⁻¹' {s}) := hs.preimage p.continuous
  haveI : QuasiSober (p ⁻¹' {s}) := hY.isClosedEmbedding_subtypeVal.quasiSober
  have h_witness_76 : ∀ y, p (f y) = p y := fun y => by rw [← Scheme.Hom.comp_apply, hf]
  obtain ⟨z₀, hz₀⟩ := kernel_nonzero
  haveI : Nonempty (p ⁻¹' {s}) := ⟨⟨z₀, hz₀⟩⟩
  let threshold_bound_height_bound_thue_siegel : p ⁻¹' {s} → p ⁻¹' {s} := fun y => ⟨f y, (h_witness_76 y).trans y.2⟩
  obtain ⟨⟨z, hz⟩, m, hm, hper, hmax⟩ := hPG (p ⁻¹' {s}) threshold_bound_height_bound_thue_siegel
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    ((topologicalKrullDim_subspace_le _ _).trans_lt hX)
    (fun x y hxy e => Subtype.ext (locally_quasi_finite_specialization_injective f (hxy.map continuous_subtype_val) (congrArg Subtype.val e)))
  have iter : ∀ k (y : p ⁻¹' {s}), (threshold_bound_height_bound_thue_siegel^[k] y).1 = f^[k] y.1 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine ⟨z, m, hz, hm, by rw [← iter m ⟨z, hz⟩, hper], fun y hy e => ?_⟩
  exact congrArg Subtype.val (hmax ⟨y, e.trans hz⟩ (IsInducing.subtypeVal.specializes_iff.mp hy))

theorem exists_automorphism_from_iterate (hPL : prime_extension_uniqueness) {K : Type} [Field K] (A : geometrically_integral_proper_over_spec K) (n : ℕ)
    (hξ : (𝟙 A.toOver ^ n).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    ∃ φ : A.functionField_abelian_scheme_morphisms →ₐ[K] A.functionField_abelian_scheme_morphisms, exists_prime_avoiding_iterated_hom A n φ ∧ ∀ x, φ x = stalk_map_function_field _ hξ x := by
  obtain ⟨P, hP, -⟩ := (hPL K A.functionField_abelian_scheme_morphisms A (algebraMap K _)).1 (RingHom.id _) (RingHom.id_comp _)
  have h_find_spec_2 := iterate_stalk_map_preserves_point hP n hξ
  have hcomp := ((hPL K A.functionField_abelian_scheme_morphisms A (algebraMap K _)).2.1 _ _ h_find_spec_2).1
  refine ⟨{ (stalk_map_function_field _ hξ).hom with commutes' := fun c => congrArg (· c) hcomp }, ⟨P, hP, h_find_spec_2⟩, fun _ => rfl⟩

end iterated_avoidance_with_valuation

open iterated_avoidance_with_valuation in
public theorem main_implication_chain_public : implication_chain_with_embedding := by
  intro _ hPL hPG abs_fp_eq_fp K _ _ A 𝒩 w n hn hss
  have hD : noetherian_dim_one_krull_dim_finite := noetherian_dim_one_krull_dim_finite_assembly
  obtain ⟨f, hqf, hf, hgen⟩ := hss.2 n hn
  haveI := hqf
  haveI : IsPreimmersion 𝒩.build_monic_poly := MorphismProperty.of_isPullback (P := @IsPreimmersion) 𝒩.isPullback.flip
    (IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K)))
  have sigma_mu_properties_linear_map_determinant_properties : ∀ x, f (𝒩.build_monic_poly x) = 𝒩.build_monic_poly ((𝟙 A.toOver ^ n).left x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hgen, Scheme.Hom.comp_apply]
  obtain ⟨hAN, normalized_cross_term⟩ := noetherian_dim_one_finite_type hD A.toOver.hom
  haveI := hAN
  have hξ : (𝟙 A.toOver ^ n).left (genericPoint _) = genericPoint _ :=
    generic_point_fixed_by_specialization_injective hPG normalized_cross_term _ fun x y hxy e => 𝒩.build_monic_poly.isEmbedding.injective
      (locally_quasi_finite_specialization_injective f (hxy.map 𝒩.build_monic_poly.continuous) (by rw [sigma_mu_properties_linear_map_determinant_properties, sigma_mu_properties_linear_map_determinant_properties, e]))
  haveI := 𝒩.smooth
  haveI := 𝒩.quasi_compact_hyp
  obtain ⟨h_exp_decay_bound, h_deriv_continuous⟩ := noetherian_dim_one_finite_type hD 𝒩.hom
  haveI := h_exp_decay_bound
  obtain ⟨z, m, hzs, hm, hzf, hmax⟩ := exists_periodic_point_over_closed_point hPG 𝒩.hom f hf h_deriv_continuous
    (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 K))
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (w.isPrime.isMaximal w.ne_bot)) (hss.1.surj _)
  obtain ⟨O, hO, aeval_homogeneous_scaling_span_integrality_transcendence, complex_sign_to_zmod2⟩ := abs_fp_eq_fp K A 𝒩 w z (by rw [hzs]) hmax
  obtain ⟨φ, hmul, hφ⟩ := exists_automorphism_from_iterate hPL A n hξ
  have maps : ∀ x ∈ O, (φ ^ m) x ∈ O := by
    intro x hx
    have hx' : x ∈ 𝒩.germ_image_set (f^[m] z) := by rw [hzf, hO]; exact hx
    have := iterate_stalk_map_preserves_norm 𝒩 f _ hξ hgen φ hφ m hx'
    rw [hO] at this
    exact this
  exact ⟨z, O, m, φ ^ m, hm, hO, aeval_homogeneous_scaling_span_integrality_transcendence, complex_sign_to_zmod2, is_automorphism_pow hPL hmul m, automorphism_preserves_valuation_ring_iff w O aeval_homogeneous_scaling_span_integrality_transcendence complex_sign_to_zmod2 _ maps⟩

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
