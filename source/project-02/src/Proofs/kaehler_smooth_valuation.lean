import Proofs.regular_local_quotient
import Proofs.prime_factorization_local_ring
import Proofs.residue_field_smoothness
import Proofs.germ_evaluation_compat
import Proofs.scheme_resolution_property

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties MvPolynomial

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

namespace kaehler_differential_smoothness

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem membership_in_valuation_ring (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.local_deriv_bound b))
    (w : K) : w ∈ Y.stalk_image_subring b q ↔ ∃ t, localization_at_prime_to_field (Y.local_deriv_bound b) q t = w := by
  constructor
  · rintro ⟨s, hs, theta_series_eq⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q.asIdeal) (⟨_, theta_series_eq⟩ : Y.local_deriv_bound b)
      (⟨s, hs⟩ : q.asIdeal.primeCompl), ?_⟩
    rw [localization_at_prime_to_field, IsLocalization.lift_mk'_spec]
    rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, s⟩, hst⟩ := IsLocalization.surj q.asIdeal.primeCompl t
    refine ⟨s, s.2, ?_⟩
    have h := congrArg (localization_at_prime_to_field (Y.local_deriv_bound b) q) hst
    rw [map_mul, localization_lift_respects_algebra_map, localization_lift_respects_algebra_map] at h
    rw [mul_comm, h]
    exact a.2

theorem exists_smooth_point_kaehler_differential_smoothness [CharZero k] (h_prop_5 : exists_smooth_quasi_compact_integral_scheme) {Y₀ : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} (hY : ring_aut_extension_structure Y₀ f) :
    ∃ t : ideal_sheaf_smooth_resolution.blowup_sequence X, Nonempty t.top ∧ Smooth (t.top_stratum_inclusion ≫ f) := by
  obtain ⟨R, hR⟩ := h_prop_5
  obtain ⟨h₁, h₂, h₃, h₄⟩ := finite_type_pullback_property.locally_finite_type_quasi_compact_reduced hY
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  exact ⟨R k X f,
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).top_stratum_inclusion ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩, aeval_homogeneous_scaling_span_integrality_transcendence⟩

theorem algebra_smooth_from_smooth {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ X}
    (hι : affine_chart_covering_condition Y F η ι) (hs : Smooth F) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.local_deriv_bound b) := by
  have := (hι.1 b).1
  have hs' : Smooth (ι b ≫ F) := inferInstance
  rw [(hι.1 b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  exact RingHom.smooth_algebraMap.mp hs'

theorem quasi_compact_from {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}}
    {F : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ X} (hι : affine_chart_covering_condition Y F η ι) : QuasiCompact F :=
  (finite_type_pullback_property.locally_finite_type_quasi_compact_reduced ⟨ι, η, hι⟩).2.1

theorem comap_ideal_nontrivial {Y₀ : auxiliary_polynomial_system_height_bound_transcendence k K} {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {h_complexity_nn : Spec (CommRingCat.of K) ⟶ X₀} {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.local_deriv_bound b)) ⟶ X₀}
    (hc₀ : affine_chart_covering_condition Y₀ f₀ h_complexity_nn ι₀) (hg₀ : specializes_from_closed_point h_complexity_nn) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.local_deriv_bound c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, stalk_to_field_map h_complexity_nn hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        stalk_ideal J₀ x = Ideal.span (Set.range e))
    (kernel_nonzero : ∃ l, aeval Y₀.x (g l) ≠ 0) {X₁ : Scheme.{0}} (π : X₁ ⟶ X₀)
    {η₁ : Spec (CommRingCat.of K) ⟶ X₁} (hg₁ : specializes_from_closed_point η₁) (hπ : η₁ ≫ π = h_complexity_nn) : J₀.comap π ≠ ⊥ := by
  intro hbot
  set x₁ := η₁.base (closed_point_of_field K)
  obtain ⟨-, hcov, -⟩ := hc₀
  obtain ⟨c, q, hq⟩ := hcov (π.base x₁)
  obtain ⟨e, he, hE⟩ := hJ₀ _ c q hq
  obtain ⟨l, hl⟩ := kernel_nonzero
  have h0 : stalk_ideal (J₀.comap π) x₁ = ⊥ := by rw [hbot, ideal_sheaf_bot_stalk]
  rw [ideal_sheaf_comap_stalk_eq, hE] at h0
  have hmem : (π.stalkMap x₁).hom (e l) ∈ (Ideal.span (Set.range e)).map (π.stalkMap x₁).hom :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [h0, Ideal.mem_bot] at hmem
  have := generic_point_stalk_map_natural π hg₀ hg₁ hπ x₁ (e l)
  rw [hmem, map_zero, he] at this
  exact div_ne_zero hl (pow_ne_zero _ (Y₀.x_ne c)) this.symm

theorem kaehler_differential_spanning_kaehler_differential_smoothness [CharZero k] {X : Scheme.{0}} [IsIntegral X] {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : specializes_from_closed_point η) {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {n s d : ℕ} (hK : has_transcendence_basis k K n) (b : Fin (Y.M + 1))
    [Algebra.Smooth k (Y.local_deriv_bound b)] (q : PrimeSpectrum (Y.local_deriv_bound b)) (hq : q.asIdeal.IsMaximal)
    (y : X)
    (e : X.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal)
    (he : ∀ r, localization_at_prime_to_field (Y.local_deriv_bound b) q (e r) = stalk_to_field_map η hη y r)
    (ε : Fin s → X.presheaf.stalk y) (h : X.presheaf.stalk y) (h0 : h ≠ 0)
    (span_eps_eq_span_h : Ideal.span (Set.range ε) = Ideal.span {h})
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) {m : ℕ} (z : Fin m → X.presheaf.stalk y)
    (hz : ideal_sheaf_smooth_resolution.is_standard_local_ring _ m z) (S : Finset (Fin m))
    (delta_bound_hypothesis : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i})
    (v : K) (frame_derivative_formula : v ∈ Y.stalk_image_subring b q) (hv' : v⁻¹ ∈ Y.stalk_image_subring b q) (cons_le_sum_pairs : v ≠ 0)
    (G : Fin s → K) (hG : ∀ l, G l = stalk_to_field_map η hη y (ε l) * v ^ d) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.stalk_image_subring b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.stalk_image_subring b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.stalk_image_subring b q →
          w / z i ∈ Y.stalk_image_subring b q) ∧
      (∀ w ∈ Y.stalk_image_subring b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.stalk_image_subring b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      G l ≠ 0 ∧ (∏ i, z i ^ a i) / G l ∈ Y.stalk_image_subring b q ∧
        ∀ l', G l' / ∏ i, z i ^ a i ∈ Y.stalk_image_subring b q := by
  classical
  have hφ : Function.Injective (stalk_to_field_map η hη y) := generic_point_stalk_map_injective η hη y
  set φ := stalk_to_field_map η hη y with phi_def
  have hO : ∀ w, w ∈ Y.stalk_image_subring b q ↔ ∃ r, φ r = w := by
    intro w
    rw [membership_in_valuation_ring]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by rw [← he, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, he r⟩
  have hmn : m = n := by
    have hL : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularLocalRing.of_ringEquiv e
    have h3 := hL.spanFinrank_maximalIdeal
    rw [maximal_ideal_span_finrank_eq_n Y hK b q hq, ← ringKrullDim_eq_of_ringEquiv e, ← hz.2] at h3
    exact_mod_cast h3.symm
  subst hmn
  have hp : ∀ i, Prime (z i) := regular_sequence_elements_prime_in_regular_local_ring hz
  have hnd : ∀ i j, i ≠ j → ¬ z i ∣ z j := fun i j hij =>
    regular_seq_elements_not_divide hz hij
  obtain ⟨u, a, h_factor_nonzero⟩ := factor_nonzero_elem_via_prime_powers z hp S h0 delta_bound_hypothesis
  have hh : h ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨l, u', hl⟩ := generator_of_span_in_local_ring ε hh span_eps_eq_span_h
  have norm_nonneg_z : ∀ i, φ (z i) ≠ 0 := fun i => by
    rw [ne_eq, ← map_zero φ, hφ.eq_iff]
    exact (hp i).ne_zero
  have hP0 : ∏ i, φ (z i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (norm_nonneg_z i)
  have hU : ∀ w : (X.presheaf.stalk y)ˣ, φ w ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have h_phi_expand : φ (ε l) = φ (u' * u : (X.presheaf.stalk y)ˣ) * ∏ i, φ (z i) ^ a i := by
    rw [hl, h_factor_nonzero, ← mul_assoc, map_mul, map_prod]
    simp only [map_pow, Units.val_mul]
  obtain ⟨β, hβ⟩ := (hO _).mp hv'
  obtain ⟨α, hα⟩ := (hO _).mp frame_derivative_formula
  refine ⟨fun i => φ (z i), a, l, fun i => ⟨(hO _).mpr ⟨z i, rfl⟩, norm_nonneg_z i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw hq'
    obtain ⟨ω, rfl⟩ := (hO _).mp hw
    obtain ⟨ρ, hρ⟩ := (hO _).mp hq'
    have key : ω * ∏ j ∈ Finset.univ.erase i, z j = ρ * z i := by
      apply hφ
      rw [map_mul, map_mul, hρ, map_prod, div_mul_cancel₀ _ (norm_nonneg_z i)]
    have hdvd : z i ∣ ω * ∏ j ∈ Finset.univ.erase i, z j := ⟨ρ, by rw [key, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hdvd with ⟨τ, hτ⟩ | hd
    · exact (hO _).mpr ⟨τ, by rw [hτ, map_mul, mul_div_cancel_left₀ _ (norm_nonneg_z i)]⟩
    · obtain ⟨j, hj, hdj⟩ := ((hp i).dvd_finsetProd_iff _).mp hd
      exact absurd hdj (hnd i j (Finset.ne_of_mem_erase hj).symm)
  · intro w hw
    obtain ⟨r, rfl⟩ := (hO _).mp hw
    have h_deformation : Ideal.span (Set.range (e ∘ z)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
      rw [Set.range_comp, ← Ideal.map_span, hz.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    obtain ⟨c, hc⟩ := kaehler_differential_decomposition Y b q hq (e ∘ z) h_deformation (e r)
    refine ⟨fun i => localization_at_prime_to_field _ q (c i), fun i => (membership_in_valuation_ring Y b q _).mpr ⟨c i, rfl⟩, ?_⟩
    simpa only [Function.comp_apply, he] using hc
  · rw [hG, h_phi_expand]
    exact mul_ne_zero (mul_ne_zero (hU _) hP0) (pow_ne_zero _ cons_le_sum_pairs)
  · refine (hO _).mpr ⟨(↑(u' * u)⁻¹ : X.presheaf.stalk y) * β ^ d, ?_⟩
    rw [map_mul, map_pow, hβ, hG, h_phi_expand, map_units_inv]
    field_simp [hU (u' * u), hP0, cons_le_sum_pairs]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ cons_le_sum_pairs)]
  · intro l'
    have hm : ε l' ∈ Ideal.span {h} := span_eps_eq_span_h ▸ Ideal.subset_span ⟨l', rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
    refine (hO _).mpr ⟨t * u * α ^ d, ?_⟩
    rw [hG, ← ht, h_factor_nonzero, map_mul, map_mul, map_mul, map_mul, map_pow, hα, map_prod]
    simp only [map_pow]
    field_simp [hP0]

theorem kaehler_differential_global_spanning [CharZero k] {Y₀ : auxiliary_polynomial_system_height_bound_transcendence k K} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k)} {h_complexity_nn : Spec (CommRingCat.of K) ⟶ X₀}
    {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.local_deriv_bound b)) ⟶ X₀} (hc₀ : affine_chart_covering_condition Y₀ f₀ h_complexity_nn ι₀)
    (hg₀ : specializes_from_closed_point h_complexity_nn) {n s d : ℕ} (hK : has_transcendence_basis k K n) {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
    {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.local_deriv_bound c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, stalk_to_field_map h_complexity_nn hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        stalk_ideal J₀ x = Ideal.span (Set.range e))
    {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ X}
    (hc : affine_chart_covering_condition Y F η ι) (hg : specializes_from_closed_point η) (π : X ⟶ X₀) (hπ : η ≫ π = h_complexity_nn)
    (h_locally_principal_4 : ideal_sheaf_smooth_resolution.locally_principal_ideal (J₀.comap π)) (h_regular_embedding_2 : ideal_sheaf_smooth_resolution.is_regular_embedding (J₀.comap π).radical)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.local_deriv_bound b)] (b₀ : Fin (Y₀.M + 1))
    (hb : Y₀.local_deriv_bound b₀ ≤ Y.local_deriv_bound b) (q : PrimeSpectrum (Y.local_deriv_bound b)) (hq : q.asIdeal.IsMaximal) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.stalk_image_subring b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.stalk_image_subring b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.stalk_image_subring b q →
          w / z i ∈ Y.stalk_image_subring b q) ∧
      (∀ w ∈ Y.stalk_image_subring b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.stalk_image_subring b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.stalk_image_subring b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.stalk_image_subring b q := by
  have : IsIntegral X := fiber_family_implies_integral hc
  obtain ⟨e, he⟩ := fiber_family_stalk_ring_iso hc hg b q _ rfl
  have val_le_one_imp_mem : ∀ r, stalk_to_field_map η hg ((ι b).base q) r ∈ Y.stalk_image_subring b q := fun r =>
    (membership_in_valuation_ring Y b q _).mpr ⟨e r, he r⟩
  obtain ⟨-, hcov, -⟩ := id hc₀
  obtain ⟨c, q₀, hq₀⟩ := hcov (π.base ((ι b).base q))
  obtain ⟨e₀, he₀, h_disjoint_surj_2⟩ := hJ₀ _ c q₀ hq₀
  obtain ⟨h_fiber_stalk_iso, fiber_stalk_iso⟩ := fiber_family_stalk_ring_iso hc₀ hg₀ c q₀ _ hq₀
  have hE : stalk_ideal (J₀.comap π) ((ι b).base q) =
      Ideal.span (Set.range fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) := by
    rw [ideal_sheaf_comap_stalk_eq, h_disjoint_surj_2, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨U, hh, hU, hm, h_encard_le⟩ := h_locally_principal_4 ((ι b).base q)
  have span_eps_eq_span_h : stalk_ideal (J₀.comap π) ((ι b).base q) =
      Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh} := by
    rw [ideal_stalk_via_germ _ U hU, h_encard_le, Ideal.map_span, Set.image_singleton]
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have height_bound_with_discriminant_height_and_lattice_definitions : (X.presheaf.germ U.1 _ hU).hom hh ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hm
      (germ_injective_of_isIntegral X _ hU (h0.trans (map_zero _).symm))
  obtain ⟨hreg, U', hU', m, cubic_polynomial_log_height_main_inequality, S, h_cubic_bound_11, h_mul_le_12⟩ := h_regular_embedding_2 ((ι b).base q)
  have delta_bound_hypothesis : (Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh}).radical =
      Ideal.span {∏ i ∈ S, (X.presheaf.germ U'.1 _ hU').hom (cubic_polynomial_log_height_main_inequality i)} := by
    rw [← span_eps_eq_span_h, ← ideal_sheaf_radical_stalk, ideal_stalk_via_germ _ U' hU', h_mul_le_12, Ideal.map_span,
      Set.image_singleton, map_prod]
  have eventually_near_zero_2 : ∀ w ∈ Y.local_deriv_bound b, w ∈ Y.stalk_image_subring b q := fun w hw =>
    ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hw⟩
  have frame_derivative_formula : Y₀.x c / Y₀.x b₀ ∈ Y.stalk_image_subring b q :=
    eventually_near_zero_2 _ (hb (Algebra.subset_adjoin ⟨c, rfl⟩))
  have hv' : (Y₀.x c / Y₀.x b₀)⁻¹ ∈ Y.stalk_image_subring b q := by
    rw [inv_div]
    set a : Y₀.local_deriv_bound c := ⟨Y₀.x b₀ / Y₀.x c, Algebra.subset_adjoin ⟨b₀, rfl⟩⟩
    have h1 := fiber_stalk_iso (h_fiber_stalk_iso.symm (algebraMap _ _ a))
    rw [RingEquiv.apply_symm_apply] at h1
    have h3 : (a : K) = stalk_to_field_map h_complexity_nn hg₀ _ (h_fiber_stalk_iso.symm (algebraMap _ _ a)) :=
      (localization_lift_respects_algebra_map _ q₀ a).symm.trans h1
    have h2 := generic_point_stalk_map_natural π hg₀ hg hπ ((ι b).base q) (h_fiber_stalk_iso.symm (algebraMap _ _ a))
    change (a : K) ∈ Y.stalk_image_subring b q
    rw [h3, ← h2]
    exact val_le_one_imp_mem _
  have cons_le_sum_pairs : Y₀.x c / Y₀.x b₀ ≠ 0 := div_ne_zero (Y₀.x_ne c) (Y₀.x_ne b₀)
  obtain ⟨h_size_bound_12, a, l, h1, h2, h3, h4, h5⟩ := kaehler_differential_spanning_kaehler_differential_smoothness hg hK b q hq _ e he
    (fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) _ height_bound_with_discriminant_height_and_lattice_definitions (hE.symm.trans span_eps_eq_span_h) hreg _ h_cubic_bound_11 S
    delta_bound_hypothesis _ frame_derivative_formula hv' cons_le_sum_pairs (fun l => aeval Y₀.x (g l) / Y₀.x b₀ ^ d) (fun l => by
      dsimp only
      rw [generic_point_stalk_map_natural π hg₀ hg hπ _ (e₀ l), he₀ l, div_pow]
      field_simp [Y₀.x_ne c, Y₀.x_ne b₀])
  refine ⟨h_size_bound_12, a, l, h1, h2, fun h => h3 (by simp only [h, zero_div]), h4, h5⟩

end kaehler_differential_smoothness

open kaehler_differential_smoothness in
theorem prop_def_b_holds : smooth_transcendence_witness_existence := by
  intro h_prop_5 h_intro_assumption h_intro_46 h_intro_75 k K _ _ _ _ Y₀ n s d g hK hg kernel_nonzero
  obtain ⟨X₀, f₀, ι₀, h_complexity_nn, hc₀⟩ := h_intro_46 k K Y₀
  have h_deriv_bound_8 : affine_chart_covering_condition Y₀ f₀ h_complexity_nn ι₀ := hc₀
  have hg₀ := fiber_family_implies_generic_point h_deriv_bound_8
  obtain ⟨J₀, hJ₀⟩ := exists_ideal_sheaf_data_with_stalk_property h_deriv_bound_8 hg₀ g hg
  obtain ⟨t₀, ht₀, smoothness_result⟩ := exists_smooth_point_kaehler_differential_smoothness h_prop_5 ⟨ι₀, h_complexity_nn, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, hη₁, hch₁⟩ := h_intro_75 k K Y₀ X₀ f₀ h_complexity_nn t₀ ⟨ι₀, hc₀⟩ ht₀
  have hg₁ := fiber_family_implies_generic_point hc₁
  have := fiber_family_implies_integral hc₁
  have := smoothness_result
  have : QuasiCompact (t₀.top_stratum_inclusion ≫ f₀) := quasi_compact_from hc₁
  have hJ₁ : J₀.comap t₀.top_stratum_inclusion ≠ ⊥ := comap_ideal_nontrivial h_deriv_bound_8 hg₀ hJ₀ kernel_nonzero t₀.top_stratum_inclusion hg₁ hη₁
  obtain ⟨t₁, ht₁, h_t1_prop, h_locally_principal_4, h_regular_embedding_2⟩ := h_intro_assumption k t₀.top (t₀.top_stratum_inclusion ≫ f₀) (J₀.comap t₀.top_stratum_inclusion) hJ₁
  obtain ⟨Y, η₂, ⟨ι₂, hc₂⟩, hη₂, hch₂⟩ := h_intro_75 k K Y₁ t₀.top (t₀.top_stratum_inclusion ≫ f₀) η₁ t₁ ⟨ι₁, hc₁⟩ ht₁
  have hg₂ := fiber_family_implies_generic_point hc₂
  rw [← Scheme.IdealSheafData.comap_comp] at h_locally_principal_4
  rw [support_comap_eq_radical, ← Scheme.IdealSheafData.comap_comp] at h_regular_embedding_2
  refine ⟨Y, fun b => ?_⟩
  have quadratic_form_bound_by_rank : Algebra.Smooth k (Y.local_deriv_bound b) := algebra_smooth_from_smooth hc₂ h_t1_prop b
  obtain ⟨b₁, hb₁⟩ := hch₂ b
  obtain ⟨b₀, hb₀⟩ := hch₁ b₁
  refine ⟨quadratic_form_bound_by_rank, b₀, hb₀.trans hb₁, fun q hq => ?_⟩
  exact kaehler_differential_global_spanning h_deriv_bound_8 hg₀ hK hJ₀ hc₂ hg₂ (t₁.top_stratum_inclusion ≫ t₀.top_stratum_inclusion)
    (by rw [← Category.assoc, hη₂, hη₁]) h_locally_principal_4 h_regular_embedding_2 b b₀ (hb₀.trans hb₁) q hq

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
