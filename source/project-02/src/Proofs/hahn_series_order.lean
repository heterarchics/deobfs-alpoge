import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



namespace hahn_series_order_and_maps

open height_bound_conjectures_2 IntermediateField
open scoped LaurentSeries

theorem order_coeff_nonzero {R : Type} [Zero R] {x : HahnSeries ℤ R} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hx

theorem hahn_series_order_nonneg_iff {R : Type} [Zero R] (x : HahnSeries ℤ R) :
    0 ≤ x.order ↔ ∀ n < 0, x.coeff n = 0 := by
  constructor
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)
  · intro h
    by_contra hlt
    push Not at hlt
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hlt
    exact order_coeff_nonzero hx (h _ hlt)

theorem valuation_order_inv {F : Type} [Field F] {x : F⸨X⸩} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at h
  omega

section
variable (k k' : Type) [Field k] [Field k'] [Algebra k k']

def hahn_series_map_alg_hom : k⸨X⸩ →ₐ[k] k'⸨X⸩ where
  toFun x := x.map (algebraMap k k')
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := by
    ext n
    have := congrArg (fun s : k'⸨X⸩ => s.coeff n)
      (HahnSeries.map_mul (Γ := ℤ) ((algebraMap k k' : k →+* k') : k →ₙ+* k')
        (x := x) (y := y))
    exact this
  map_zero' := by
    ext
    simp
  map_add' x y := by
    ext
    simp
  commutes' a := by
    ext n
    have h1 : (algebraMap k k⸨X⸩ a) = HahnSeries.C a := by
      rw [HahnSeries.algebraMap_apply']
      simp
    have h2 : (algebraMap k k'⸨X⸩ a) = HahnSeries.C (algebraMap k k' a) := by
      rw [HahnSeries.algebraMap_apply']
      simp [PowerSeries.algebraMap_apply]
    rw [h1, h2, HahnSeries.map_coeff, HahnSeries.C_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp

theorem algebra_map_hahn_series_eq_C_hahn_series_order_and_maps (a : k) :
    algebraMap k k'⸨X⸩ a = HahnSeries.C (algebraMap k k' a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply]

theorem map_coeff_eq_algebra_map_coeff (x : k⸨X⸩) (n : ℤ) :
    (hahn_series_map_alg_hom k k' x).coeff n = algebraMap k k' (x.coeff n) := rfl

theorem map_preserves_order (x : k⸨X⸩) : (hahn_series_map_alg_hom k k' x).order = x.order := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : hahn_series_map_alg_hom k k' x ≠ 0 := by
    intro h
    apply order_coeff_nonzero hx
    have := congrArg (fun s : k'⸨X⸩ => s.coeff x.order) h
    simpa [map_coeff_eq_algebra_map_coeff] using this
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [map_coeff_eq_algebra_map_coeff]
    simpa using order_coeff_nonzero hx
  · by_contra hlt
    push Not at hlt
    have := order_coeff_nonzero hx'
    rw [map_coeff_eq_algebra_map_coeff, HahnSeries.coeff_eq_zero_of_lt_order hlt, map_zero] at this
    exact this rfl

def base_field_embedding : k' →ₐ[k] k'⸨X⸩ where
  toRingHom := algebraMap k' k'⸨X⸩
  commutes' a := by
    change algebraMap k' k'⸨X⸩ (algebraMap k k' a) = algebraMap k k'⸨X⸩ a
    rw [algebra_map_hahn_series_eq_C_hahn_series_order_and_maps k' k', algebra_map_hahn_series_eq_C_hahn_series_order_and_maps k k']
    simp

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K'] [Algebra.IsPushout k K k' K']

def lift (j : K →ₐ[k] k⸨X⸩) : K' →ₐ[k'] k'⸨X⸩ :=
  { (Algebra.pushoutDesc K' ((hahn_series_map_alg_hom k k').comp j) (base_field_embedding k k')
      (fun _ _ => mul_comm _ _)).toRingHom with
    commutes' := fun a => by
      have := Algebra.pushoutDesc_right K' ((hahn_series_map_alg_hom k k').comp j) (base_field_embedding k k')
        (fun _ _ => mul_comm _ _) a
      convert this using 1
      rfl }

theorem lift_commutes_with_algebra_map_hahn_series_order_and_maps (j : K →ₐ[k] k⸨X⸩) (f : K) :
    lift (K' := K') j (algebraMap K K' f) = hahn_series_map_alg_hom k k' (j f) :=
  Algebra.pushoutDesc_left K' ((hahn_series_map_alg_hom k k').comp j) (base_field_embedding k k') _ f

end

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

omit [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'] in
theorem lift_order_nonneg_implies_coeff_order_nonneg (j : K →ₐ[k] k⸨X⸩) (J : K' →ₐ[k'] k'⸨X⸩)
    (left_kernel_of_one_minus_eps : ∀ f, J (algebraMap K K' f) = hahn_series_map_alg_hom k k' (j f)) {ι : Type}
    (b : Module.Basis ι k k') (s : Finset ι) (c : ι → K)
    (h : 0 ≤ (J (∑ i ∈ s, algebraMap K K' (c i) * algebraMap k' K' (b i))).order) :
    ∀ i ∈ s, 0 ≤ (j (c i)).order := by
  rw [hahn_series_order_nonneg_iff] at h
  have key : ∀ n < 0, ∀ i ∈ s, (j (c i)).coeff n = 0 := by
    intro n hn
    have h1 := h n hn
    have h2 : ∑ i ∈ s, (j (c i)).coeff n • b i = 0 := by
      rw [← h1, map_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, left_kernel_of_one_minus_eps, AlgHom.commutes, algebra_map_hahn_series_eq_C_hahn_series_order_and_maps k' k', HahnSeries.C_apply,
        HahnSeries.coeff_mul_single_zero, map_coeff_eq_algebra_map_coeff, Algebra.smul_def]
      simp
    exact linearIndependent_iff'.mp b.linearIndependent s _ h2
  intro i hi
  rw [hahn_series_order_nonneg_iff]
  exact fun n hn => key n hn i hi

theorem mem_R_iff_zero [Algebra.IsPushout k K k' K'] [Algebra.IsAlgebraic k k'] (j : K →ₐ[k] k⸨X⸩)
    (J : K' →ₐ[k'] k'⸨X⸩) (left_kernel_of_one_minus_eps : ∀ f, J (algebraMap K K' f) = hahn_series_map_alg_hom k k' (j f)) (z : K)
    (hz : (j z).order = 1) (W : ValuationSubring K')
    (hW : ∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) (f : K') :
    f ∈ W ↔ 0 ≤ (J f).order := by
  have hk : ∀ a : k, algebraMap k K' a ∈ W := by
    intro a
    rw [IsScalarTower.algebraMap_apply k K K', hW, AlgHom.commutes]
    rw [algebra_map_hahn_series_eq_C_hahn_series_order_and_maps k k, HahnSeries.order_C]
  have hk' : ∀ a : k', algebraMap k' K' a ∈ W := by
    intro a
    obtain ⟨p, hp, hpa⟩ := Algebra.IsIntegral.isIntegral (R := k) a
    let φ : k →+* W :=
      { toFun := fun c => ⟨algebraMap k K' c, hk c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x y) }
    have hcomp : (algebraMap W K').comp φ = algebraMap k K' := by
      ext c
      rfl
    have hint : IsIntegral W (algebraMap k' K' a) := by
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def,
        Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, hpa, map_zero]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hy]
    exact y.2
  have hle : ∀ f, 0 ≤ (J f).order → f ∈ W := by
    intro f hf
    let b := Module.Basis.ofVectorSpace k k'
    let B := (Algebra.IsPushout.out (R := k) (S := K) (R' := k') (S' := K')).basis b
    have hB : ∀ i, B i = algebraMap k' K' (b i) := fun i => by
      rw [IsBaseChange.basis_apply]
      rfl
    have hf' : f = ∑ i ∈ (B.repr f).support,
        algebraMap K K' (B.repr f i) * algebraMap k' K' (b i) := by
      conv_lhs => rw [← B.linearCombination_repr f]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Algebra.smul_def, hB]
    rw [hf'] at hf ⊢
    have hc := lift_order_nonneg_implies_coeff_order_nonneg j J left_kernel_of_one_minus_eps b _ _ hf
    exact sum_mem fun i hi => mul_mem ((hW _).2 (hc i hi)) (hk' _)
  refine ⟨fun h_orthogonal_6 => ?_, hle f⟩
  by_contra hneg
  push Not at hneg
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hneg
  have j_eq_inv_mul : (J (algebraMap K K' z)).order = 1 := by
    rw [left_kernel_of_one_minus_eps, map_preserves_order, hz]
  have norm_nonneg_z : J (algebraMap K K' z) ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at j_eq_inv_mul
    exact absurd j_eq_inv_mul (by norm_num)
  have h_upper_half : j z ≠ 0 := by
    intro h
    rw [h, HahnSeries.order_zero] at hz
    exact absurd hz (by norm_num)
  have h_fin_family : J f ≠ 0 := (map_ne_zero J).2 rational_in_zmultiples_implies_zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (J f).order = -(n : ℤ) := ⟨(-(J f).order).toNat, by omega⟩
  have hg0 : J (f * algebraMap K K' z ^ n) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero h_fin_family (pow_ne_zero _ norm_nonneg_z)
  have hg : (J (f * algebraMap K K' z ^ n)).order = 0 := by
    rw [map_mul, map_pow, HahnSeries.order_mul h_fin_family (pow_ne_zero _ norm_nonneg_z), HahnSeries.order_pow,
      j_eq_inv_mul, hn]
    simp
  have hgi : (f * algebraMap K K' z ^ n)⁻¹ ∈ W :=
    hle _ (by rw [map_inv₀, valuation_order_inv hg0, hg, neg_zero])
  have hmem : algebraMap K K' (z ^ n)⁻¹ ∈ W := by
    have : algebraMap K K' (z ^ n)⁻¹ = f * (f * algebraMap K K' z ^ n)⁻¹ := by
      rw [map_inv₀, map_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ rational_in_zmultiples_implies_zero, one_mul]
    rw [this]
    exact mul_mem h_orthogonal_6 hgi
  rw [hW, map_inv₀, map_pow, valuation_order_inv (pow_ne_zero _ h_upper_half), HahnSeries.order_pow, hz] at hmem
  simp at hmem
  omega

end

theorem integral_element_iff_in_ring (hG : cone_hypotheses) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (hK : purely_transcendental k K) (j : K →ₐ[k] k⸨X⸩) {φ : K} (hφ : Field.field_membership_via_valuation_subring j φ)
    (field_membership : (j φ).order < 0) (hφt : Transcendental k φ) (f : K) :
    Field.field_membership_via_valuation_subring j f ↔ f ∈ convex_closure k φ := by
  have hfin : FiniteDimensional k⟮φ⟯ K := (hG.conjecture_main_props k K hK.1).1 φ hφt
  obtain ⟨-, h_valuation_elem, fraction_surj, -, -⟩ := hG.closure k K φ hφt hfin
  have h_log_height_5 := (hG.transcendental_valuation k K hK.1 φ hφt).2.1
  have hφc : φ ∈ convex_closure k φ := by
    show IsIntegral _ φ
    exact isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ}))
  constructor
  · intro hf
    let A : Subring K := (convex_closure k φ).toSubring
    have : IsDedekindDomain A := h_valuation_elem
    have : IsFractionRing A K := by
      refine IsFractionRing.of_field A K fun x => ?_
      obtain ⟨c, hc, hc0, hcx⟩ := fraction_surj x
      have hermitian_matrix_eq : c ∈ convex_closure k φ := by
        show IsIntegral _ c
        exact isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {φ}))
      refine ⟨⟨c * x, hcx⟩, ⟨c, hermitian_matrix_eq⟩, ?_⟩
      exact (mul_div_cancel_left₀ x hc0).symm
    refine (hG.valuation_props K A ‹_› ‹_›).1 A le_rfl f fun W hW => ?_
    exact hf W (fun a => hW (Subalgebra.algebraMap_mem (convex_closure k φ) a)) ⟨φ, hW hφc, field_membership⟩
  · intro hf P hP hy
    exact (h_log_height_5 P hP).2 (hφ P hP hy) hf

theorem h_vanishes_on_U : algebraic_independence_and_adjoin_implies_valuation_order_extension := by
  intro hG e_le_c k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hgen j hz
  obtain ⟨h_push_eq, hK', group_morphism_eq_of_hom_eq⟩ := hG.preserves_trans_degree k K k' K' hK halg hgen
  have := h_push_eq
  have : PerfectField k' := Algebra.IsAlgebraic.perfectField k
  obtain ⟨z, hz⟩ := hz
  let J : K' →ₐ[k'] k'⸨X⸩ := lift j
  have left_kernel_of_one_minus_eps : ∀ f, J (algebraMap K K' f) = hahn_series_map_alg_hom k k' (j f) := lift_commutes_with_algebra_map_hahn_series_order_and_maps j
  have hW : ∀ W : ValuationSubring K', (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) →
      ∀ f, f ∈ W ↔ 0 ≤ (J f).order := fun W hW f => mem_R_iff_zero j J left_kernel_of_one_minus_eps z hz W hW f
  have h_le_add : transcendental_growth_condition k K _ := ((hG.field_valuation_2 k K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨φ, hφ, field_membership⟩ := hG.has_neg_order_element k K _ j h_le_add ⟨z, hz⟩
  have hPL := (hG.main_hypotheses_bundle k K _ j h_le_add ⟨z, hz⟩).2
  have hφt : Transcendental k φ := by
    intro h_intro_68
    obtain ⟨c, hc⟩ := hK.2 φ h_intro_68
    rw [← hc, AlgHom.commutes, algebra_map_hahn_series_eq_C_hahn_series_order_and_maps k k, HahnSeries.order_C] at field_membership
    exact lt_irrefl _ field_membership
  have hφ' : Field.field_membership_via_valuation_subring J (algebraMap K K' φ) := by
    intro P hP hy
    obtain ⟨y, h_y_exists_8, hy⟩ := hy
    have hQ : ∀ a : k, algebraMap k K a ∈ P.comap (algebraMap K K') := fun a => by
      show algebraMap K K' (algebraMap k K a) ∈ P
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' K']
      exact hP _
    by_cases hex : ∃ y ∈ P.comap (algebraMap K K'), (j y).order < 0
    · exact hφ _ hQ hex
    · push Not at hex
      have hQW : ∀ f, algebraMap K K' f ∈ P ↔ 0 ≤ (j f).order := fun f =>
        ⟨fun h => hex f h, fun h => hPL _ hQ hex f h⟩
      exact absurd ((hW P hQW y).1 h_y_exists_8) (not_le.2 hy)
  have h_j_order_neg : (J (algebraMap K K' φ)).order < 0 := by
    rw [left_kernel_of_one_minus_eps, map_preserves_order]
    exact field_membership
  have field_membership_set_eq : {f | Field.field_membership_via_valuation_subring J f} = (convex_closure k' (algebraMap K K' φ) : Set K') :=
    Set.ext fun f => integral_element_iff_in_ring hG hK' J hφ' h_j_order_neg (group_morphism_eq_of_hom_eq φ hφt).1 f
  have h_set_eq_singleton : {f | Field.field_membership_via_valuation_subring j f} = (convex_closure k φ : Set K) :=
    Set.ext fun f => integral_element_iff_in_ring hG hK j hφ field_membership hφt f
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := e_le_c k K k' K' hK halg hgen φ hφt
  refine ⟨J, fun f => left_kernel_of_one_minus_eps f, ?_, hW⟩
  show Algebra.adjoin k' (J '' {f | Field.field_membership_via_valuation_subring J f}) = Algebra.adjoin k'
    ((fun y : k⸨X⸩ => y.map (algebraMap k k')) ''
      (Algebra.adjoin k (j '' {f | Field.field_membership_via_valuation_subring j f})))
  rw [field_membership_set_eq, h_set_eq_singleton, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
  have e1 : Algebra.adjoin k (j '' (convex_closure k φ : Set K)) = (convex_closure k φ).map j := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq]
  have e2 : ∀ T : Set K', Algebra.adjoin k' (J '' (Algebra.adjoin k' T : Set K')) =
      Algebra.adjoin k' (J '' T) := fun T => by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_eq, AlgHom.map_adjoin]
  rw [e1, e2, Subalgebra.coe_map, Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ => left_kernel_of_one_minus_eps x

end hahn_series_order_and_maps

theorem hahn_series_order_and_maps : algebraic_independence_and_adjoin_implies_valuation_order_extension := by
  exact hahn_series_order_and_maps.h_vanishes_on_U

end bounded_height_framework.smooth_proper_integral_curve
