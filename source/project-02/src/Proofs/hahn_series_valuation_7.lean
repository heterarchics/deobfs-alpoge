import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V Module IntermediateField Polynomial WithZero smooth_proper_integral_curve ultraproduct_valuation_hierarchy height_bound_conjectures_2
open scoped Classical LaurentSeries

namespace hahn_leading_coeff_integrality

theorem valuation_subalgebra_mem_iff {k M : Type} [Field k] [Field M] [Algebra k M] (j : M →ₐ[k] k⸨X⸩) (a : k⸨X⸩) :
    a ∈ valuation_adjoin_subalgebra j ↔ ∃ f, Field.field_membership_via_valuation_subring j f ∧ j f = a := by
  refine ⟨fun h => ?_, fun ⟨f, h, e⟩ => Algebra.subset_adjoin ⟨f, h, e⟩⟩
  replace h : a ∈ Algebra.adjoin k (j '' {f | Field.field_membership_via_valuation_subring j f}) := h
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h
  | algebraMap c => exact ⟨_, fun _ h _ => h c, j.commutes c⟩
  | add _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f + g, fun W a b => add_mem (h W a b) (h' W a b), map_add _ _ _⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨f, h, rfl⟩ := h
    obtain ⟨g, h', rfl⟩ := h'
    exact ⟨f * g, fun W a b => mul_mem (h W a b) (h' W a b), map_mul _ _ _⟩

def hahn_leading_coeff_mul_hom (k : Type) [Field k] : k⸨X⸩ →*₀ k where
  toFun := HahnSeries.leadingCoeff
  map_zero' := HahnSeries.leadingCoeff_zero
  map_one' := HahnSeries.leadingCoeff_one
  map_mul' x y := HahnSeries.leadingCoeff_mul x y

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : place_type_measure_minkowski_constructions K L} {J : L →ₐ[K] K⸨X⸩}

theorem hahn_order_preserved (h : ∀ f, x.1 f ≤ 1 ↔ 0 ≤ (J f).order) {τ : L} (hτ : (J τ).order = 1) (z : L) :
    (J z).order = x.to_fin_conversion z := by
  have t0 : τ ≠ 0 := fun e => by simp [e] at hτ
  have ne : ∀ {z : L}, z ≠ 0 → J z ≠ 0 := fun e => (map_ne_zero J).2 e
  have power_2 : ∀ n : ℤ, (J (τ ^ n)).order = n := fun n => by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [HahnSeries.order_pow, hτ]
    · rw [zpow_neg, map_inv₀, hahn_series_order_and_maps.valuation_order_inv (ne (zpow_ne_zero _ t0))]
      simp [HahnSeries.order_pow, hτ]
  have one : ∀ z ≠ 0, (J z).order = 0 → x.to_fin_conversion z = 0 := fun z z0 e => by
    have a := (x.valuation_le_one_implies_int_val_nonneg z).2 ((h z).2 e.ge)
    have b := (x.valuation_le_one_implies_int_val_nonneg z⁻¹).2 ((h _).2 (by rw [map_inv₀, hahn_series_order_and_maps.valuation_order_inv (ne z0), e, neg_zero]))
    rw [← zpow_neg_one, x.valuation_int_pow_scales] at b
    omega
  have key : ∀ z ≠ 0, x.to_fin_conversion z = (J z).order * x.to_fin_conversion τ := fun z z0 => by
    have p := zpow_ne_zero (-(J z).order) t0
    have := one _ (mul_ne_zero z0 p) (by rw [map_mul, HahnSeries.order_mul (ne z0) (ne p), power_2, add_neg_cancel])
    rw [x.height_one_valuation_mul z0 p, x.valuation_int_pow_scales] at this
    linarith
  have e := key _ x.valuation_uniformizer_properties.2.2
  rw [x.valuation_uniformizer_properties.2.1] at e
  have e' := Int.eq_one_of_mul_eq_one_left ((x.valuation_le_one_implies_int_val_nonneg τ).2 ((h τ).2 (by omega))) e.symm
  rcases eq_or_ne z 0 with rfl | z0
  · simp [place_type_measure_minkowski_constructions.to_fin_conversion]
  · rw [key z z0, e', mul_one]

theorem valuation_residue_unique (h : ∀ z, (J z).order = x.to_fin_conversion z) {z : L} (hz : x.to_fin_conversion z = 0) : x.ev z = hahn_leading_coeff_mul_hom K (J z) := by
  refine x.valuation_residue_unique ?_
  set w := z - algebraMap K L (hahn_leading_coeff_mul_hom K (J z)) with hw
  rcases eq_or_ne w 0 with e | kronecker_delta_index
  · simp [e]
  rw [← x.valuation_of_over_prime_positive kronecker_delta_index, ← h]
  by_contra! c
  refine hahn_series_order_and_maps.order_coeff_nonzero ((map_ne_zero J).2 kronecker_delta_index) ?_
  generalize (J w).order = n at c
  rw [hw, map_sub, J.commutes, hahn_series_order_and_maps.algebra_map_hahn_series_eq_C_hahn_series_order_and_maps K K, HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases c.eq_or_lt with rfl | c
  · rw [HahnSeries.coeff_single_same, sub_eq_zero]
    change _ = (J z).leadingCoeff
    rw [HahnSeries.leadingCoeff_eq, h, hz]
  · rw [HahnSeries.coeff_single_of_ne c.ne, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rwa [h, hz])

theorem exists_point_with_bounded_evaluation : ∃ τ, x.to_fin_conversion τ = 1 ∧ hahn_leading_coeff_mul_hom K (J τ) = 1 := by
  have c : hahn_leading_coeff_mul_hom K (J x.u) ≠ 0 := (_root_.map_ne_zero _).2 ((map_ne_zero J).2 x.valuation_uniformizer_properties.2.2)
  refine ⟨algebraMap K L (hahn_leading_coeff_mul_hom K (J x.u))⁻¹ * x.u, ?_, ?_⟩
  · rw [x.height_one_valuation_mul (by simpa using x.valuation_uniformizer_properties.2.2) x.valuation_uniformizer_properties.2.2, x.valuation_complex_scalar_zero, x.valuation_uniformizer_properties.2.1, zero_add]
  · rw [map_mul, map_mul, J.commutes, hahn_series_order_and_maps.algebra_map_hahn_series_eq_C_hahn_series_order_and_maps K K]
    change HahnSeries.leadingCoeff _ * _ = _
    rw [HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]
    exact inv_mul_cancel₀ c

theorem agree_off_iff [IsAlgClosed K] [transcendence_cone_data K L] (h : ∀ z, (J z).order = x.to_fin_conversion z) (z : L) :
    Field.field_membership_via_valuation_subring J z ↔ ∀ P ≠ x, P.1 z ≤ 1 := by
  refine ⟨fun H P hP => ?_, fun H W hW ⟨y, hy, hy'⟩ => ?_⟩
  · obtain ⟨w, a, b⟩ := distinct_valuations_separating_element_valuation_derivation_degree hP.symm
    refine H P.1.valuationSubring (valuation_unit_bound_valuation_derivation_degree P) ⟨w, b.le, ?_⟩
    rw [h, ← not_le, x.valuation_le_one_implies_int_val_nonneg, not_le]
    exact a
  · rcases eq_or_ne W ⊤ with rfl | t
    · trivial
    obtain ⟨P, hP⟩ := valuation_subring_gives_place W t hW
    refine (hP z).2 (H P ?_)
    rintro rfl
    rw [h, ← not_le, P.valuation_le_one_implies_int_val_nonneg] at hy'
    exact hy' ((hP y).1 hy)

theorem finite_type_subalgebra_integral_element_exists [IsAlgClosed K] [transcendence_cone_data K L] {F : Type} [Field F] [Algebra F K] (A : Subalgebra F F⸨X⸩)
    [Algebra.FiniteType F A] (ψ : A →+* L) (h : ∀ z, (J z).order = x.to_fin_conversion z)
    (hψ : ∀ a, J (ψ a) = hahn_series_order_and_maps.hahn_series_map_alg_hom F K a) (hA : valuation_adjoin_subalgebra J = cast_succ_2 A K) :
    ∃ τ, subalgebra_compatibility A ψ x τ := by
  obtain ⟨τ, h1, h2⟩ := exists_point_with_bounded_evaluation (x := x) (J := J)
  have t0 : τ ≠ 0 := fun e => by simp [e] at h2
  have hA' : valuation_adjoin_subalgebra J = (Algebra.adjoin K (Set.range ψ)).map J := by
    rw [hA, AlgHom.map_adjoin]
    change Algebra.adjoin K ((fun y : F⸨X⸩ => y.map (algebraMap F K)) '' A) = _
    congr 1
    ext s
    exact ⟨fun ⟨a, b, e⟩ => ⟨_, ⟨⟨a, b⟩, rfl⟩, (hψ _).trans e⟩, fun ⟨_, ⟨a, rfl⟩, e⟩ => ⟨a, a.2, (hψ a).symm.trans e⟩⟩
  have hm : ∀ z, z ∈ Algebra.adjoin K (Set.range ψ) ↔ ∀ P ≠ x, P.1 z ≤ 1 := fun z => by
    rw [← agree_off_iff h]
    refine ⟨fun H => ?_, fun H => ?_⟩
    · obtain ⟨f, a, e⟩ := (valuation_subalgebra_mem_iff J (J z)).1 (hA' ▸ ⟨z, H, rfl⟩)
      exact J.injective e ▸ a
    · obtain ⟨f, a, e⟩ : J z ∈ (Algebra.adjoin K (Set.range ψ)).map J := hA' ▸ (valuation_subalgebra_mem_iff J (J z)).2 ⟨z, H, rfl⟩
      exact J.injective e ▸ a
  have o : ∀ a, x.to_fin_conversion (ψ a) = a.1.order := fun a => by rw [← h, hψ, hahn_series_order_and_maps.map_preserves_order]
  refine ⟨τ, fun c => J.injective ?_, ‹_›, h1, fun a => ⟨o a, ?_⟩,
    fun a => (hm _).1 (Algebra.subset_adjoin ⟨a, rfl⟩), fun k z hz => ?_⟩
  · change J _ = J _
    rw [hψ, J.commutes, Subalgebra.coe_algebraMap, AlgHom.commutes, hahn_series_order_and_maps.algebra_map_hahn_series_eq_C_hahn_series_order_and_maps K K,
      hahn_series_order_and_maps.algebra_map_hahn_series_eq_C_hahn_series_order_and_maps F K]
    rfl
  · rw [valuation_residue_unique h, map_div₀, map_div₀, map_zpow₀, map_zpow₀, h2, one_zpow, div_one, hψ]
    · change (hahn_series_order_and_maps.hahn_series_map_alg_hom F K a).leadingCoeff = _
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hahn_series_order_and_maps.map_preserves_order]
      rfl
    · rcases eq_or_ne (ψ a) 0 with e | e
      · simp [e, place_type_measure_minkowski_constructions.to_fin_conversion]
      · rw [div_eq_mul_inv, ← zpow_neg, x.height_one_valuation_mul e (zpow_ne_zero _ t0), x.valuation_int_pow_scales, o, h1]
        ring
  · have : z ∈ (Algebra.adjoin K (Set.range ψ)).toSubmodule := (hm z).2 fun P hP => by
      simpa [hP] using mem_bounded_iff_valuation_bound.1 hz P
    rw [Algebra.adjoin_eq_span] at this
    refine Submodule.span_mono ?_ this
    exact (Submonoid.closure_le (S := ψ.range.toSubmonoid)).2 subset_rfl

end hahn_leading_coeff_integrality
open hahn_leading_coeff_integrality

theorem main_result_under_hypothesis_valuation_approximation_hierarchy (_h : prop_level_10_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.pair_factorization_property_valuation_approximation_hierarchy := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y j I G hj hI
  let _ : Algebra P.C.field L := ι.toAlgebra
  let _ : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field L := .of_algebraMap_eq fun c => (G.const c).symm
  obtain ⟨J, h1, h2, h3⟩ := hahn_series_order_and_maps opaque_instance_construction (pushout_adjoin_membership_2 opaque_instance_construction) F P.C.field K L
    (pole_instance.words' F P.C).1 ‹_› G.top j hj.1
  obtain ⟨hA, I', hI', -, -, hd⟩ := pole_instance.pair_existence_statement_theorem F P j hj
  choose g hg using fun a : valuation_adjoin_subalgebra j => ((valuation_subalgebra_mem_iff j a).1 a.2).imp fun _ h => h.2
  have inj : Function.Injective j := j.injective
  let φ : valuation_adjoin_subalgebra j →+* P.C.field :=
    { toFun := g
      map_one' := inj (by simp [hg])
      map_mul' := fun a b => inj (by simp [hg])
      map_zero' := inj (by simp [hg])
      map_add' := fun a b => inj (by simp [hg]) }
  obtain ⟨t, ht⟩ := hj.1
  have ho := hahn_order_preserved (x := x) (h3 x.1.valuationSubring fun f => (G.point f).trans (hj.2 f).symm) (τ := ι t)
    ((congrArg _ (h1 t)).trans ((hahn_series_order_and_maps.map_preserves_order F K _).trans ht))
  have := hA.1
  obtain ⟨τ, hτ⟩ := finite_type_subalgebra_integral_element_exists (valuation_adjoin_subalgebra j) (ι.comp φ) ho
    (fun a => (h1 (g a)).trans (congrArg (hahn_series_order_and_maps.hahn_series_map_alg_hom F K) (hg a))) h2
  obtain rfl : I = I' := Ideal.ext fun a => (hI _ a (hg a)).trans (hI' _ a (hg a)).symm
  exact ⟨_, τ, hτ, G.degree.trans hd.symm, fun a ha => G.divisor _ ((hI _ a (hg a)).1 ha)⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
