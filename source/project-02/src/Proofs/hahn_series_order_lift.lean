import Proofs.algebraic_integer_height_bound
import Proofs.hahn_series_base_change_3
import Proofs.number_field_compositum
import Proofs.laurent_pole_order

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
open integral_covering_and_lifting integral_covering_and_lifting.BaseChange differential_operator_structure differential_operator_structure.laurent_pole_base_change

variable {F : Type} [Field F]

private theorem hahn_series_algebra_map_is_constant {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem laurent_series_order_preserved {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := hahn_series_order_eq_eventual_arithmetic_properties (x := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem property_preserved_under_base_change_subalgebra_extension_existence (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : order_gap_property g A) : order_gap_property g (cast_succ_2 A E) := by
  have key : ∀ k : ℕ, (∃ f ∈ cast_succ_2 A E, f.order = -(k : ℤ)) ↔ ∃ f ∈ A, f.order = -(k : ℤ) := by
    intro k
    constructor
    · rintro ⟨f, hf, hk⟩
      by_cases h0 : f = 0
      · refine ⟨0, A.zero_mem, ?_⟩
        rw [h0, HahnSeries.order_zero] at hk
        rw [HahnSeries.order_zero]
        exact hk
      · obtain ⟨a, ha, -, hao⟩ := order_witnessed_in_subalgebra E hA.1 hf h0
        exact ⟨a, ha, hao.trans hk⟩
    · rintro ⟨a, ha, hk⟩
      exact ⟨_, map_mem_base_change E ha, (laurent_series_order_preserved (algebraMap F E) a).1.trans hk⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases h0 : f = 0
    · simp [h0]
    · obtain ⟨a, ha, -, hao⟩ := order_witnessed_in_subalgebra E hA.1 hf h0
      exact hao ▸ hA.1 a ha
  · have h_set_eq_singleton : {k : ℕ | ∀ f ∈ cast_succ_2 A E, f.order ≠ -(k : ℤ)} = {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} := by
      ext k
      have := key k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.2 ⟨f, hf, hk⟩
        exact h f' hf' hk'
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.1 ⟨f, hf, hk⟩
        exact h f' hf' hk'
    rw [h_set_eq_singleton]
    exact hA.2

private theorem extend_algebra_map_to_polynomial_algebra {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E R : Type} [Field E]
    [CommRing R] [Algebra F E] [Algebra F R] [Algebra E R] [IsScalarTower F E R] (κ : A →ₐ[F] R) :
    ∃ κ' : cast_succ_2 A E →ₐ[E] R, ∀ a : A, κ' ⟨a.1.map (algebraMap F E), map_mem_base_change E a.2⟩ = κ a := by
  set ψ : TensorProduct F E A →ₐ[E] R :=
    Algebra.TensorProduct.lift (Algebra.ofId E R) κ fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (tensor_product_to_base_change A E) (tensor_product_map_injective_laurent_pole_base_change hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (range_eq_base_change A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (range_eq_base_change A E).symm ⟨a.1.map (algebraMap F E), map_mem_base_change E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = tensor_product_to_base_change A E (1 ⊗ₜ a)
    rw [tensor_product_map_simple_tensor, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (range_eq_base_change A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E R) κ (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = κ a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem order_of_linear_combination_of_hahn_series {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have ideal_restriction_norm_bound : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk kernel_nonzero
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) kernel_nonzero
      rw [HahnSeries.coeff_smul, ideal_restriction_norm_bound k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have kernel_nonzero : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := hahn_series_order_eq_eventual_arithmetic_properties (htop ▸ kernel_nonzero) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, ideal_restriction_norm_bound k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem lift_approximation_across_scalar_tower {g n : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → cast_succ_2 A E →ₐ[E] E}
    (hχ : compatible_algebra_homomorphisms χ χ') {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : approximation_property_height_bound_conjectures_3 g χ v ι μ) :
    ∃ ι' : cast_succ_2 A E →ₐ[E] L⸨X⸩, approximation_property_height_bound_conjectures_3 g χ' w ι' (algebraMap E' L μ) := by
  classical
  let ρ := hahn_series_map_ring_hom_hahn_series_linear_maps (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, hahn_series_algebra_map_is_constant, hahn_series_algebra_map_is_constant, hahn_series_map_ring_hom_apply_base_change_3, HahnSeries.map_C,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := extend_nonneg_order_algebra_hom hA (E := E) κ
  obtain ⟨P, e, he, h_deformation⟩ := lift_coefficient_prescription E hA
  let φ : A → cast_succ_2 A E := fun a => ⟨a.1.map (algebraMap F E), map_mem_base_change E a.2⟩
  have hsum : ∀ d : A →₀ E', ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c • ι' a) =
      ρ (d.sum fun a c => c • ι a) := by
    intro d
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c • ι' a) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c • ι' (φ a)) (fun _ => zero_smul _ _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hι' a, hahn_series_map_ring_hom_apply_base_change_3, hahn_series_map_smul_base_change_3]
    rfl
  have complex_sign_to_zmod2 : ∀ (d : A →₀ E') (i : Fin n),
      ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c * algebraMap E L (χ' i a)) =
        algebraMap E' L (d.sum fun a c => c * algebraMap F E' (χ i a)) := by
    intro d i
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c * algebraMap E L (χ' i a)) (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c * algebraMap E L (χ' i (φ a))) (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ i a (φ a) rfl, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply F E' L]
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases rational_in_zmultiples_implies_zero : f = 0
    · subst rational_in_zmultiples_implies_zero
      simp
    obtain ⟨l, h_root_subfield, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (h_deformation f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => h_root_subfield hk
    have h_last_bound : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply rational_in_zmultiples_implies_zero
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' h_last_bound
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem h_last_bound
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho⟩ := nonzero_and_order_of_pole (he k (hsupp k hk)).2
      have hlc : (e k).leadingCoeff = 1 := by
        rw [HahnSeries.leadingCoeff_eq, ho]
        exact (he k (hsupp k hk)).2.1
      obtain ⟨h_analyticity_param, h_card_bound_11⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, hahn_series_map_ring_hom_apply_base_change_3]
      obtain ⟨hm1, exponential_inverse_for_level_two⟩ := laurent_series_order_preserved (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have hs_snd : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, exponential_inverse_for_level_two, h_card_bound_11]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, h_analyticity_param]; exact ho, hs_snd⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, hs_snd]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      have hm := pole_preserved_under_map E (he k (hsupp k hk)).2
      obtain ⟨h0, ho⟩ := nonzero_and_order_of_pole hm
      refine ⟨h0, ho, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, ho]
      exact hm.1
    have h_f_property_5 : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ cast_succ_2 A E := fun k hk =>
      map_mem_base_change E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (cast_succ_2 A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [h_f_property_5, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, algebra_map_mul_eq_smul, Algebra.algebraMap_self,
        RingHom.id_apply]
    have h_coeff_eq : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, algebra_map_mul_eq_smul, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have pushforward_nonzero : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    have h_eq_image := order_of_linear_combination_of_hahn_series l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) pushforward_nonzero hk₀ hmax
    have surj_witness_2 := order_of_linear_combination_of_hahn_series l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (pushforward_nonzero k hk)) hk₀ hmax
    rw [h_coeff_eq, h_f_property_5]
    refine ⟨surj_witness_2.1.trans h_eq_image.1.symm, ?_⟩
    rw [surj_witness_2.2, h_eq_image.2, h_eq_image.1, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨d, pair_zero_eq_encode_decode_state, rfl, ho, hlc, frame_derivative_formula, chi_eq_phi_minus_softplus⟩ := hι.2.2 k hk
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := laurent_series_order_preserved (algebraMap E' L) (d.sum fun a c => c • ι a)
    refine ⟨(d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ, _, rfl, ?_, ?_, fun m => ?_, fun i => ?_⟩
    · rw [hsum, hahn_series_map_ring_hom_apply_base_change_3, hm1, ho]
    · rw [hsum, hahn_series_map_ring_hom_apply_base_change_3, exponential_inverse_for_level_two, hlc, map_one]
    · rw [hsum, hahn_series_map_ring_hom_apply_base_change_3, HahnSeries.map_coeff]
      exact (hvw _).2 (frame_derivative_formula m)
    · rw [complex_sign_to_zmod2]
      exact (hvw _).2 (chi_eq_phi_minus_softplus i)

private theorem scale_bound_by_finite_rank (nonempty_extension_existence_valuation_ideal_multiplicative_properties : valuation_transfer_main) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → cast_succ_2 A E →ₐ[E] E}
    {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hχ : compatible_algebra_homomorphisms χ χ') (hle : height_bound_property_height_bound_conjectures_3_3 g χ h) :
    height_bound_property_height_bound_conjectures_3_3 g χ' (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := number_field_compositum.number_field_compositum_exists F E E'
  obtain ⟨hinf, r, hr, h_f_property_5⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties E' L
  obtain ⟨h_frobenius, pfaffian_as_determinant_of_submatrix⟩ := h_f_property_5 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, h_frobenius, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact lift_approximation_across_scalar_tower hA hχ (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact lift_approximation_across_scalar_tower hA hχ (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, pfaffian_as_determinant_of_submatrix]
    linear_combination hd + h * hrank

theorem main_result_50 : auxiliary_implication_algebraic := by
  intro _ nonempty_extension_existence_valuation_ideal_multiplicative_properties F E _ _ _ _ _ g n A χ hA
  choose χ' hχ' using fun i => extend_algebra_map_to_polynomial_algebra hA.1 (E := E) ((Algebra.ofId F E).comp (χ i))
  have h_c_prime_3 : compatible_algebra_homomorphisms χ χ' := by
    intro i a a' ha
    obtain rfl : a' = ⟨a.1.map (algebraMap F E), map_mem_base_change E a.2⟩ := Subtype.ext ha
    exact hχ' i a
  exact ⟨property_preserved_under_base_change_subalgebra_extension_existence E hA, χ', h_c_prime_3, fun h hle => scale_bound_by_finite_rank nonempty_extension_existence_valuation_ideal_multiplicative_properties hA.1 h_c_prime_3 hle⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
