import Proofs.algebraic_integer_height_bound
import Proofs.adic_height_growth_bound
import Proofs.hahn_series_base_change_3
import Proofs.number_field_compositum
import Proofs.laurent_pole_order

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open height_bound_conjectures_2 height_bound_conjectures_2.integral_covering_and_lifting height_bound_conjectures_2.integral_covering_and_lifting.BaseChange height_bound_conjectures_2.differential_operator_structure height_bound_conjectures_2.differential_operator_structure.laurent_pole_base_change

variable {F : Type} [Field F]

private theorem hahn_series_algebra_map_is_constant {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

theorem laurent_series_order_preserved {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := hahn_series_order_eq_eventual_arithmetic_properties (x := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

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

private theorem lift_approximation_across_scalar_tower {g n n' : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {χ : Fin n' → A →ₐ[F] E'} {χ' : Fin n → cast_succ_2 A E →ₐ[E] E}
    (hχ : ∀ i, ∃ k, ∀ a : A, algebraMap E L (χ' i ⟨_, map_mem_base_change E a.2⟩) = algebraMap E' L (χ k a))
    {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : adic_polynomial_approximation_property g χ v ι μ) :
    ∃ ι' : cast_succ_2 A E →ₐ[E] L⸨X⸩, approximation_property_height_bound_conjectures_3 g χ' w ι' (algebraMap E' L μ) := by
  classical
  choose τ hχ using hχ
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
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c • ι' (φ a)) (fun _ => zero_smul _ _),
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hι' a, hahn_series_map_ring_hom_apply_base_change_3, hahn_series_map_smul_base_change_3]
    rfl
  have complex_sign_to_zmod2 : ∀ (d : A →₀ E') (i : Fin n),
      ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c * algebraMap E L (χ' i a)) =
        algebraMap E' L (d.sum fun a c => c * χ (τ i) a) := by
    intro d i
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c * algebraMap E L (χ' i a)) (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c * algebraMap E L (χ' i (φ a))) (fun _ => zero_mul _),
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ i a, map_mul]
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
      exact (hvw _).2 (chi_eq_phi_minus_softplus (τ i))

section
variable {R L : Type} [CommRing R] [Algebra F R] [Field L] [Algebra F L] {I : Ideal R} [Module.Finite F (R ⧸ I)]

theorem char_poly_eval_bound {ι : Type} [Fintype ι] {χ : ι → R →ₐ[F] L} (hχ : Function.Injective χ) (h0 : ∀ i, ∀ a ∈ I, χ i a = 0) :
    Fintype.card ι ≤ finrank F (R ⧸ I) := by
  refine le_trans ?_ (card_algHom_le_finrank F (R ⧸ I) L)
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun i => Ideal.Quotient.liftₐ I (χ i) (h0 i)) fun i k h => hχ ?_
  ext a
  exact congrArg (fun φ => φ (Ideal.Quotient.mk I a)) h

theorem homomorphism_vanishing_on_ideal_is_in_list {χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L} (hχ : Function.Injective χ) (h0 : ∀ i, ∀ a ∈ I, χ i a = 0)
    {ψ : R →ₐ[F] L} (hψ : ∀ a ∈ I, ψ a = 0) : ∃ k, ψ = χ k := by
  by_contra h
  have h' : ∀ k, ψ ≠ χ k := fun k e => h ⟨k, e⟩
  have := char_poly_eval_bound (I := I) (χ := fun o : Option (Fin (finrank F (R ⧸ I))) => o.elim ψ χ) (by
    rintro (_ | i) (_ | k) e
    exacts [rfl, (h' k e).elim, (h' i e.symm).elim, congrArg some (hχ e)]) (by
    rintro (_ | i)
    exacts [hψ, h0 i])
  simp at this

omit [Module.Finite F (R ⧸ I)] in
theorem composition_with_scalar_tower_injective (M : Type) [Field M] [Algebra F M] [Algebra L M] [IsScalarTower F L M] :
    Function.Injective fun χ : R →ₐ[F] L => (IsScalarTower.toAlgHom F L M).comp χ := fun _ _ h =>
  AlgHom.ext fun a => (algebraMap L M).injective (congrArg (fun φ => φ a) h)

end

variable {E : Type} [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {A' : Subalgebra E E⸨X⸩}

def up (h : A' = cast_succ_2 A E) : A →+* A' :=
  ((hahn_series_map_ring_hom_hahn_series_linear_maps (algebraMap F E)).comp A.val.toRingHom).codRestrict A' fun a => h.ge (map_mem_base_change E a.2)

theorem up_component_formula (h : A' = cast_succ_2 A E) (a : A) : (up h a).1 = a.1.map (algebraMap F E) := rfl

section
variable {L : Type} [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

def val_tendsto_inf (h : A' = cast_succ_2 A E) (χ : A' →ₐ[E] L) : A →ₐ[F] L :=
  ⟨(χ : A' →+* L).comp (up h), fun r => by
    have : up h (algebraMap F A r) = algebraMap E A' (algebraMap F E r) := Subtype.ext (by
      rw [up_component_formula, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, hahn_series_algebra_map_is_constant, hahn_series_algebra_map_is_constant,
        HahnSeries.map_C]
      rfl)
    change χ (up h (algebraMap F A r)) = _
    rw [this, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]⟩

theorem restrict_scalars_apply (h : A' = cast_succ_2 A E) (χ : A' →ₐ[E] L) (a : A) : val_tendsto_inf h χ a = χ (up h a) := rfl

theorem restrict_scalars_injective (h : A' = cast_succ_2 A E) : Function.Injective (val_tendsto_inf (L := L) h) := fun _ _ e =>
  AlgHom.ext_of_eq_adjoin h (by
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg (fun φ => φ ⟨a, ha⟩) e)

theorem graded_map_surjective (hA : ∀ f ∈ A, f.order ≤ 0) (h : A' = cast_succ_2 A E) : Function.Surjective (val_tendsto_inf (L := L) h) := by
  subst h
  intro ψ
  obtain ⟨χ, hχ⟩ := extend_algebra_map_to_polynomial_algebra hA (E := E) ψ
  exact ⟨χ, AlgHom.ext hχ⟩

end

theorem approximation_bound_with_base_extension (nonempty_extension_existence_valuation_ideal_multiplicative_properties : differential_operator_structure.valuation_transfer_main) [NumberField F] [NumberField E] {g n : ℕ} {I : Ideal A}
    [Module.Finite F (A ⧸ I)] (e : A' = cast_succ_2 A E) {χ' : Fin n → A' →ₐ[E] E} {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0)
    (h0 : ∀ i, ∀ a ∈ I, χ' i (up e a) = 0) (hle : exists_height_bound_with_embeddings g I h) : height_bound_property_height_bound_conjectures_3_3 g χ' (finrank F E * h) := by
  subst e
  obtain ⟨E', _, _, _, χ, μ, ν, hinj, hI, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := number_field_compositum.number_field_compositum_exists F E E'
  have hχ : ∀ i, ∃ k, ∀ a : A, algebraMap E L (χ' i ⟨_, map_mem_base_change E a.2⟩) = algebraMap E' L (χ k a) := fun i => by
    obtain ⟨k, hk⟩ := homomorphism_vanishing_on_ideal_is_in_list (I := I) ((composition_with_scalar_tower_injective L).comp hinj) (fun k a ha => by simp [hI k a ha])
      (ψ := (IsScalarTower.toAlgHom F E L).comp (val_tendsto_inf rfl (χ' i))) fun a ha => by simp [restrict_scalars_apply, h0 i a ha]
    exact ⟨k, fun a => congrArg (fun φ => φ a) hk⟩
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

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
