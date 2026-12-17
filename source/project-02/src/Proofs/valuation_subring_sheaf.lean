import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_sheaf_point

open AlgebraicGeometry CategoryTheory

theorem valuation_lt_one_if_inverse_not_in_subring {K : Type} [Field K] (P : ValuationSubring K) {v : K} (frame_derivative_formula : v ∈ P)
    (hinv : v ≠ 0 → v⁻¹ ∉ P) : P.valuation v < 1 := by
  by_cases h0 : v = 0
  · subst h0; simp
  rcases lt_or_eq_of_le ((P.valuation_le_one_iff v).2 frame_derivative_formula) with h | h
  · exact h
  · exfalso; apply hinv h0
    rw [← P.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_unit_has_val_one {K : Type} [Field K] (P : ValuationSubring K) {v : K} (frame_derivative_formula : v ∈ P)
    (hinv : v⁻¹ ∈ P) (h0 : v ≠ 0) : P.valuation v = 1 := by
  have hu : IsUnit (⟨v, frame_derivative_formula⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨v⁻¹, hinv⟩ : P) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (P.valuation_eq_one_iff _).1 hu

def small {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K)
    (T : Set (ValuationSubring K)) : Ideal B where
  carrier := {f | ∀ P ∈ T, (B : Set K) ⊆ P → P.valuation f.1 < 1}
  add_mem' {a b} ha hb P hP h_matrix_action := by
    show P.valuation (a.1 + b.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt (ha P hP h_matrix_action) (hb P hP h_matrix_action))
  zero_mem' P _ _ := by simp
  smul_mem' c a ha P hP h_matrix_action := by
    show P.valuation (c.1 * a.1) < 1
    have h1 : P.valuation c.1 ≤ 1 := (P.valuation_le_one_iff _).2 (h_matrix_action c.2)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1) (ha P hP h_matrix_action)

theorem rho_maps_into_valuation_subring {X Z : Scheme.{0}} (z : Z ⟶ X) (U : X.Opens) (w : Z) (hw : z w ∈ U)
    (a : Γ(X, U)) (ha : z.app U a = 0) :
    X.presheaf.germ U (z w) hw a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (z w)) := by
  intro hu
  have := hu.map (z.stalkMap w).hom
  rw [Scheme.Hom.germ_stalkMap_apply, ha, map_zero] at this
  exact not_isUnit_zero this

theorem gen_mem_span {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x : X} (h : x ∈ U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, h⟩

theorem ring_hom_maps_into_subfield {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}} [IsIntegral X]
    (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (support_subset_4 : (B : Set K) = e '' degree_submodule U) {s : X.functionField} (hs : s ∈ degree_submodule U) :
    e s ∈ B := by
  show e s ∈ (B : Set K)
  rw [support_subset_4]
  exact ⟨s, hs, rfl⟩

theorem unique_point_in_valuation_subring {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R))
    [IsProper t] (hC : special_inverse_set) (hS : divisor_class_properties) {U : X.Opens} (hU : IsAffineOpen U)
    (hg : genericPoint X ∈ U) (W : ValuationSubring X.functionField) (hW : degree_submodule U ⊆ W) :
    ∃ x ∈ U, valuation_dominance_condition_main_multivariable_approximation W (stalk_image_subring x) ∧ ∀ x', valuation_dominance_condition_main_multivariable_approximation W (stalk_image_subring x') → x' = x := by
  obtain ⟨x, hxU, hx⟩ := ((hS R X t U hg).2.2 hU).2 W hW
  obtain ⟨x0, -, hu⟩ := hC R X t W (fun a => hW ((hS R X t U hg).1 a))
  exact ⟨x, hxU, hx, fun x' h' => (hu x' h').trans (hu x hx).symm⟩

theorem valuation_subring_pullback_membership {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K)
    (P : ValuationSubring K) (y : X) (hP : (P : Set K) = e '' stalk_image_subring y) :
    valuation_dominance_condition_main_multivariable_approximation (P.comap e.toRingHom) (stalk_image_subring y) := by
  have h1 : ∀ f, f ∈ P.comap e.toRingHom ↔ f ∈ stalk_image_subring y := by
    intro f
    rw [ValuationSubring.mem_comap]
    show e f ∈ (P : Set K) ↔ _
    rw [hP]
    exact ⟨fun ⟨g, hg, hgf⟩ => e.injective hgf ▸ hg, fun h => ⟨f, h, rfl⟩⟩
  refine ⟨fun f hf => (h1 f).2 hf, fun f hf frame_derivative_formula => (h1 _).1 ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, frame_derivative_formula, inv_one]

theorem formally_unramified_quotient_subalgebra {R K : Type} [CommRing R] [Field K] [Algebra R K] {X Z : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
    (e : X.functionField ≃+* K) (he : ∀ a, e (section_ring_hom t a) = algebraMap R K a) (hC : special_inverse_set)
    (hS : divisor_class_properties) {U : X.Opens} (hU : IsAffineOpen U) (hg : genericPoint X ∈ U)
    (B : Subalgebra R K) (support_subset_4 : (B : Set K) = e '' degree_submodule U) :
    Algebra.FormallyUnramified R
      (B ⧸ small B {P | ∃ y ∈ Set.range z, (P : Set K) = e '' stalk_image_subring y}) := by
  set T := {P : ValuationSubring K | ∃ y ∈ Set.range z, (P : Set K) = e '' stalk_image_subring y}
  have hV : IsAffineOpen (z ⁻¹ᵁ U) := hU.preimage z
  let φ : R →+* Γ(X, U) :=
    (t.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let ψ : Γ(X, U) →+* Γ(Z, z ⁻¹ᵁ U) := (z.app U).hom
  have hψ : Function.Surjective ψ := z.app_surjective U hU
  have hfu : (ψ.comp φ).FormallyUnramified := by
    have h1 := Etale.etale_appLE (z ≫ t) (isAffineOpen_top (Spec (.of R))) hV
      (fun _ _ => trivial)
    have h2 : ψ.comp (t.appLE ⊤ U (fun _ _ => trivial)).hom =
        ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE z t ⊤ U (z ⁻¹ᵁ U) (fun _ _ => trivial) le_rfl,
        Scheme.Hom.appLE_eq_app]
      rfl
    have h3 : ψ.comp φ = ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom := by
      rw [← h2]; rfl
    rw [h3]
    refine RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective ?_)
      h1.formallyUnramified
    exact Function.RightInverse.surjective (g := (Scheme.ΓSpecIso (.of R)).hom.hom)
      (fun x => by simp)
  let α : Γ(X, U) →+* B := (e.toRingHom.comp (X.presheaf.germ U _ hg).hom).codRestrict B
    (fun a => ring_hom_maps_into_subfield e support_subset_4 ⟨hg, a, rfl⟩)
  have hα : Function.Surjective α := by
    rintro ⟨b, hb⟩
    have : b ∈ e '' degree_submodule U := by rw [← support_subset_4]; exact hb
    obtain ⟨s, ⟨h, a, rfl⟩, rfl⟩ := this
    exact ⟨a, rfl⟩
  have existence_of_differentiable_determinant_function : RingHom.ker ψ ≤ RingHom.ker ((Ideal.Quotient.mk (small B T)).comp α) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rintro P ⟨_, ⟨w, rfl⟩, hP⟩ h_matrix_action
    have hW : degree_submodule U ⊆ P.comap e.toRingHom := fun s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]; exact h_matrix_action (ring_hom_maps_into_subfield e support_subset_4 hs)
    obtain ⟨x, hxU, -, hu⟩ := unique_point_in_valuation_subring t hC hS hU hg _ hW
    have hy : z w ∈ U := (hu _ (valuation_subring_pullback_membership e P _ hP)) ▸ hxU
    have hm := rho_maps_into_valuation_subring z U w hy a ha
    set s := X.presheaf.germ U (z w) hy a
    have : Nonempty U := ⟨⟨_, hg⟩⟩
    have hs : e (algebraMap _ X.functionField s) = (α a).1 := by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X hy a]
      rfl
    rw [← hs]
    apply valuation_lt_one_if_inverse_not_in_subring
    · show _ ∈ (P : Set K)
      rw [hP]
      exact ⟨_, RingHom.mem_range.2 ⟨s, rfl⟩, rfl⟩
    · intro h0 tendsto_v
      have : (e (algebraMap _ X.functionField s))⁻¹ ∈ (P : Set K) := tendsto_v
      rw [hP] at this
      obtain ⟨g, hg', independent_on_Z⟩ := this
      obtain ⟨s', rfl⟩ := RingHom.mem_range.1 hg'
      have h1 : algebraMap (X.presheaf.stalk (z w)) X.functionField (s * s') =
          algebraMap (X.presheaf.stalk (z w)) X.functionField 1 := by
        apply e.injective
        rw [map_mul, map_mul, independent_on_Z, map_one, map_one, mul_inv_cancel₀ h0]
      have h2 := IsFractionRing.injective (X.presheaf.stalk (z w)) X.functionField h1
      exact (IsLocalRing.mem_maximalIdeal _).1 hm (IsUnit.of_mul_eq_one s' h2)
  let g := ψ.liftOfSurjective hψ ⟨(Ideal.Quotient.mk (small B T)).comp α, existence_of_differentiable_determinant_function⟩
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := hα b
    exact ⟨ψ a, by simp [g, RingHom.liftOfSurjective_comp_apply]⟩
  have key : g.comp (ψ.comp φ) = algebraMap R (B ⧸ small B T) := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    simp only [g, RingHom.liftOfSurjective_comp_apply]
    rw [← Ideal.Quotient.mk_algebraMap, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    show e (X.presheaf.germ U _ hg (φ r)) = algebraMap R K r
    rw [← he]
    congr 1
    simp only [φ, section_ring_hom, Scheme.Hom.appLE, RingHom.comp_apply, CommRingCat.hom_comp]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  rw [← RingHom.formallyUnramified_algebraMap, ← key]
  exact RingHom.FormallyUnramified.comp hfu (RingHom.FormallyUnramified.of_surjective hgs)

end valuation_subring_sheaf_point

theorem valuation_subring_sheaf_point : prop_implication_p_field_extension_valuation := by
  intro hB R K _ _ _ X Z _ t _ _ z _ _ e he
  classical
  have hS := hB.sections' R X t
  have hE := hB.tale_chart_data_2 R K X t e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ genericPoint X ∈ U ∧
    (c.1 : Set K) = e '' degree_submodule U ∧ good_parametrization_structure c.1 c.2}, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro c ⟨U, -, -, -, h⟩
    exact h
  · intro W hW
    obtain ⟨x, hx, -⟩ := hB.valuation_subring_separation_zariski_covering_transcendence R X t (W.comap e.toRingHom) (fun a => by
      rw [ValuationSubring.mem_comap]
      show e _ ∈ W
      rw [he]
      exact hW a)
    obtain ⟨U, B, y, hxU, hU, support_subset_4, hch⟩ := hE x
    have hg := valuation_subring_sheaf_point.gen_mem_span hxU
    refine ⟨(B, y), ⟨U, hU, hg, support_subset_4, hch⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' degree_submodule U := by rw [← support_subset_4]; exact hb
    obtain ⟨s, hs, rfl⟩ := hb'
    have h1 := hx.1 (((hS U hg).2.1 s).1 hs x hxU)
    rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
    exact h1
  · intro W c hc c' hc' s_comp_c_eq h_exists_preimage b hb
    obtain ⟨U, hU, hg, support_subset_4, -⟩ := hc
    obtain ⟨U', hU', hg', h_cover_bound_2, -⟩ := hc'
    have sub : ∀ {V : X.Opens} {B : Subalgebra R K}, (B : Set K) = e '' degree_submodule V →
        (B : Set K) ⊆ W → degree_submodule V ⊆ W.comap e.toRingHom := fun h_prod_eq_one h_wronskian_vanish s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]
      exact h_wronskian_vanish (valuation_subring_sheaf_point.ring_hom_maps_into_subfield e h_prod_eq_one hs)
    obtain ⟨x, hxU, hx, -⟩ :=
      valuation_subring_sheaf_point.unique_point_in_valuation_subring t hB.valuation_subring_separation_zariski_covering_transcendence hB.sections' hU hg _ (sub support_subset_4 s_comp_c_eq)
    obtain ⟨x', h_x_in_u, hx', hu'⟩ :=
      valuation_subring_sheaf_point.unique_point_in_valuation_subring t hB.valuation_subring_separation_zariski_covering_transcendence hB.sections' hU' hg' _ (sub h_cover_bound_2 h_exists_preimage)
    have hx_mem_2 : x ∈ U' := (hu' x hx) ▸ h_x_in_u
    have hb2 : b ∈ e '' degree_submodule U' := by rw [← h_cover_bound_2]; exact hb
    obtain ⟨s', hs', rfl⟩ := hb2
    have h_apply_31 := ((hS U' hg').2.1 s').1 hs' x hx_mem_2
    obtain ⟨s, hs, hs0, hsi, hss⟩ := ((hS U hg).2.2 hU).1 x hxU s' h_apply_31
    refine ⟨e s, valuation_subring_sheaf_point.ring_hom_maps_into_subfield e support_subset_4 hs, ?_, ?_⟩
    · apply valuation_subring_sheaf_point.valuation_unit_has_val_one
      · exact s_comp_c_eq (valuation_subring_sheaf_point.ring_hom_maps_into_subfield e support_subset_4 hs)
      · have h1 := hx.1 hsi
        rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
        simpa using h1
      · simpa using hs0
    · rw [← map_mul]
      exact valuation_subring_sheaf_point.ring_hom_maps_into_subfield e support_subset_4 hss
  · rintro c ⟨U, hU, hg, support_subset_4, -⟩
    exact ⟨valuation_subring_sheaf_point.small c.1 _, fun f hf P hP next_witness => hf P hP next_witness,
      valuation_subring_sheaf_point.formally_unramified_quotient_subalgebra t z e he hB.valuation_subring_separation_zariski_covering_transcendence hB.sections' hU hg c.1 support_subset_4⟩

end bounded_height_framework.smooth_proper_integral_curve
