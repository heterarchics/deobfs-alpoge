import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace derivation_quotient_extension

open CategoryTheory AlgebraicGeometry KaehlerDifferential

section Extend
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def derivation_quotient_rule_derivation_quotient_extension (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem derivation_quotient_well_defined_derivation_quotient_extension (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    derivation_quotient_rule_derivation_quotient_extension (K := K) d b s = derivation_quotient_rule_derivation_quotient_extension d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold derivation_quotient_rule_derivation_quotient_extension
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def cast_succ_2 (d : Derivation O B B) (x : K) : K :=
  derivation_quotient_rule_derivation_quotient_extension d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem derivation_extension_consistent (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    cast_succ_2 d (algebraMap B K b / algebraMap B K s) = derivation_quotient_rule_derivation_quotient_extension d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact derivation_quotient_well_defined_derivation_quotient_extension d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem fraction_ring_representation (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem derivation_extension_additive (d : Derivation O B B) (x y : K) :
    cast_succ_2 d (x + y) = cast_succ_2 d x + cast_succ_2 d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := fraction_ring_representation (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := fraction_ring_representation (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, derivation_extension_consistent d _ _ (mul_ne_zero hs ht), derivation_extension_consistent d _ _ hs, derivation_extension_consistent d _ _ ht]
  unfold derivation_quotient_rule_derivation_quotient_extension
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem derivation_extension_leibniz (d : Derivation O B B) (x y : K) :
    cast_succ_2 d (x * y) = x * cast_succ_2 d y + y * cast_succ_2 d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := fraction_ring_representation (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := fraction_ring_representation (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, derivation_extension_consistent d _ _ (mul_ne_zero hs ht), derivation_extension_consistent d _ _ hs, derivation_extension_consistent d _ _ ht]
  unfold derivation_quotient_rule_derivation_quotient_extension
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem derivation_extension_agrees_on_base (d : Derivation O B B) (b : B) :
    cast_succ_2 d (algebraMap B K b) = algebraMap B K (d b) := by
  have := derivation_extension_consistent (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold derivation_quotient_rule_derivation_quotient_extension; simp

end Extend

section derivation_extension_lattice_reduction
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def derivation_of_additive_leibniz_map (E : K → K) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, E (x + y) = E x + E y)
    (hmul : ∀ x y, E (x * y) = x * E y + y * E x) (hc : ∀ c : F, E (algebraMap F K c) = 0) :
    Derivation F K K :=
  Derivation.mk' { toFun := E, map_add' := bound_add_diophantine_approximation_bounds_7, map_smul' := fun c x => (by
      simp only [Algebra.smul_def, hmul, hc, mul_zero, add_zero, RingHom.id_apply]) }
    (fun x y => by simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; exact hmul x y)

theorem derivation_proportional_to_generator (t : K) (d : Derivation F K K) (hd : ∀ x, D F K x = d x • D F K t)
    (δ : Derivation F K K) (x : K) : δ x = d x * δ t := by
  rw [← δ.liftKaehlerDifferential_comp_D x, hd x, LinearMap.map_smul,
    δ.liftKaehlerDifferential_comp_D, smul_eq_mul]

end derivation_extension_lattice_reduction

section step_function_structure_matrix_step_filtration_foundations
variable {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F)

omit [NumberField F] in
theorem close_to_base_unique (c : F) : algebraMap (Base C.hom) C.field
    ((Spec (.of F)).presheaf.germ ⊤ (C.hom (genericPoint C.X)) trivial
      ((Scheme.ΓSpecIso (.of F)).inv c)) = algebraMap F C.field c :=
  Scheme.Hom.germ_stalkMap_apply C.hom ⊤ (genericPoint C.X) trivial _

omit [NumberField F] in
theorem base_element_is_algebra_map (b : Base C.hom) :
    ∃ c : F, algebraMap (Base C.hom) C.field b = algebraMap F C.field c := by
  obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (Spec (.of F)).presheaf b
  have htop : W = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    have : q = C.hom (genericPoint C.X) := Subsingleton.elim (α := PrimeSpectrum F) _ _
    rw [this]; exact hW
  subst htop
  refine ⟨(Scheme.ΓSpecIso (.of F)).hom s, ?_⟩
  rw [← close_to_base_unique C, Iso.hom_inv_id_apply]

variable {C}

def restrict_derivation_to_base_derivation_quotient_extension (d : Derivation F C.field C.field) : Derivation (Base C.hom) C.field C.field :=
  Derivation.mk' { toFun := d, map_add' := d.map_add, map_smul' := fun b x => (by
      obtain ⟨c, hc⟩ := base_element_is_algebra_map C b
      simp only [Algebra.smul_def, hc, Derivation.leibniz, Derivation.map_algebraMap,
        Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero]) }
    (fun x y => by simp only [LinearMap.coe_mk, AddHom.coe_mk]; exact d.leibniz x y)

omit [NumberField F] in
theorem derivation_base_extension (t : C.field) (d : Derivation F C.field C.field)
    (hd : ∀ x, D F C.field x = d x • D F C.field t) (x : C.field) :
    D (Base C.hom) C.field x = d x • D (Base C.hom) C.field t := by
  let _ : Algebra F (Base C.hom) :=
    (((Spec (.of F)).presheaf.germ ⊤ (C.hom (genericPoint C.X)) trivial).hom.comp
      (Scheme.ΓSpecIso (.of F)).inv.hom).toAlgebra
  have : IsScalarTower F (Base C.hom) C.field :=
    IsScalarTower.of_algebraMap_eq fun c => (close_to_base_unique C c).symm
  have h1 := KaehlerDifferential.map_D F (Base C.hom) C.field C.field x
  have h2 := KaehlerDifferential.map_D F (Base C.hom) C.field C.field t
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  rw [← h1, ← h2, hd x, LinearMap.map_smul]

variable (C)

theorem existence_transcendental_derivation (hG : main_structure) : ∃ (t : C.field) (d : Derivation F C.field C.field),
    Transcendental F t ∧ d t = 1 ∧ (∀ x, D F C.field x = d x • D F C.field t) ∧
      ∀ s s' : C.field, s • D F C.field t = s' • D F C.field t → s = s' := by
  have hW := (hG.words' F C).1
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hG.conjecture_main_props F C.field hW.1
  let φ : C.field →ₗ[C.field] Ω[C.field⁄F] :=
    LinearMap.toSpanSingleton C.field _ (D F C.field t)
  let q := LinearEquiv.ofBijective φ (hbij t ht)
  refine ⟨t, (q.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F C.field), ht.1, ?_,
    fun x => ?_, fun s s' h => (hbij t ht).1 h⟩
  · show q.symm (D F C.field t) = 1
    rw [LinearEquiv.symm_apply_eq]
    show D F C.field t = (1 : C.field) • D F C.field t
    rw [one_smul]
  · exact (q.apply_symm_apply (D F C.field x)).symm

omit [NumberField F] in
theorem local_deriv_bound (hG : main_structure) (hS : coordinate_ring_property) (t : C.field) (d : Derivation F C.field C.field)
    (hd : ∀ x, D F C.field x = d x • D F C.field t)
    (hinj : ∀ s s' : C.field, s • D F C.field t = s' • D F C.field t → s = s') (y : C.X) :
    ∃ (U : C.X.Opens) (e : C.field), y ∈ U ∧ derivation_condition_on_open C.hom U (e • D (Base C.hom) C.field t) ∧
      e ≠ 0 ∧ ∀ z ∈ U, ∀ s : C.field,
        (s • D F C.field t ∈ kaehler_submodule_span_bounded_height_framework F (stalk_image_subring z : Set C.field) ↔ s / e ∈ stalk_image_subring z) := by
  obtain ⟨V, hV, U, hU, hyU, hle, aeval_homogeneous_scaling_span_integrality_transcendence⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) y
  have hη : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hyU⟩
  let _ : Algebra Γ(Spec (.of F), V) Γ(C.X, U) := (C.hom.appLE V U hle).hom.toAlgebra
  obtain ⟨δ, h_matrix_identity_2, h_deformation⟩ := hS _ _ aeval_homogeneous_scaling_span_integrality_transcendence
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C.X U hU
  let g : Γ(C.X, U) →+* C.field := (C.X.presheaf.germ U _ hη).hom
  have ginj : Function.Injective g := germ_injective_of_isIntegral C.X _ hη
  let E : C.field → C.field := cast_succ_2 (K := C.field) δ
  have h_eval_factorization : ∀ a, E (g a) = g (δ a) := fun a => derivation_extension_agrees_on_base δ a
  have cone_witt_cond := hG.sections' F C.X C.hom U hη
  have hconst : ∀ c : F, E (algebraMap F C.field c) = 0 := by
    intro c
    have h1 : algebraMap F C.field c = g (algebraMap Γ(Spec (.of F), V) Γ(C.X, U)
        ((Spec (.of F)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of F)).inv c))) := by
      show (C.X.presheaf.germ ⊤ _ trivial) (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c)) =
        (C.X.presheaf.germ U _ hη) (C.hom.appLE V U hle
          ((Spec (.of F)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of F)).inv c)))
      have h2 : ∀ s, C.hom.appLE V U hle ((Spec (.of F)).presheaf.map (homOfLE le_top).op s) =
          C.X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (C.hom.appTop s) := by
        intro s
        rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
        rfl
      rw [h2, C.X.presheaf.germ_res_apply]
    rw [h1, h_eval_factorization, Derivation.map_algebraMap, map_zero]
  let lifted_point_value := derivation_of_additive_leibniz_map (F := F) E (derivation_extension_additive δ) (derivation_extension_leibniz δ) hconst
  have log_height_div : ∀ x, E x = d x * E t := fun x => derivation_proportional_to_generator t d hd lifted_point_value x
  have jacobian_nondegenerate : E t ≠ 0 := by
    intro h0
    have hz : ∀ a, δ a = 0 := fun a => ginj (by rw [← h_eval_factorization, log_height_div, h0, mul_zero, map_zero])
    have h1 : (1 : Γ(C.X, U)) ∈ Ideal.span (Set.range δ) := h_deformation ▸ Submodule.mem_top
    have hr : Set.range δ ⊆ {0} := by rintro _ ⟨a, rfl⟩; exact hz a
    have h2 := Ideal.span_mono hr h1
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h2
    exact one_ne_zero h2
  obtain ⟨e, e_def⟩ : ∃ e, e = (E t)⁻¹ := ⟨_, rfl⟩
  have he : e ≠ 0 := e_def ▸ inv_ne_zero jacobian_nondegenerate
  have eventually_near_zero_3 : ∀ a, d (g a) = g (δ a) * e := by
    intro a
    have h1 := log_height_div (g a)
    rw [h_eval_factorization] at h1
    rw [h1, e_def, mul_assoc, mul_inv_cancel₀ jacobian_nondegenerate, mul_one]
  have nodal : derivation_formally_unramified δ := by
    unfold derivation_formally_unramified
    rw [h_deformation]
    have : Subsingleton (Γ(C.X, U) ⧸ (⊤ : Ideal Γ(C.X, U))) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    exact ⟨Module.subsingleton (Γ(C.X, U) ⧸ (⊤ : Ideal Γ(C.X, U))) _⟩
  refine ⟨U, e, hyU, ⟨V, hle, hη, hU, hV, δ, h_matrix_identity_2, nodal, fun a => ?_⟩, he, fun z hz s => ?_⟩
  · show D (Base C.hom) C.field (g a) = g (δ a) • e • D (Base C.hom) C.field t
    rw [derivation_base_extension t d hd, eventually_near_zero_3, mul_smul]
  have hloc : ∀ a, g a ∈ stalk_image_subring z := fun a => ((cone_witt_cond.2.1 (g a)).1 ⟨hη, a, rfl⟩) z hz
  have h_continuous_lift_exists : ∀ c : F, algebraMap F C.field c ∈ stalk_image_subring z :=
    fun c => ((cone_witt_cond.2.1 _).1 (cone_witt_cond.1 c)) z hz
  have e_maps_stalk_to_stalk : ∀ u ∈ stalk_image_subring z, E u ∈ stalk_image_subring z := by
    intro u hu
    obtain ⟨w, ⟨h1, σ, rfl⟩, hw0, hwi, ⟨h2, β, hβ⟩⟩ := cone_witt_cond.2.2 hU |>.1 z hz u hu
    have hm := derivation_extension_leibniz (K := C.field) δ (g σ) u
    have hβ' : g β = g σ * u := hβ
    have h3 : E u = (g σ)⁻¹ * (E (g β) - u * E (g σ)) := by
      have h_weighted_hom : g σ ≠ 0 := hw0
      rw [hβ']; change E (g σ * u) = _ at hm
      rw [hm, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ h_weighted_hom, one_mul]
    rw [h3, h_eval_factorization, h_eval_factorization]
    exact mul_mem hwi (sub_mem (hloc _) (mul_mem hu (hloc _)))
  have hsub : ∀ ω ∈ kaehler_submodule_span_bounded_height_framework F (stalk_image_subring z : Set C.field),
      ∃ q ∈ stalk_image_subring z, ω = (q * e) • D F C.field t := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, u, hu, rfl⟩ := hx
      refine ⟨c * E u, mul_mem hc (e_maps_stalk_to_stalk u hu), ?_⟩
      rw [hd u, smul_smul, log_height_div u, e_def]
      congr 1
      field_simp
    | zero => exact ⟨0, zero_mem _, by rw [zero_mul, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨p + q, add_mem hp hq, by rw [add_mul, add_smul]⟩
    | smul r x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      refine ⟨algebraMap F C.field r * q, mul_mem (h_continuous_lift_exists r) hq, ?_⟩
      rw [← algebraMap_smul C.field r, smul_smul, mul_assoc]
  constructor
  · intro hs
    obtain ⟨q, hq, hq'⟩ := hsub _ hs
    rw [hinj _ _ hq', mul_div_assoc, div_self he, mul_one]
    exact hq
  · intro hs
    have h1 : (1 : Γ(C.X, U)) ∈ Submodule.span Γ(C.X, U) (Set.range δ) := by
      change (1 : Γ(C.X, U)) ∈ Ideal.span (Set.range δ)
      rw [h_deformation]; exact Submodule.mem_top
    obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.1 h1
    choose a ha using fun i => (w i).2
    have key : ∑ i, g (f i) * g (δ (a i)) = 1 := by
      rw [← map_one g, ← hw, map_sum]
      simp only [ha, smul_eq_mul, map_mul]
    have log_height_bound : ∀ i, (s / e * g (f i)) • D F C.field (g (a i)) =
        (s / e * g (f i) * (g (δ (a i)) * e)) • D F C.field t := by
      intro i; rw [hd (g (a i)), eventually_near_zero_3, smul_smul]
    have heq : s • D F C.field t = ∑ i, (s / e * g (f i)) • D F C.field (g (a i)) := by
      rw [Finset.sum_congr rfl fun i _ => log_height_bound i, ← Finset.sum_smul]
      congr 1
      calc s = s / e * e * ∑ i, g (f i) * g (δ (a i)) := by
              rw [key, div_mul_cancel₀ s he, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span ⟨_, mul_mem hs (hloc _), _, hloc _, rfl⟩

end step_function_structure_matrix_step_filtration_foundations

end derivation_quotient_extension

theorem derivation_quotient_extension : three_hypotheses_to_nonvanishing_derivative_trivialization := by
  intro hG hS _ F _ _ C
  obtain ⟨t, d, pred_trace, hdt, hd, hinj⟩ := derivation_quotient_extension.existence_transcendental_derivation C hG
  choose U e hyU h_formally_unramified he group_convolution_form using derivation_quotient_extension.local_deriv_bound C hG hS t d hd hinj
  refine ⟨t, e, ⟨pred_trace, fun y => ⟨he y, fun s => group_convolution_form y y (hyU y) s⟩⟩, ?_,
    fun y => ⟨U y, e y, hyU y, h_formally_unramified y, fun z hz => ?_⟩⟩
  · intro h0
    have h := (derivation_quotient_extension.restrict_derivation_to_base_derivation_quotient_extension d).liftKaehlerDifferential_comp_D t
    rw [h0, map_zero] at h
    exact zero_ne_one (h.trans hdt)
  · have hy : e y • KaehlerDifferential.D F C.field t ∈ kaehler_submodule_span_bounded_height_framework F (stalk_image_subring z : Set C.field) :=
      (group_convolution_form y z hz (e y)).2 (by rw [div_self (he y)]; exact one_mem _)
    have hz' : e z • KaehlerDifferential.D F C.field t ∈ kaehler_submodule_span_bounded_height_framework F (stalk_image_subring z : Set C.field) :=
      (group_convolution_form z z (hyU z) (e z)).2 (by rw [div_self (he z)]; exact one_mem _)
    refine ⟨div_ne_zero (he y) (he z), (group_convolution_form z z (hyU z) (e y)).1 hy, ?_⟩
    rw [inv_div]
    exact (group_convolution_form y z hz (e z)).1 hz'

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
