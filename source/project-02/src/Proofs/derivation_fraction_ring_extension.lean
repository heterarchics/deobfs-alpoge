import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_conjecture_alias_restated

section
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

def ext (d : Derivation O B B) (x : K) : K :=
  derivation_quotient_rule_derivation_quotient_extension d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem ext_on_fraction_element (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    ext d (algebraMap B K b / algebraMap B K s) = derivation_quotient_rule_derivation_quotient_extension d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact derivation_quotient_well_defined_derivation_quotient_extension d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem fraction_ring_representation (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem ext_derivation_additive (d : Derivation O B B) (x y : K) : ext d (x + y) = ext d x + ext d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := fraction_ring_representation (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := fraction_ring_representation (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, ext_on_fraction_element d _ _ (mul_ne_zero hs ht), ext_on_fraction_element d _ _ hs, ext_on_fraction_element d _ _ ht]
  unfold derivation_quotient_rule_derivation_quotient_extension
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem ext_derivation_leibniz (d : Derivation O B B) (x y : K) : ext d (x * y) = x * ext d y + y * ext d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := fraction_ring_representation (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := fraction_ring_representation (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, ext_on_fraction_element d _ _ (mul_ne_zero hs ht), ext_on_fraction_element d _ _ hs, ext_on_fraction_element d _ _ ht]
  unfold derivation_quotient_rule_derivation_quotient_extension
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem ext_derivation_compat_algebra_map (d : Derivation O B B) (b : B) :
    ext d (algebraMap B K b) = algebraMap B K (d b) := by
  have := ext_on_fraction_element (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold derivation_quotient_rule_derivation_quotient_extension; simp

end

end main_conjecture_alias_restated

namespace main_conjecture_alias_restated

theorem derivation_valuation_subring_membership {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (W : ValuationSubring K) (f s : K) (hf : f ∈ W) (hs : W.valuation s = 1) (h1 : δ s ∈ W)
    (h2 : δ (s * f) ∈ W) : δ f ∈ W := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have pointwise_sum_lift : s⁻¹ ∈ W := by rw [← W.valuation_le_one_iff]; simp [hs]
  have e : δ f = s⁻¹ * (δ (s * f) - f * δ s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]; exact mul_mem pointwise_sum_lift (sub_mem h2 (mul_mem hf h1))

theorem derivation_module_element_membership {L N : Type} [Field L] [AddCommGroup N] [Module L N] (diophantine_approx_class : L → N)
    (hD : ∀ x y, diophantine_approx_class (x * y) = x • diophantine_approx_class y + y • diophantine_approx_class x) (ω : N) (s f combine_tori relation_monotone_zero_level relation_level : L) (hs : s ≠ 0)
    (h1 : diophantine_approx_class (s * f) = relation_level • ω) (h2 : diophantine_approx_class s = combine_tori • ω) (h3 : relation_level = s * relation_monotone_zero_level + f * combine_tori) :
    diophantine_approx_class f = relation_monotone_zero_level • ω := by
  rw [hD, h2, h3, smul_smul, add_smul] at h1
  have h := add_right_cancel h1
  rw [← smul_smul] at h
  exact smul_right_injective N hs h

theorem ext_derivation_vanishes_on_F (M : auxiliary_polynomial_system_height_bound_transcendence) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (a : M.F) : ext d (algebraMap M.F M.K a) = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have zero_character_bounded_denominator : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have h_choose_property : algebraMap M.O B q ≠ 0 := by
    intro h
    have h' : algebraMap M.O M.K q = 0 := by
      rw [IsScalarTower.algebraMap_apply M.O B M.K, h, map_zero]
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K] at h'
    exact zero_character_bounded_denominator ((map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)).1
      ((map_eq_zero_iff _ (algebraMap M.F M.K).injective).1 h'))
  have e : algebraMap M.F M.K (algebraMap M.O M.F p / algebraMap M.O M.F q) =
      algebraMap B M.K (algebraMap M.O B p) / algebraMap B M.K (algebraMap M.O B q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [e, ext_on_fraction_element d _ _ h_choose_property]; unfold derivation_quotient_rule_derivation_quotient_extension; simp

def filter_from_extension (M : auxiliary_polynomial_system_height_bound_transcendence) (B : Subalgebra M.O M.K) [IsFractionRing B M.K] (d : Derivation M.O B B) :
    Derivation M.F M.K M.K where
  toFun := ext d
  map_add' := ext_derivation_additive d
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, ext_derivation_leibniz, ext_derivation_vanishes_on_F]; ring
  map_one_eq_zero' := by
    show ext d 1 = 0
    have h := ext_derivation_vanishes_on_F M B d 1; rwa [map_one] at h
  leibniz' a b := by
    show ext d (a * b) = a • ext d b + b • ext d a
    rw [ext_derivation_leibniz]; rfl

theorem twist_laurent_series (M : auxiliary_polynomial_system_height_bound_transcendence) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (P : ValuationSubring M.K) (hP : Over M.F P)
    (h_matrix_action : (B : Set M.K) ⊆ P) (x : M.K) (a : M.O) (ha : a ≠ 0) (hx : a • x ∈ B) :
    x ∈ P ∧ filter_from_extension M B d x ∈ P := by
  set u := algebraMap M.F M.K (algebraMap M.O M.F a) with h_u_exists_2
  have hu : u ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hax : a • x = u * x := by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K]
  have hui : u⁻¹ ∈ P := by rw [h_u_exists_2, ← map_inv₀]; exact hP _
  have etale_lifting_3 : filter_from_extension M B d (a • x) ∈ P := by
    have h : filter_from_extension M B d (a • x) = ((d ⟨_, hx⟩ : B) : M.K) := ext_derivation_compat_algebra_map d ⟨_, hx⟩
    rw [h]; exact h_matrix_action (d _).2
  refine ⟨?_, ?_⟩
  · have e1 : x = u⁻¹ * (a • x) := by rw [hax]; field_simp
    rw [e1]; exact mul_mem hui (h_matrix_action hx)
  · have e2 : filter_from_extension M B d x = u⁻¹ * filter_from_extension M B d (a • x) := by
      have h_degree_bound_36 : filter_from_extension M B d u = 0 := Derivation.map_algebraMap _ _
      rw [hax, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h_degree_bound_36, mul_zero, add_zero]
      field_simp
    rw [e2]; exact mul_mem hui etale_lifting_3

end main_conjecture_alias_restated

theorem main_conjecture_alias_restated : main_conjecture_alias := by
  intro h_open_prop hCF hComp hCA symplectic_faithful M Γ z c hc c_in_span hz
  obtain ⟨fraction_surj, h_indexed_eq, het⟩ := M.atlas.local_deriv_bound c hc
  have := fraction_surj
  obtain ⟨d, moller_column_decomposition, h_finrank_pos⟩ := hCF M.O c.1 ⟨c.2, h_indexed_eq⟩ het
  set δ := main_conjecture_alias_restated.filter_from_extension M c.1 d with h_det_eq_8
  have h_coefficient_3 : ∀ x (hx : x ∈ c.1), δ x = ((d ⟨x, hx⟩ : c.1) : M.K) := fun x hx =>
    main_conjecture_alias_restated.ext_derivation_compat_algebra_map d ⟨x, hx⟩
  have h_delta_mem_set : ∀ x ∈ c.1, δ x ∈ c.1 := fun x hx => by rw [h_coefficient_3 x hx]; exact (d _).2
  have hij_result : δ z.1 = 1 := by rw [hz, h_coefficient_3 _ h_indexed_eq, moller_column_decomposition]; rfl
  have h_open_set_4 : ∀ a : M.O, δ (algebraMap M.O M.K a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact δ.map_algebraMap _
  have h_param_ineq : ∀ b : c.1, KaehlerDifferential.D M.F M.K (b : M.K) =
      δ b • KaehlerDifferential.D M.F M.K c.2 := by
    intro b
    have : SMulCommClass M.F c.1 M.K := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    have h := congrArg (KaehlerDifferential.map M.O M.F c.1 M.K) (h_finrank_pos b)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul M.K] at h
    rw [h_coefficient_3 b.1 b.2]; exact h
  have hK : ∀ f, KaehlerDifferential.D M.F M.K f = δ f • KaehlerDifferential.D M.F M.K z.1 := by
    intro f
    obtain ⟨b, s, hs, rfl⟩ := main_conjecture_alias_restated.fraction_ring_representation (B := c.1) (K := M.K) f
    have hs' : (s : M.K) ≠ 0 := fun h => hs (Subtype.ext h)
    have e : (s : M.K) * (algebraMap c.1 M.K b / algebraMap c.1 M.K s) = b := by
      change (s : M.K) * ((b : M.K) / s) = b
      field_simp
    rw [hz]
    refine main_conjecture_alias_restated.derivation_module_element_membership (KaehlerDifferential.D M.F M.K)
      (fun x y => Derivation.leibniz _ x y) _ (s : M.K) _ (δ s) _ (δ b) hs' ?_ (h_param_ineq s) ?_
    · rw [e]; exact h_param_ineq b
    · rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h3 : ∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P := by
    intro P hP h_matrix_action f hf
    have hA := (hCA M c hc).1
    have hmem := (hCA M c hc).2.2
    obtain ⟨-, -, hW⟩ := h_open_prop M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hA.is_dedekind_domain_2
      hA.fraction
    have h_sigma_3 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
      exact (main_conjecture_alias_restated.twist_laurent_series M c.1 d P hP h_matrix_action x a ha hax).1
    obtain ⟨s, hs, frame_derivative_formula, approximation_bound_transfer⟩ := (hW P h_sigma_3).1 f hf
    obtain ⟨a, ha, map_6⟩ := (hmem s).1 hs
    obtain ⟨a', ha', approx_bound_transfer⟩ := (hmem (s * f)).1 approximation_bound_transfer
    exact main_conjecture_alias_restated.derivation_valuation_subring_membership δ P f s hf frame_derivative_formula (main_conjecture_alias_restated.twist_laurent_series M c.1 d P hP h_matrix_action s a ha map_6).2
      (main_conjecture_alias_restated.twist_laurent_series M c.1 d P hP h_matrix_action _ a' ha' approx_bound_transfer).2
  have h_continuous_on_4 := ((symplectic_faithful M Γ).2.2.2.2 c hc c_in_span).1
  have h_exp_v_ge_one : ∀ f ∈ Γ.V, δ f ∈ Γ.V := fun f hf => by
    obtain ⟨s, hs, frame_derivative_formula, approximation_bound_transfer⟩ := h_continuous_on_4 f hf
    exact main_conjecture_alias_restated.derivation_valuation_subring_membership δ Γ.V f s hf frame_derivative_formula (c_in_span (h_delta_mem_set s hs)) (c_in_span (h_delta_mem_set _ approximation_bound_transfer))
  have h_delta_bound_3 := (hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_cover).1
  have hlt : ∀ x ∈ Γ.V, Γ.V.valuation x < 1 → Γ.V.valuation (δ x) < 1 := by
    intro x hx hx1
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨a, ha⟩ := (symplectic_faithful M Γ).2.2.1 x
    have hvx : Γ.V.valuation x ≠ 0 := by simpa using x0
    have u0 : algebraMap M.F M.K a ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact hvx ha
    have hg : x / algebraMap M.F M.K a ∈ Γ.V := by
      rw [← Γ.V.valuation_le_one_iff, map_div₀, ← ha, div_self hvx]
    have e : δ x = algebraMap M.F M.K a * δ (x / algebraMap M.F M.K a) := by
      conv_lhs => rw [show x = algebraMap M.F M.K a * (x / algebraMap M.F M.K a) by field_simp]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul, ← ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Γ.V.valuation_le_one_iff _).2 (h_exp_v_ge_one _ hg))) hx1
  let delta_map : Γ.V → Γ.V := fun f => ⟨δ f.1, h_exp_v_ge_one f.1 f.2⟩
  have h_wd_eq : ∀ f g : Γ.V, Γ.ρ f = Γ.ρ g → Γ.ρ (delta_map f) = Γ.ρ (delta_map g) := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    have e : delta_map f - delta_map g = ⟨δ (f - g).1, h_exp_v_ge_one _ (f - g).2⟩ := Subtype.ext (by simp [delta_map, map_sub])
    rw [e, h_delta_bound_3]; exact hlt _ (f - g).2 ((h_delta_bound_3 _).1 h)
  let r : Γ.L → Γ.L := fun y => Γ.ρ (delta_map (Function.surjInv Γ.surjective_cover y))
  have hr : ∀ f, r (Γ.ρ f) = Γ.ρ (delta_map f) := fun f => h_wd_eq _ _ (Function.surjInv_eq Γ.surjective_cover _)
  have map_is_additive : ∀ f g, delta_map (f + g) = delta_map f + delta_map g := fun f g => Subtype.ext (by simp [delta_map])
  have h_leibniz_rule : ∀ f g, delta_map (f * g) = f * delta_map g + g * delta_map f := fun f g =>
    Subtype.ext (by simp [delta_map, Derivation.leibniz])
  have h_eval_zero_7 : delta_map 1 = 0 := Subtype.ext (by simp [delta_map])
  have map_eq_zero_2 : ∀ a : M.O, delta_map ⟨_, Γ.base a⟩ = 0 := fun a => Subtype.ext (by simp [delta_map, h_open_set_4])
  let lie_algebra_map_abbrev : Derivation M.residue_field_of_lift Γ.L Γ.L :=
    { toFun := r
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.surjective_cover x
        obtain ⟨g, rfl⟩ := Γ.surjective_cover y
        rw [← map_add, hr, hr, hr, map_is_additive, map_add]
      map_smul' := by
        intro a x
        obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
        obtain ⟨f, rfl⟩ := Γ.surjective_cover x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← Γ.const o, ← map_mul, hr, hr, h_leibniz_rule, map_eq_zero_2, map_add, map_mul, map_mul, map_zero]
        ring
      map_one_eq_zero' := by
        show r 1 = 0
        rw [← map_one Γ.ρ, hr, h_eval_zero_7, map_zero]
      leibniz' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.surjective_cover x
        obtain ⟨g, rfl⟩ := Γ.surjective_cover y
        show r (Γ.ρ f * Γ.ρ g) = Γ.ρ f • r (Γ.ρ g) + Γ.ρ g • r (Γ.ρ f)
        rw [← map_mul, hr, hr, hr, h_leibniz_rule, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  have hz' : z = ⟨c.2, c_in_span h_indexed_eq⟩ := Subtype.ext hz
  have lie_map_eq_one : lie_algebra_map_abbrev (Γ.ρ z) = 1 := by
    show r (Γ.ρ z) = 1
    have e : delta_map z = 1 := Subtype.ext (by simp [delta_map, hij_result])
    rw [hr, e, map_one]
  have h4 : KaehlerDifferential.D M.residue_field_of_lift Γ.L (Γ.ρ z) ≠ 0 := by
    intro h
    have e := lie_algebra_map_abbrev.liftKaehlerDifferential_comp_D (Γ.ρ z)
    rw [h, map_zero, lie_map_eq_one] at e
    exact one_ne_zero e.symm
  have h_log_le : ∀ x (hx : x ∈ c.1), KaehlerDifferential.D M.residue_field_of_lift Γ.L (Γ.ρ ⟨x, c_in_span hx⟩) =
      Γ.ρ (delta_map ⟨x, c_in_span hx⟩) • KaehlerDifferential.D M.residue_field_of_lift Γ.L (Γ.ρ z) := by
    let j : c.1 →+* Γ.V :=
      { toFun := fun b => ⟨b.1, c_in_span b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let : Algebra c.1 Γ.L := (Γ.ρ.comp j).toAlgebra
    let : Algebra M.O Γ.L := ((algebraMap M.residue_field_of_lift Γ.L).comp (algebraMap M.O M.residue_field_of_lift)).toAlgebra
    have : IsScalarTower M.O M.residue_field_of_lift Γ.L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower M.O c.1 Γ.L := IsScalarTower.of_algebraMap_eq (fun a => (Γ.const a).symm)
    have : SMulCommClass M.residue_field_of_lift c.1 Γ.L := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    intro x hx
    have h := congrArg (KaehlerDifferential.map M.O M.residue_field_of_lift c.1 Γ.L) (h_finrank_pos ⟨x, hx⟩)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul Γ.L] at h
    have e : Γ.ρ (delta_map ⟨x, c_in_span hx⟩) = algebraMap c.1 Γ.L (d ⟨x, hx⟩) :=
      congrArg Γ.ρ (Subtype.ext (h_coefficient_3 x hx))
    rw [hz', e]; exact h
  have h5 : ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧
      KaehlerDifferential.D M.residue_field_of_lift Γ.L (Γ.ρ f) = Γ.ρ f' • KaehlerDifferential.D M.residue_field_of_lift Γ.L (Γ.ρ z) := by
    intro f
    refine ⟨delta_map f, rfl, ?_⟩
    obtain ⟨s, hs, frame_derivative_formula, approximation_bound_transfer⟩ := h_continuous_on_4 f.1 f.2
    have hS : Γ.ρ ⟨s, c_in_span hs⟩ ≠ 0 := by rw [Ne, h_delta_bound_3]; simp [frame_derivative_formula]
    refine main_conjecture_alias_restated.derivation_module_element_membership (KaehlerDifferential.D M.residue_field_of_lift Γ.L)
      (fun x y => Derivation.leibniz _ x y) _ (Γ.ρ ⟨s, c_in_span hs⟩) (Γ.ρ f) (Γ.ρ (delta_map ⟨s, c_in_span hs⟩))
      (Γ.ρ (delta_map f)) (Γ.ρ (delta_map ⟨s * f.1, c_in_span approximation_bound_transfer⟩)) hS ?_ (h_log_le s hs) ?_
    · rw [← map_mul]; exact h_log_le _ approximation_bound_transfer
    · rw [← map_mul, ← map_mul, ← map_add, ← h_leibniz_rule]; rfl
  exact ⟨δ, hij_result, hK, h3, h4, h5⟩

end bounded_height_framework.smooth_proper_integral_curve
