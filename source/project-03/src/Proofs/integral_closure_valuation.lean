import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace integral_closure_valuation_ring

variable {M : auxiliary_polynomial_system_height_bound_transcendence}

theorem inverse_valuation_element_in_subring {ψ : M.K} {P : ValuationSubring M.K} (hP : Over M.F P) (hψ : ψ ∉ P)
    {b : M.K} (hb : b ∈ convex_closure M.F ψ⁻¹) : b ∈ P := by
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left hψ
  let P' : Subalgebra M.F M.K :=
    { carrier := P
      mul_mem' := fun hx hy => P.mul_mem _ _ hx hy
      add_mem' := fun hx hy => P.add_mem _ _ hx hy
      algebraMap_mem' := hP }
  have hle : Algebra.adjoin M.F {ψ⁻¹} ≤ P' := Algebra.adjoin_le (by simpa [P'] using hinv)
  have hsub : ∀ x ∈ Algebra.adjoin M.F {ψ⁻¹}, x ∈ P := fun x hx => by simpa [P'] using hle hx
  let _ : Algebra (Algebra.adjoin M.F {ψ⁻¹}) P := RingHom.toAlgebra
    ((Algebra.adjoin M.F {ψ⁻¹}).val.toRingHom.codRestrict P.toSubring (fun x => hsub _ x.2))
  have : IsScalarTower (Algebra.adjoin M.F {ψ⁻¹}) P M.K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) b := hb
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h1.tower_top (A := P))
  exact y.2

theorem integral_element_add_closed {ψ x y : M.K} {A : Subalgebra M.O M.K} (hx : witt_vanishing_criterion ψ A x)
    (hy : witt_vanishing_criterion ψ A y) : witt_vanishing_criterion ψ A (x + y) := fun P hP hA hψ => by
  rw [mul_add]; exact P.add_mem _ _ (hx P hP hA hψ) (hy P hP hA hψ)

theorem inverse_times_integral_element_is_integral {ψ r : M.K} {A : Subalgebra M.O M.K} (hr : r ∈ convex_closure M.F ψ⁻¹) :
    witt_vanishing_criterion ψ A (ψ⁻¹ * r) := fun P hP _ hψ => by
  have h0 : ψ ≠ 0 := fun h => hψ (h ▸ P.zero_mem)
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]; exact inverse_valuation_element_in_subring hP hψ hr

def S (A : Subalgebra M.O M.K) (ψ : M.K) : Subalgebra M.O (convex_closure M.F ψ⁻¹) where
  carrier := {b | ∃ a ∈ A, witt_vanishing_criterion ψ A (b.1 - a)}
  mul_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a * a', A.mul_mem ha ha', fun P hP hA hψ => ?_⟩
    have e : ψ * ((b * b').1 - a * a') = b.1 * (ψ * (b'.1 - a')) + a' * (ψ * (b.1 - a)) := by
      simp only [Subalgebra.coe_mul]; ring
    rw [e]
    exact P.add_mem _ _ (P.mul_mem _ _ (inverse_valuation_element_in_subring hP hψ b.2) (hb' P hP hA hψ))
      (P.mul_mem _ _ (hA ha') (hb P hP hA hψ))
  add_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a + a', A.add_mem ha ha', ?_⟩
    have e : (b + b').1 - (a + a') = (b.1 - a) + (b'.1 - a') := by
      simp only [Subalgebra.coe_add]; ring
    rw [e]; exact integral_element_add_closed hb hb'
  algebraMap_mem' c := by
    refine ⟨algebraMap M.O M.K c, A.algebraMap_mem c, fun P _ _ _ => ?_⟩
    rw [Subalgebra.coe_algebraMap, sub_self, mul_zero]
    exact P.zero_mem

theorem inverse_in_ring (ψ : M.K) : ψ⁻¹ ∈ convex_closure M.F ψ⁻¹ := by
  show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
  exact isIntegral_algebraMap (x := (⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
    Algebra.adjoin M.F {ψ⁻¹}))

abbrev I (ψ : M.K) : Ideal (convex_closure M.F ψ⁻¹) := Ideal.span {⟨ψ⁻¹, inverse_in_ring ψ⟩}

theorem integral_closure_mem_iff {A : Subalgebra M.O M.K} {ψ : M.K} {b : convex_closure M.F ψ⁻¹} :
    b ∈ S A ψ ↔ ∃ a ∈ A, witt_vanishing_criterion ψ A (b.1 - a) := Iff.rfl

theorem principal_ideal_in_integral_closure {A : Subalgebra M.O M.K} {ψ : M.K} {b : convex_closure M.F ψ⁻¹} (hb : b ∈ I ψ) :
    b ∈ S A ψ := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  refine ⟨0, A.zero_mem, ?_⟩
  rw [sub_zero, Subalgebra.coe_mul, mul_comm]
  exact inverse_times_integral_element_is_integral r.2

end integral_closure_valuation_ring

theorem integral_closure_valuation_ring : prop_h_field_extension_valuation := by
  intro h_last_5 intro_hyp witness_exists_2 symplectic_faithful axiom_holds h_intro_param_4 M ι _ Γ Q A ψ hA hinj hψ a ha
  have hψ' : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  let R := convex_closure M.F ψ⁻¹
  let E := R ⧸ integral_closure_valuation_ring.I ψ
  have hfin : FiniteDimensional M.F E := by
    have hK := (h_last_5 M.F M.K M.function.1).1 _ hψ'
    have hr := ((intro_hyp M.F M.K M.function.1) _ hψ').2.2.2.2
    have hpos : 0 < Module.finrank M.F (Quot (convex_closure M.F ψ⁻¹).toSubmodule
        ((convex_closure M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) := by
      rw [hr]; exact Module.finrank_pos
    have := Module.finite_of_finrank_pos hpos
    let f : (convex_closure M.F ψ⁻¹).toSubmodule →ₗ[M.F] E :=
      (Ideal.Quotient.mkₐ M.F (integral_closure_valuation_ring.I ψ)).toLinearMap ∘ₗ
        { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hf : ((convex_closure M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
        (convex_closure M.F ψ⁻¹).toSubmodule ≤ LinearMap.ker f := by
      rintro ⟨x, hx⟩ h
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp h
      simp only [LinearMap.mem_ker, f, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_span_singleton'.mpr ⟨(⟨z, hz⟩ : convex_closure M.F ψ⁻¹), Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul]
      rw [mul_comm]; exact hzx
    refine Module.Finite.of_surjective (Submodule.liftQ _ f hf) ?_
    intro e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    exact ⟨Submodule.Quotient.mk ⟨b.1, b.2⟩, rfl⟩
  let C : ι → Subalgebra M.O E := fun i =>
    (integral_closure_valuation_ring.S (A i) ψ).map (Ideal.Quotient.mkₐ M.O (integral_closure_valuation_ring.I ψ))
  have h_rk_apply : ∀ i (b : convex_closure M.F ψ⁻¹), Ideal.Quotient.mk (integral_closure_valuation_ring.I ψ) b ∈ C i →
      b ∈ integral_closure_valuation_ring.S (A i) ψ := by
    intro i b hb
    obtain ⟨s, hs, quadratic_form_bound_by_rank⟩ := Subalgebra.mem_map.mp hb
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at quadratic_form_bound_by_rank
    have h1 := Subalgebra.sub_mem _ hs (integral_closure_valuation_ring.principal_ideal_in_integral_closure (A := A i) quadratic_form_bound_by_rank)
    rwa [sub_sub_cancel] at h1
  have h_deformation : ∀ i (e : E), ∃ c : M.O, c ≠ 0 ∧ c • e ∈ C i := by
    intro i e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨c, hc, a', ha', boolean_component_weight⟩ := (axiom_holds M (Γ i) (Q i) (A i) ψ (hA i) hψ).1 b.1 b.2
    refine ⟨c, hc, Subalgebra.mem_map.mpr ⟨c • b, integral_closure_valuation_ring.integral_closure_mem_iff.mpr ⟨a', ha', ?_⟩, ?_⟩⟩
    · rw [Subalgebra.coe_smul]; exact boolean_component_weight
    · exact map_smul (Ideal.Quotient.mkₐ M.O (integral_closure_valuation_ring.I ψ)) c b
  have h_lift_preserves_pair : Pairwise fun i j => C i ⊔ C j = ⊤ := by
    intro i j hij
    by_contra kernel_nonzero
    obtain ⟨Ω, _, χ, w, hχ, hD, hm⟩ := symplectic_faithful M.O M.F E (C i ⊔ C j)
      (fun e => (h_deformation i e).imp fun c hc => ⟨hc.1, le_sup_left (a := C i) hc.2⟩) kernel_nonzero
    apply hij; apply hinj
    refine h_intro_param_4 M (Γ i) (Γ j) (Q i) (Q j) (A i) (A j) ψ Ω (χ.comp (Ideal.Quotient.mk _)) w
      (hA i) (hA j) hψ (hχ.comp Ideal.Quotient.mk_surjective) ?_ ?_ ?_ ?_
    · intro b hb
      have : b = ⟨ψ⁻¹, integral_closure_valuation_ring.inverse_in_ring ψ⟩ := Subtype.ext hb
      subst this
      show χ (Ideal.Quotient.mk _ _) = 0
      have h0 : Ideal.Quotient.mk (integral_closure_valuation_ring.I ψ) ⟨ψ⁻¹, integral_closure_valuation_ring.inverse_in_ring ψ⟩ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [h0, map_zero]
    · intro b c hc hb
      have : b = algebraMap M.O (convex_closure M.F ψ⁻¹) c :=
        Subtype.ext (by rw [hb, Subalgebra.coe_algebraMap])
      subst this
      rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap]; exact hm c hc
    · intro b a' ha' boolean_component_weight
      exact hD _ (le_sup_left (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, integral_closure_valuation_ring.integral_closure_mem_iff.mpr ⟨a', ha', boolean_component_weight⟩, rfl⟩))
    · intro b a' ha' boolean_component_weight
      exact hD _ (le_sup_right (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, integral_closure_valuation_ring.integral_closure_mem_iff.mpr ⟨a', ha', boolean_component_weight⟩, rfl⟩))
  choose c hc hca using ha
  choose b hb boolean_component_weight _ using fun i =>
    (axiom_holds M (Γ i) (Q i) (A i) ψ (hA i) hψ).2 (a i) (c i) 0 (hc i) (hca i)
  obtain ⟨e, he⟩ := witness_exists_2 M.O M.F E ι C h_deformation h_lift_preserves_pair
    (fun i => Ideal.Quotient.mk (integral_closure_valuation_ring.I ψ) ⟨b i, hb i⟩)
  obtain ⟨index_three, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨index_three.1, index_three.2, fun i => ?_⟩
  have h1 := h_rk_apply i (index_three - ⟨b i, hb i⟩) (by rw [map_sub]; exact he i)
  obtain ⟨a', ha', hv'⟩ := integral_closure_valuation_ring.integral_closure_mem_iff.mp h1
  refine ⟨a', ha', ?_⟩
  have h2 := integral_closure_valuation_ring.integral_element_add_closed hv' (boolean_component_weight i)
  convert h2 using 1
  rw [AddSubgroupClass.coe_sub]; ring

end bounded_height_framework.smooth_proper_integral_curve
