import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace scheme_property_prop_a1

theorem exists_K_from_positive_definite {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) :
    ∃ W : ValuationSubring K, ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O := by
  obtain ⟨W, hW⟩ := (O.toLocalSubring.map (algebraMap F K)).exists_le_valuationSubring
  rw [LocalSubring.le_def] at hW
  obtain ⟨hsub, hloc⟩ := hW
  have hmem : ∀ a ∈ O, algebraMap F K a ∈ (O.toLocalSubring.map (algebraMap F K)).toSubring := by
    intro a ha
    rw [LocalSubring.map_toSubring]
    exact ⟨a, ha, rfl⟩
  refine ⟨W, fun a => ⟨fun ha => ?_, fun ha => hsub (hmem a ha)⟩⟩
  by_contra hO
  have ha0 : a ≠ 0 := fun h => hO (h ▸ O.zero_mem)
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left hO
  set x : (O.toLocalSubring.map (algebraMap F K)).toSubring := ⟨_, hmem _ hinv⟩ with hx
  have hu : IsUnit (Subring.inclusion hsub x) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F K a, ha⟩ (Subtype.ext ?_)
    simp [x, Subring.inclusion, ha0]
  obtain ⟨u, hu'⟩ := hu.of_map
  have key : ∀ y ∈ (O.toLocalSubring.map (algebraMap F K)).toSubring,
      ∃ b ∈ O, algebraMap F K b = y := by
    intro y hy
    rw [LocalSubring.map_toSubring] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨b, hb, rfl⟩
  obtain ⟨b, hb, hby⟩ := key _ (u⁻¹ : _ˣ).1.2
  have h1 : (x : K) * ((u⁻¹ : _ˣ) : _) = 1 := by
    rw [← hu']
    exact congrArg Subtype.val u.mul_inv
  rw [← hby] at h1
  simp only [x, ← map_mul] at h1
  have h2 : a⁻¹ * b = 1 := (algebraMap F K).injective (by simpa using h1)
  have : b = a := by
    field_simp at h2
    exact h2
  exact hO (this ▸ hb)

end scheme_property_prop_a1

theorem scheme_property_prop_a1 : prop_a1_implication_chain := by
  intro h_extra_83 h_aeval_nonzero_2 F K _ _ _ _ h_le_hi O d hO hd n ν B θ ch hA w N e he field_ext_intro
  have : IsDiscreteValuationRing O := (h_extra_83 F O hO).1
  let T : (Fin N → F) →ₗ[F] K := Fintype.linearCombination F e
  have hT : ∀ x : Fin N → F, T x = ∑ j, x j • e j := fun x =>
    Fintype.linearCombination_apply F e x
  have injective_t : Function.Injective T :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp he
  let Λ : Submodule O (Fin N → F) :=
    { carrier := {x | ∀ i, T x / θ i ^ w ∈ B i}
      add_mem' := by
        intro x y hx hy i
        simpa [map_add, add_div] using (B i).add_mem (hx i) (hy i)
      zero_mem' := by intro i; simp
      smul_mem' := by
        intro o x hx i
        have := (B i).smul_mem (hx i) o
        simp only [LinearMap.map_smul_of_tower]
        rwa [smul_div_assoc] }
  have mem_iff_ball : ∀ x, x ∈ Λ ↔ ∀ i, T x / θ i ^ w ∈ B i := fun x => Iff.rfl
  obtain ⟨W₀, h_min_model⟩ := scheme_property_prop_a1.exists_K_from_positive_definite (K := K) O
  have hcov := hA.cover W₀ h_min_model
  set i₀ := ch W₀
  have hθ₀ : θ i₀ ^ w ≠ 0 := pow_ne_zero _ (hA.patch i₀).ne
  have hli : LinearIndependent F (fun j => e j / θ i₀ ^ w) := by
    have := he.map' (LinearMap.mulRight F (θ i₀ ^ w)⁻¹)
      (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ (inv_ne_zero hθ₀)))
    convert this using 1
    funext j
    simp [div_eq_mul_inv]
  obtain ⟨c, hc0, hc⟩ := h_aeval_nonzero_2 F K h_le_hi O d hO hd (B i₀) (θ i₀) (hA.patch i₀) ⟨W₀, h_min_model, hcov⟩ N _ hli
  have hbound : ∀ x ∈ Λ, ∀ j, c * x j ∈ O := by
    intro x hx
    apply hc
    have := (mem_iff_ball x).mp hx i₀
    rw [hT, Finset.sum_div] at this
    simpa [smul_div_assoc] using this
  have term_fmemnl : ∀ j, ∃ c' : F, c' ≠ 0 ∧ c' • Pi.single j 1 ∈ Λ := by
    intro j
    have hR : is_wth_power_form d w (e j) := (field_ext_intro _).mpr (Submodule.subset_span ⟨j, rfl⟩)
    have hci : ∀ i, ∃ c : O, c ≠ 0 ∧ c • (e j / θ i ^ w) ∈ B i := by
      intro i
      refine (hA.patch i).normal _ fun W hW h_wronskian_vanish => ?_
      obtain ⟨z, hz, a, ha, hza⟩ := hR W hW
      have hl := (hA.patch i).loc W hW h_wronskian_vanish z hz
      have : e j / θ i ^ w = a * (d z / θ i) ^ w := by rw [hza, div_pow, mul_div_assoc]
      rw [this]
      exact W.mul_mem _ _ ha (W.pow_mem hl w)
    choose cc h_const_rank h_ci using hci
    refine ⟨(∏ i, cc i : O), ?_, ?_⟩
    · exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => h_const_rank i
    · intro i
      have analytic_approx : T ((∏ i, cc i : O) • Pi.single j (1 : F)) = (∏ i, cc i : O) • e j := by
        rw [LinearMap.map_smul_of_tower, hT]
        simp [Pi.single_apply]
      show T _ / θ i ^ w ∈ B i
      have H_product_rule : (∏ i, cc i : O) = cc i * ∏ i' ∈ Finset.univ.erase i, cc i' :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      have : ((∏ i, cc i : O) : F) • Pi.single j (1 : F) =
          (∏ i, cc i : O) • Pi.single j (1 : F) := rfl
      rw [this, analytic_approx, smul_div_assoc, H_product_rule, mul_comm, mul_smul]
      exact (B i).smul_mem (h_ci i) _
  let g : Λ →ₗ[O] (Fin N → O) :=
    { toFun := fun x j => ⟨c * (x : Fin N → F) j, hbound x x.2 j⟩
      map_add' := by intro x y; funext j; apply Subtype.ext; simp [mul_add]
      map_smul' := by
        intro o x; funext j; apply Subtype.ext
        simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
        change c * ((o : F) * _) = (o : F) * (c * _)
        ring }
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext; funext j
    have := congrArg (fun f => ((f j : O) : F)) hxy
    simpa [g, hc0] using this
  obtain ⟨n', b⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin N)) (LinearMap.range g)
  let fin_basis : Module.Basis (Fin n') O Λ := b.map (LinearEquiv.ofInjective g hg).symm
  let v : Fin n' → Fin N → F := fun k => (fin_basis k : Fin N → F)
  have h_det_bound_6 : ∀ k, v k ∈ Λ := fun k => (fin_basis k).2
  have hrep : ∀ x ∈ Λ, ∃ o : Fin n' → O, x = ∑ k, ((o k : O) : F) • v k := by
    intro x hx
    refine ⟨fun k => fin_basis.repr ⟨x, hx⟩ k, ?_⟩
    have := congrArg Subtype.val (fin_basis.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  have h_val_psi_iff : LinearIndependent O v := fin_basis.linearIndependent.map' Λ.subtype Λ.ker_subtype
  have h_boolean_weight : LinearIndependent F v := (LinearIndependent.iff_fractionRing O F).mp h_val_psi_iff
  have h_deformation : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [← (Pi.basisFun F (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c', hc', hm⟩ := term_fmemnl j
    obtain ⟨o, ho⟩ := hrep _ hm
    have : Pi.single j (1 : F) = ∑ k, (c'⁻¹ * (o k : F)) • v k := by
      simp_rw [mul_smul, ← Finset.smul_sum, ← ho, smul_smul, inv_mul_cancel₀ hc', one_smul]
    rw [Pi.basisFun_apply, SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hnN : n' = N := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk h_boolean_weight h_deformation)
    simpa using this.symm
  subst hnN
  refine ⟨fun k => T (v k), ?_, ?_, ?_⟩
  · exact h_boolean_weight.map' T (LinearMap.ker_eq_bot.mpr injective_t)
  · have homogeneous_submodule_as_span : Submodule.span F (Set.range fun k => T (v k)) = Submodule.span F (Set.range e) := by
      have h1 : Set.range (fun k => T (v k)) = T '' Set.range v := (Set.range_comp T v).symm ▸ rfl
      rw [h1, Submodule.span_image, top_le_iff.mp h_deformation, Submodule.map_top]
      exact Fintype.range_linearCombination F e
    intro φ
    rw [field_ext_intro, homogeneous_submodule_as_span]
  · intro a
    have hsum : ∑ j, a j • T (v j) = T (∑ k, a k • v k) := by simp [map_sum, map_smul]
    rw [hsum, ← mem_iff_ball]
    constructor
    · intro ha
      refine Submodule.sum_mem _ fun k _ => ?_
      have : a k • v k = (⟨a k, ha k⟩ : O) • v k := rfl
      rw [this]
      exact Λ.smul_mem _ (h_det_bound_6 k)
    · intro hx k
      obtain ⟨o, ho⟩ := hrep _ hx
      have h0 : ∑ k, (a k - (o k : F)) • v k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← ho, sub_self]
      have := Fintype.linearIndependent_iff.mp h_boolean_weight _ h0 k
      rw [sub_eq_zero.mp this]
      exact (o k).2

end bounded_height_framework.scheme_height_bounds.Scheme
