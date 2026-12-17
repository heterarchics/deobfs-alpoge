import Proofs.flat_derivation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

namespace galois_fixed_points

section Group

variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F] (K : Type) [Field K] [Algebra K Ω]

def galois_group_subgroup_galois_fixed_points : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {τ | valuation_basis_data F τ}
  one_mem' := ⟨RingEquiv.refl F, fun _ => rfl⟩
  mul_mem' := by
    rintro τ₁ τ₂ ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
    exact ⟨j₂.trans j₁, fun c => by simp [h₁, h₂]⟩
  inv_mem' := by
    rintro τ ⟨j, h⟩
    refine ⟨j.symm, fun c => j.injective ?_⟩
    rw [RingEquiv.apply_symm_apply, h]
    simp

end Group

theorem point_in_open_range_via_stalk {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [IsAlgClosed Ω]
    (M : IntermediateField ℂ Ω) [Algebra.IsAlgebraic M Ω] (i e : Ω →+* Ω')
    (h_level_bound_3 : ∀ m ∈ M, i m = e m) (z : Ω) : ∃ r, e z = i r := by
  set P := (minpoly M z).map (algebraMap M Ω) with hP
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z))
  have hcomp : i.comp (algebraMap M Ω) = e.comp (algebraMap M Ω) := by
    ext m
    exact h_level_bound_3 m m.2
  have hz : (P.map i).eval (e z) = 0 := by
    rw [hP, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := P))] at hz
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
    hP0, sub_eq_zero] at hz
  obtain ⟨a, -, ha⟩ := hz
  exact ⟨a, ha⟩

theorem fixed_points_in_base_field {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    [Algebra.IsAlgebraic (finite_set_of_pullbacks Ω F) Ω] (hC : valuation_aeval_commutes) (hg : 2 ≤ genus_2 Ω F) (x : Ω)
    (hx : ∀ τ ∈ galois_group_subgroup_galois_fixed_points F (finite_set_of_pullbacks Ω F), τ x = x) : x ∈ finite_set_of_pullbacks Ω F := by
  have : IsAlgClosed Ω := alg_closed_char_zero_with_transcendental_ext.h_alg_closed F
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have h_log_height_bound_14 : ∀ m ∈ finite_set_of_pullbacks Ω F, i.toRingHom m = e.toRingHom m :=
    fun m hm => hm Ω' F' i e j j' hi he
  choose ρ hρ using point_in_open_range_via_stalk (finite_set_of_pullbacks Ω F) i.toRingHom e.toRingHom h_log_height_bound_14
  choose ρ' h_one_le_rho using point_in_open_range_via_stalk (finite_set_of_pullbacks Ω F) e.toRingHom i.toRingHom fun m hm => (h_log_height_bound_14 m hm).symm
  have h_injective_10 : Function.Injective i := i.toRingHom.injective
  have e_injective_2 : Function.Injective e := e.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hρ h_one_le_rho
  let r : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω :=
    { toFun := ρ
      invFun := ρ'
      left_inv := fun z => e_injective_2 (by rw [← h_one_le_rho, hρ])
      right_inv := fun z => h_injective_10 (by rw [← hρ, h_one_le_rho])
      map_mul' := fun a b => h_injective_10 (by rw [← hρ, map_mul, map_mul, hρ, hρ])
      map_add' := fun a b => h_injective_10 (by rw [← hρ, map_add, map_add, hρ, hρ])
      commutes' := fun m => h_injective_10 (by rw [← hρ]; exact (h_log_height_bound_14 m m.2).symm) }
  have group_morphism_eq_of_hom_eq : i.toRingHom.comp r.toRingEquiv.toRingHom = e.toRingHom := by
    ext z
    exact (hρ z).symm
  have hr : r ∈ galois_group_subgroup_galois_fixed_points F (finite_set_of_pullbacks Ω F) :=
    hC Ω F Ω' F' i.toRingHom j hi hg r.toRingEquiv j' (group_morphism_eq_of_hom_eq ▸ he)
  rw [hρ x]
  exact congrArg i (hx r hr).symm

end galois_fixed_points

open galois_fixed_points in
theorem implication_f_holds : prop_implication_f_derivation_extension_lattice_reduction := by
  intro hC hD g Ω F _ _ _ _ hG hg σ hσ
  have := hG.def_X
  have : IsAlgClosed Ω := hG.def_X.h_alg_closed
  have := hG.alg
  have : IsAlgClosure (finite_set_of_pullbacks Ω F) Ω := ⟨inferInstance, hG.alg⟩
  have : CharZero (finite_set_of_pullbacks Ω F) := charZero_of_injective_algebraMap (algebraMap ℂ _).injective
  have : IsGalois (finite_set_of_pullbacks Ω F) Ω := {}
  have hg' : 2 ≤ genus_2 Ω F := hG.v_rank_eq_g ▸ hg
  obtain ⟨s, hs⟩ := hD Ω F 0
  let K : IntermediateField (finite_set_of_pullbacks Ω F) Ω := IntermediateField.adjoin (finite_set_of_pullbacks Ω F) (s : Set Ω)
  have : FiniteDimensional (finite_set_of_pullbacks Ω F) K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h_uniform_zero_bound : K.fixingSubgroup ≤ galois_group_subgroup_galois_fixed_points F (finite_set_of_pullbacks Ω F) := by
    intro τ hτ
    obtain ⟨j, hj, -⟩ := hs τ.toRingEquiv fun c hc =>
      (mem_fixingSubgroup_iff _).1 hτ c (IntermediateField.subset_adjoin _ _ hc)
    exact ⟨j, hj⟩
  have hopen :=
    Subgroup.isOpen_mono h_uniform_zero_bound K.fixingSubgroup_isOpen
  let H : ClosedSubgroup (Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω) :=
    ⟨galois_group_subgroup_galois_fixed_points F (finite_set_of_pullbacks Ω F), Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : IntermediateField.fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [IntermediateField.mem_bot]
    exact ⟨⟨x, fixed_points_in_base_field hC hg' x fun τ hτ => hx ⟨τ, hτ⟩⟩, rfl⟩
  have htop : galois_group_subgroup_galois_fixed_points (Ω := Ω) F (finite_set_of_pullbacks Ω F) = ⊤ := by
    have := InfiniteGalois.fixingSubgroup_fixedField H
    rw [hfix, IntermediateField.fixingSubgroup_bot] at this
    exact this.symm
  let σ' : Ω ≃ₐ[finite_set_of_pullbacks Ω F] Ω := AlgEquiv.ofRingEquiv (f := σ) fun m => hσ m m.2
  have hσ' : σ' ∈ galois_group_subgroup_galois_fixed_points (Ω := Ω) F (finite_set_of_pullbacks Ω F) := htop ▸ Subgroup.mem_top σ'
  exact hσ'

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
