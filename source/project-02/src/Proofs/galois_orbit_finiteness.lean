import Proofs.flat_derivation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

namespace galois_orbit_finiteness

open Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

theorem galois_aut_composition_closed {σ τ : Ω ≃ₐ[ℂ] Ω} (hσ : valuation_basis_data F σ) (hτ : valuation_basis_data F τ) : valuation_basis_data F ⇑(σ * τ) := by
  obtain ⟨a, ha⟩ := hσ
  obtain ⟨b, hb⟩ := hτ
  exact ⟨b.trans a, fun c => by simp [ha, hb]⟩

theorem galois_aut_identity_satisfies_f : valuation_basis_data F ⇑(1 : Ω ≃ₐ[ℂ] Ω) := ⟨RingEquiv.refl F, fun c => by simp⟩

variable (F) in
def f_orbit (x : Ω) : Set Ω := {y | ∃ σ : Ω ≃ₐ[ℂ] Ω, valuation_basis_data F σ ∧ σ x = y}

theorem f_orbit_finite [alg_closed_char_zero_with_transcendental_ext Ω F] (hU : padic_norm_unit_ideal) (hO : uniqueness_of_embeddings) (hg : 2 ≤ genus_2 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * genus_2 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, linear_constraints d → Flat F d → d = 0)
    (x : Ω) : (f_orbit F x).Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding _ hinf
  have hσ : ∀ n, ∃ σ : Ω ≃ₐ[ℂ] Ω, valuation_basis_data F σ ∧ σ x = f n := fun n => (f n).2
  choose σ hl hx using hσ
  obtain ⟨Ω', F', _, _, _, _, _, i, e, j, j', hi, he, H⟩ := hU Ω F hg σ hl
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  obtain ⟨μ, hμ⟩ : e x ∈ Set.range i := hr ▸ Set.mem_range_self x
  refine H x μ hμ.symm (Set.Subsingleton.finite fun m hm n hn => f.injective (Subtype.ext ?_))
  rw [← hx m, ← hx n]
  exact hm.trans hn.symm

theorem fixed_element_in_base_field [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : valuation_aeval_commutes) (hO : uniqueness_of_embeddings) (hg : 2 ≤ genus_2 Ω F)
    (hd : Algebra.trdeg ℂ Ω = (3 * genus_2 Ω F - 3 : ℕ)) (hf : ∀ d : Derivation ℤ Ω Ω, linear_constraints d → Flat F d → d = 0)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[ℂ] Ω, valuation_basis_data F σ → σ c = c) : c ∈ finite_set_of_pullbacks Ω F := by
  intro Ω' F' _ _ _ _ _ i e j j' hi he
  have hr : Set.range i = Set.range e := hO Ω F hg hd hf Ω' F' i e j j' hi he
  have h_level_bound_3 : e.range = i.range := SetLike.coe_injective (by simpa [AlgHom.coe_range] using hr.symm)
  let σ : Ω ≃ₐ[ℂ] Ω := (AlgEquiv.ofInjectiveField e).trans
    ((Subalgebra.equivOfEq _ _ h_level_bound_3).trans (AlgEquiv.ofInjectiveField i).symm)
  have key : ∀ y, i (σ y) = e y := by
    intro y
    have h1 : ∀ z : i.range, i ((AlgEquiv.ofInjectiveField i).symm z) = z := fun z => by
      conv_rhs => rw [← (AlgEquiv.ofInjectiveField i).apply_symm_apply z]
      rfl
    exact h1 _
  have group_morphism_eq_of_hom_eq : compatible_field_extension (i.toRingHom.comp σ.toRingEquiv.toRingHom) j' := by
    have : i.toRingHom.comp σ.toRingEquiv.toRingHom = e.toRingHom := RingHom.ext key
    rw [this]
    exact he
  have hl : valuation_basis_data F σ := hC Ω F Ω' F' i.toRingHom j hi hg σ.toRingEquiv j' group_morphism_eq_of_hom_eq
  rw [← key c, hc σ hl]

theorem finite_orbit_implies_algebraic_galois_orbit_finiteness_3 (M : IntermediateField ℂ Ω) (x : Ω) (hfin : (f_orbit F x).Finite)
    (hM : ∀ c, (∀ σ : Ω ≃ₐ[ℂ] Ω, valuation_basis_data F σ → σ c = c) → c ∈ M) : IsAlgebraic M x := by
  classical
  set s := hfin.toFinset with hs
  have hp : ∀ σ : Ω ≃ₐ[ℂ] Ω, valuation_basis_data F σ →
      (∏ y ∈ s, (X - C y)).map (σ : Ω →+* Ω) = ∏ y ∈ s, (X - C y) := by
    intro σ hσ
    have h_zero_locus_prop : s.image σ = s := by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · simp only [Finset.mem_image, hs, Set.Finite.mem_toFinset] at hz ⊢
        obtain ⟨y, ⟨τ, hτ, rfl⟩, rfl⟩ := hz
        exact ⟨σ * τ, galois_aut_composition_closed hσ hτ, rfl⟩
      · rw [Finset.card_image_of_injective _ σ.injective]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe]
    conv_rhs => rw [← h_zero_locus_prop]
    rw [Finset.prod_image fun a _ b _ h => σ.injective h]
  have hcoeff : ∀ n, (∏ y ∈ s, (X - C y)).coeff n ∈ M := fun n => hM _ fun σ hσ => by
    simpa [coeff_map] using congrArg (coeff · n) (hp σ hσ)
  obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap M Ω) _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩)
  have h_nat_degree_bound_3 : (∏ y ∈ s, (X - C y)).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hxs : x ∈ s := by
    rw [hs, Set.Finite.mem_toFinset]
    exact ⟨1, galois_aut_identity_satisfies_f, rfl⟩
  refine ⟨q, fun h0 => h_nat_degree_bound_3.ne_zero ?_, ?_⟩
  · rw [← hq, h0, Polynomial.map_zero]
  · rw [aeval_def, eval₂_eq_eval_map, hq, eval_prod]
    exact Finset.prod_eq_zero hxs (by simp)

end galois_orbit_finiteness

open galois_orbit_finiteness in
theorem prop_chain_d_result_derivation_extension_lattice_reduction : prop_chain_d_derivation_extension_lattice_reduction := by
  intro hC h_u_nonempty hO hU g hg
  obtain ⟨Ω, F, _, _, _, _, _, hgen, hdim, homogeneous_lift_valuation_coefficient_matrix_encoding⟩ := h_u_nonempty g hg
  have hg2 : 2 ≤ genus_2 Ω F := hgen ▸ hg
  have hd : Algebra.trdeg ℂ Ω = (3 * genus_2 Ω F - 3 : ℕ) := by rw [hgen]; exact hdim
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨inferInstance, hgen, hdim, ⟨fun x => ?_⟩⟩⟩
  exact finite_orbit_implies_algebraic_galois_orbit_finiteness_3 _ x (f_orbit_finite hU hO hg2 hd homogeneous_lift_valuation_coefficient_matrix_encoding x)
    fun c hc => fixed_element_in_base_field hC hO hg2 hd homogeneous_lift_valuation_coefficient_matrix_encoding c hc

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
