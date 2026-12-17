module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Filter Dual

variable {F E Ω Ω' : Type} [Field F] [Field E] [Field Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E]
  [Algebra dual_algebraic_closure_Q Ω] [Algebra dual_algebraic_closure_Q Ω']

private theorem independence_iff_linear_independence {a : F →ₐ[dual_algebraic_closure_Q] Ω} {b : E →ₐ[dual_algebraic_closure_Q] Ω} : preserves_linear_independence_valuation_independence_main_theorems a b ↔ ∀ (n : ℕ) (x : Fin n → F),
    LinearIndependent dual_algebraic_closure_Q x → ∀ y : Fin n → E, ∑ i, b (y i) * a (x i) = 0 → ∀ i, y i = 0 :=
  forall₃_congr fun _ _ _ => letI := (b : E →+* Ω).toAlgebra; Fintype.linearIndependent_iff

private theorem independence_preserved_under_composition_valuation_independence_main_theorems {F' E' : Type} [Field F'] [Field E'] [Algebra dual_algebraic_closure_Q F'] [Algebra dual_algebraic_closure_Q E']
    {a : F →ₐ[dual_algebraic_closure_Q] Ω} {b : E →ₐ[dual_algebraic_closure_Q] Ω} (h : preserves_linear_independence_valuation_independence_main_theorems a b) (k : F' →ₐ[dual_algebraic_closure_Q] F) (k' : E' →ₐ[dual_algebraic_closure_Q] E) :
    preserves_linear_independence_valuation_independence_main_theorems (a.comp k) (b.comp k') := by
  refine independence_iff_linear_independence.2 fun n x hx y e i => ?_
  have := independence_iff_linear_independence.1 h n (k ∘ x) (hx.map' k.toLinearMap (LinearMap.ker_eq_bot.2 k.injective)) (k' ∘ y)
    (by simpa using e) i
  simpa using this

private theorem independence_reflected_under_composition {a : F →ₐ[dual_algebraic_closure_Q] Ω} {b : E →ₐ[dual_algebraic_closure_Q] Ω} (l : Ω →ₐ[dual_algebraic_closure_Q] Ω')
    (h : preserves_linear_independence_valuation_independence_main_theorems (l.comp a) (l.comp b)) : preserves_linear_independence_valuation_independence_main_theorems a b :=
  independence_iff_linear_independence.2 fun n x hx y e => independence_iff_linear_independence.1 h n x hx y (by simpa using congrArg l e)

private theorem independence_of_complex_embeddings [Algebra dual_algebraic_closure_Q ℂ] {ev : Bool → E →ₐ[dual_algebraic_closure_Q] ℂ}
    (h : modular_pairing_condition (E := fun _ => E) ev) : preserves_linear_independence_valuation_independence_main_theorems (ev false) (ev true) := by
  refine independence_iff_linear_independence.2 fun n x hx y e i => ?_
  have mem : ∀ c, ev true c ∈ IntermediateField.adjoin dual_algebraic_closure_Q (⋃ (j' : Bool) (_ : j' ≠ false), Set.range (ev j')) :=
    fun c => IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨true, by decide, c, rfl⟩)
  have h0 := Fintype.linearIndependent_iff.1 (h false n x hx) (fun i => ⟨ev true (y i), mem _⟩)
    (by simpa [Algebra.smul_def] using e) i
  have h1 : ev true (y i) = 0 := congrArg Subtype.val h0
  simpa using h1

private theorem alg_hom_injective_via_comp {K L : Type} [Field K] [Field L] [Algebra K L] {a : K →+* dual_algebraic_closure_Q} {ψ : L →+* F}
    (h : proper_flat_pullback_cover_structure a ψ) {b c : F →ₐ[dual_algebraic_closure_Q] Ω} (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

private theorem adjoin_of_preimage_is_top [Algebra dual_algebraic_closure_Q ℂ] (S : Set ℂ) :
    IntermediateField.adjoin dual_algebraic_closure_Q (((↑) : IntermediateField.adjoin dual_algebraic_closure_Q S → ℂ) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin dual_algebraic_closure_Q S)
  have h_zero_locus_prop : ((↑) : IntermediateField.adjoin dual_algebraic_closure_Q S → ℂ) '' (((↑) : IntermediateField.adjoin dual_algebraic_closure_Q S → ℂ) ⁻¹' S) =
      S := by
    ext c
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact hφ
    · intro hc
      exact ⟨⟨c, IntermediateField.subset_adjoin _ _ hc⟩, hc, rfl⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, h_zero_locus_prop]

private def eval_succ_poly (g : ℕ) : (Bool → Fin g → ℂ) ≃ₜ (Bool → Fin g → ℂ) where
  toFun v b := bif b then v true else v false + v true
  invFun v b := bif b then v true else v false - v true
  left_inv v := funext fun b => by cases b <;> simp
  right_inv v := funext fun b => by cases b <;> simp
  continuous_toFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).add (continuous_apply true)
    · exact continuous_apply true
  continuous_invFun := continuous_pi fun b => by
    cases b
    · exact (continuous_apply false).sub (continuous_apply true)
    · exact continuous_apply true

attribute [local irreducible] prime_avoids_spec_image geometrically_integral_proper_over_spec.morphism_group_map in
public theorem opaque_implication_chain_6_result : implication_chain_to_bound_via_embeddings := by
  intro hF h_t_2 hPL h_bilinear_bound_2 _ g M hM τ hEven hAlg E _ _ x hx K F _ _ _ _ A a u ψ j hg hB
  have l_prime_exists := hF.algebraic_closure_uniqueness_instance
  obtain ⟨h_special_derivation, const_fn_bound⟩ := hF.build_monic_poly g M hM τ hEven hAlg E x hx
  haveI : Countable E := h_special_derivation
  haveI : Countable F := Function.Injective.countable (j : F →+* E).injective
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := hB.closure
  have up : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (b : F →ₐ[dual_algebraic_closure_Q] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap dual_algebraic_closure_Q Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap dual_algebraic_closure_Q Ω).comp a) = (algebraMap dual_algebraic_closure_Q Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt existence_special_eigenvector uniq using fun (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (b : F →ₐ[dual_algebraic_closure_Q] Ω) => (hPL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω')
      (b : F →ₐ[dual_algebraic_closure_Q] Ω), A.morphism_group_map (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hPL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (existence_special_eigenvector _ b))
  have inj : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω'),
      Function.Injective (A.morphism_group_map (l : Ω →+* Ω') (base l)) := fun l => ((hPL K _ A _).2.2.2 _ _ _ (base l)).1
  have h_pt_injective : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (b c : F →ₐ[dual_algebraic_closure_Q] Ω), pt Ω b = pt Ω c → b = c :=
    fun b c e => alg_hom_injective_via_comp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (((hPL K _ A _).2.1 _ _ (existence_special_eigenvector _ c)).2 _ (by have := existence_special_eigenvector _ b; rwa [e] at this))
  have val : ∀ z (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev → u z = pt ℂ (ev.comp j) := fun z ev boolean_component_weight =>
    uniq _ _ _ (hB.point z ev boolean_component_weight)
  have h_fixed_point_2 : ∀ (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) (b : F →ₐ[dual_algebraic_closure_Q] ℂ), (∀ y, σ (b y) = b y) →
      A.morphism_group_map ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ)) (pt ℂ b) = pt ℂ b := fun σ b h => by
    rw [map, show (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp b = b from AlgHom.ext h]
  have h_sigma_embedding : ∀ (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) (b : F →ₐ[dual_algebraic_closure_Q] ℂ),
      A.morphism_group_map ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ)) (pt ℂ b) = pt ℂ b →
        ∀ y, σ (b y) = b y := fun σ b h y => by
    rw [map] at h
    exact DFunLike.congr_fun (h_pt_injective _ _ h) y
  have h_det_bound_2 : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[dual_algebraic_closure_Q] ℂ, theta_evaluation_condition τ x z ev := by
    rw [← (Homeomorph.funUnique Unit (Fin g → ℂ)).residual_map_eq]
    exact Filter.eventually_map.2 ((const_fn_bound Unit).mono fun z ⟨ev, boolean_component_weight, _⟩ => ⟨ev (), boolean_component_weight ()⟩)
  refine ⟨?_, ?_⟩
  ·
    have h_upper_unipotent_eq : ∀ᶠ z in residual (Bool → Fin g → ℂ), ∃ ev : Bool → E →ₐ[dual_algebraic_closure_Q] ℂ,
        (∀ b, theta_evaluation_condition τ x (eval_succ_poly g z b) (ev b)) ∧ modular_pairing_condition (E := fun _ => E) ev := by
      have h := const_fn_bound Bool
      rw [← (eval_succ_poly g).residual_map_eq] at h
      exact Filter.eventually_map.1 h
    obtain ⟨z, ⟨ev, boolean_component_weight, hi⟩, ⟨eval2_vanishing_specialized, hv', hi'⟩⟩ := (dense_of_mem_residual ((const_fn_bound Bool).and h_upper_unipotent_eq)).nonempty
    have homogeneous_form_eval_diophantine_approximation_main_2 : eval2_vanishing_specialized true = ev true :=
      (hF.dual_uniqueness_and_galois_instance g M hM τ hEven hAlg E x hx (z true) (ev true) (boolean_component_weight true)).1 _ (hv' true)
    set e₁ : F →ₐ[dual_algebraic_closure_Q] ℂ := (ev false).comp j
    set e₂ : F →ₐ[dual_algebraic_closure_Q] ℂ := (ev true).comp j
    set e₃ : F →ₐ[dual_algebraic_closure_Q] ℂ := (eval2_vanishing_specialized false).comp j
    have d₁₂ : preserves_linear_independence_valuation_independence_main_theorems e₁ e₂ := independence_preserved_under_composition_valuation_independence_main_theorems (independence_of_complex_embeddings hi) j j
    have d₃₂ : preserves_linear_independence_valuation_independence_main_theorems e₃ e₂ := by
      have := independence_preserved_under_composition_valuation_independence_main_theorems (independence_of_complex_embeddings hi') j j
      rwa [homogeneous_form_eval_diophantine_approximation_main_2] at this
    have u₁ : u (z false) = pt ℂ e₁ := val _ _ (boolean_component_weight false)
    have sum_problem_instance_parameters : u (z true) = pt ℂ e₂ := val _ _ (boolean_component_weight true)
    have u₃ : u (z false + z true) = pt ℂ e₃ := val _ _ (hv' false)
    set S : Set ℂ := Set.range e₁ ∪ Set.range e₂
    set Φ : IntermediateField dual_algebraic_closure_Q ℂ := IntermediateField.adjoin dual_algebraic_closure_Q S
    have m₁ : ∀ y, e₁ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inl ⟨y, rfl⟩)
    have m₂ : ∀ y, e₂ y ∈ Φ := fun y => IntermediateField.subset_adjoin _ _ (Or.inr ⟨y, rfl⟩)
    haveI : Countable Φ := by
      haveI : Countable dual_algebraic_closure_Q := Cardinal.mk_le_aleph0_iff.1
        ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ dual_algebraic_closure_Q).trans (sup_le Cardinal.mk_le_aleph0 le_rfl))
      haveI : Countable S := ((Set.countable_range e₁).union (Set.countable_range e₂)).to_subtype
      exact Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le dual_algebraic_closure_Q S).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    have m₃ : ∀ y, e₃ y ∈ Φ := fun y => by
      obtain ⟨φ, hφ⟩ := (l_prime_exists Φ Φ.val).1 (e₃ y) fun σ hσ => by
        have f₁ := h_fixed_point_2 σ e₁ fun y => hσ ⟨_, m₁ y⟩
        have f₂ := h_fixed_point_2 σ e₂ fun y => hσ ⟨_, m₂ y⟩
        rw [← u₁] at f₁
        rw [← sum_problem_instance_parameters] at f₂
        have f₃ : A.morphism_group_map ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ)) (pt ℂ e₃) = pt ℂ e₃ := by
          rw [← u₃, map_add, map_add, f₁, f₂]
        exact h_sigma_embedding σ e₃ f₃ y
      rw [← hφ]
      exact φ.2
    let i₁ : F →ₐ[dual_algebraic_closure_Q] Φ := e₁.codRestrict Φ.toSubalgebra m₁
    let i₂ : F →ₐ[dual_algebraic_closure_Q] Φ := e₂.codRestrict Φ.toSubalgebra m₂
    let μ : F →ₐ[dual_algebraic_closure_Q] Φ := e₃.codRestrict Φ.toSubalgebra m₃
    have c₁ : Φ.val.comp i₁ = e₁ := AlgHom.ext fun _ => rfl
    have c₂ : Φ.val.comp i₂ = e₂ := AlgHom.ext fun _ => rfl
    have c₃ : Φ.val.comp μ = e₃ := AlgHom.ext fun _ => rfl
    have top : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range i₁ ∪ Set.range i₂) = ⊤ := by
      refine eq_top_iff.2 ((adjoin_of_preimage_is_top S).symm.le.trans (IntermediateField.adjoin.mono _ _ _ ?_))
      rintro φ (⟨y, hy⟩ | ⟨y, hy⟩)
      · exact Or.inl ⟨y, Subtype.ext hy⟩
      · exact Or.inr ⟨y, Subtype.ext hy⟩
    have fderiv_phi_at_identity : preserves_linear_independence_valuation_independence_main_theorems i₁ i₂ := independence_reflected_under_composition Φ.val (by rw [c₁, c₂]; exact d₁₂)
    have H_product_rule : dual_algebra_compatibility i₁ i₂ := (((h_t_2 F F).2 Φ i₁ i₂).2.1).2 ⟨fderiv_phi_at_identity, top⟩
    have preserves_independence : preserves_linear_independence_valuation_independence_main_theorems μ i₂ := independence_reflected_under_composition Φ.val (by rw [c₃, c₂]; exact d₃₂)
    have hsum : pt Φ i₁ + pt Φ i₂ = pt Φ μ := inj Φ.val (by
      rw [map_add, map, map, map, c₁, c₂, c₃, ← u₁, ← sum_problem_instance_parameters, ← u₃, map_add])
    obtain ⟨Ψ, _, _, k₁, k₂, φ', x', hk, hsr⟩ := h_bilinear_bound_2 g M hM τ hEven hAlg E x hx hg
    obtain ⟨b⟩ := hB.back
    have prod_map_scalar_id : preserves_linear_independence_valuation_independence_main_theorems k₁ k₂ := ((((h_t_2 E E).2 Ψ k₁ k₂).2.1).1 hk).1
    obtain ⟨l, -, -⟩ := ((h_t_2 E E).2 Φ (i₁.comp b) (i₂.comp b)).2.2 Ψ k₁ k₂ hk (independence_preserved_under_composition_valuation_independence_main_theorems fderiv_phi_at_identity b b)
    obtain ⟨l', -, -⟩ := ((h_t_2 F F).2 Ψ (k₁.comp j) (k₂.comp j)).2.2 Φ i₁ i₂ H_product_rule (independence_preserved_under_composition_valuation_independence_main_theorems prod_map_scalar_id j j)
    refine ⟨Φ, inferInstance, inferInstance, i₁, i₂, μ, pt Φ i₁, pt Φ i₂, l φ', l ∘ x', H_product_rule, preserves_independence, existence_special_eigenvector Φ i₁,
      existence_special_eigenvector Φ i₂, ?_, hF.dual_property_8 Ψ Φ l l' (g + g) φ' x' hsr⟩
    rw [hsum]
    exact existence_special_eigenvector Φ μ
  ·
    have h_eventually_exists : ∀ᶠ z in residual (Fin g → ℂ), ∃ ev : E →ₐ[dual_algebraic_closure_Q] ℂ, theta_evaluation_condition τ x (-z) ev := by
      have h := h_det_bound_2
      rw [← (Homeomorph.neg (Fin g → ℂ)).residual_map_eq] at h
      exact (Filter.eventually_map.1 h).mono fun z hz => hz
    obtain ⟨z, ⟨h_dense, hv₁⟩, ⟨hv_snd, hv₂⟩⟩ := (dense_of_mem_residual (h_det_bound_2.and h_eventually_exists)).nonempty
    set e : F →ₐ[dual_algebraic_closure_Q] ℂ := h_dense.comp j
    set e' : F →ₐ[dual_algebraic_closure_Q] ℂ := hv_snd.comp j
    have hu₁ : u z = pt ℂ e := val _ _ hv₁
    have hu₂ : u (-z) = pt ℂ e' := val _ _ hv₂
    have hinj : Function.Injective e := (e : F →+* ℂ).injective
    have hrange : ∀ y, e' y ∈ e.range := fun y => (AlgHom.mem_range e).2 ((l_prime_exists F e).1 (e' y) fun σ hσ => by
      have h1 := h_fixed_point_2 σ e hσ
      rw [← hu₁] at h1
      have h2 : A.morphism_group_map ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ) : ℂ →+* ℂ) (base (σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ)) (pt ℂ e') = pt ℂ e' := by
        rw [← hu₂, map_neg, map_neg, h1]
      exact h_sigma_embedding σ e' h2 y)
    let ι : F →ₐ[dual_algebraic_closure_Q] F := (AlgEquiv.ofInjective e hinj).symm.toAlgHom.comp (e'.codRestrict e.range hrange)
    have hι : e.comp ι = e' := AlgHom.ext fun y => by
      rw [AlgHom.comp_apply, ← AlgEquiv.ofInjective_apply e hinj (ι y)]
      show ((AlgEquiv.ofInjective e hinj) ((AlgEquiv.ofInjective e hinj).symm ⟨e' y, hrange y⟩) : ℂ) = e' y
      rw [AlgEquiv.apply_symm_apply]
    have hneg : pt F ι = -pt F (AlgHom.id dual_algebraic_closure_Q F) := inj e (by
      rw [map, map_neg, map, hι, AlgHom.comp_id, ← hu₁, ← hu₂, map_neg])
    refine ⟨ι, pt F (AlgHom.id dual_algebraic_closure_Q F), existence_special_eigenvector F (AlgHom.id dual_algebraic_closure_Q F), ?_⟩
    rw [← hneg]
    exact existence_special_eigenvector F ι

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
