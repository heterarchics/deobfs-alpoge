import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace finite_field_all_frobenius_powers

open FiniteField

variable {k : Type} [Field k]

theorem spec_preserves_composition {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (σ : S →ₐ[k] T) (τ : R →ₐ[k] S) :
    spec_map_of_ring_hom_galois_stabilizer_spec σ ≫ spec_map_of_ring_hom_galois_stabilizer_spec τ = spec_map_of_ring_hom_galois_stabilizer_spec (σ.comp τ) := by
  apply Over.OverMorphism.ext
  simp only [spec_map_of_ring_hom_galois_stabilizer_spec, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_toRingHom]

theorem spec_map_id {R : Type} [CommRing R] [Algebra k R] : spec_map_of_ring_hom_galois_stabilizer_spec (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [spec_map_of_ring_hom_galois_stabilizer_spec, Over.homMk_left, Over.id_left]
  exact Spec.map_id _

theorem spec_injective_dual_space_heights {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {σ τ : R →ₐ[k] S} (h : (spec_map_of_ring_hom_galois_stabilizer_spec σ).left = (spec_map_of_ring_hom_galois_stabilizer_spec τ).left) : σ = τ := by
  simp only [spec_map_of_ring_hom_galois_stabilizer_spec, Over.homMk_left] at h
  have h' := Spec.map_injective h
  exact AlgHom.ext fun x => congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of S => g.hom x) h'

theorem galois_fixed_on_algebraic_elements {s : Set (integral_span k)} (σ : galois_group_fixing_set s) {x : integral_span k}
    (hx : x ∈ insert (block_to_move k) s ∪ {x | IsAlgebraic k x}) : σ.1 x = x :=
  (mem_fixingSubgroup_iff _).1 σ.2 x hx

theorem algebraic_element_in_algebraic_closure_spectrum_map_and_frobenius_properties {x : integral_span k} (hx : IsAlgebraic k x) : x ∈ padic_integral_closure (block_to_move k) := by
  show x ∈ integralClosure _ _
  rw [mem_integralClosure_iff]
  exact hx.isIntegral.tower_top

theorem valuation_subring_nonunit_is_zero {O : ValuationSubring (integral_span k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    {d : integral_span k} (hd : IsAlgebraic k d) (hn : d ∈ O.nonunits) : d = 0 := by
  have hinv : d⁻¹ ∈ O :=
    hO _ (mem_algebraicClosure_iff.1 (inv_mem (mem_algebraicClosure_iff.2 hd)))
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hn with h | h
  · exact h
  · exact (h hinv).elim

theorem alg_aut_power_on_valuation_subring {O : ValuationSubring (integral_span k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    (φ : integral_span k ≃ₐ[k] integral_span k) (n : ℕ) (hφ : congruent_mod_lattice_matrix_quadratic_forms_2 O φ (· ^ n)) {x : integral_span k}
    (hx : IsAlgebraic k x) : φ x = x ^ n := by
  have h1 : φ x - x ^ n ∈ O.nonunits := (hφ x (hO x hx)).2.2
  have a1 : φ x ∈ algebraicClosure k (integral_span k) :=
    mem_algebraicClosure_iff.2 (hx.algHom (φ : integral_span k →ₐ[k] integral_span k))
  have a2 : x ∈ algebraicClosure k (integral_span k) := mem_algebraicClosure_iff.2 hx
  exact sub_eq_zero.1 (valuation_subring_nonunit_is_zero hO (mem_algebraicClosure_iff.1 (sub_mem a1 (pow_mem a2 n))) h1)

variable [Fintype k]

theorem frobenius_pow_eq_card_pow {Ω : Type} [Field Ω] [Algebra k Ω] (m : ℕ) (x : Ω) :
    (frobeniusAlgHom k Ω ^ m) x = x ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, coe_frobeniusAlgHom]
    show (x ^ _) ^ Fintype.card k = _
    rw [← pow_mul, ← pow_succ]

theorem frobenius_commutes_with_morphism {Ω : Type} [Field Ω] [Algebra k Ω] {X : Over (Spec (.of k))} (m : ℕ)
    (ψ : Ω →ₐ[k] Ω) (c : spec k Ω ⟶ X) :
    iterated_frobenius k Ω m ≫ spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ c = spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ iterated_frobenius k Ω m ≫ c := by
  have e : (frobeniusAlgHom k Ω ^ m).comp ψ = ψ.comp (frobeniusAlgHom k Ω ^ m) :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, frobenius_pow_eq_card_pow, frobenius_pow_eq_card_pow, map_pow]
  simp only [iterated_frobenius, ← Category.assoc, spec_preserves_composition, e]

theorem frobenius_fixed_point_implies_trivial_action (symmetric_complement_splitting : matrix_equivalence) {Ω : Type} [Field Ω] [Algebra k Ω]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] {m : ℕ} (hm : 0 < m)
    (c : spec k Ω ⟶ X) (hc : iterated_frobenius k Ω m ≫ c = c) (ψ : Ω →ₐ[k] Ω)
    (hψ : ∀ x, IsAlgebraic k x → ψ x = x) : spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ c = c := by
  obtain ⟨s, -, hs⟩ := symmetric_complement_splitting k Ω X c inferInstance
  have h1 := (hs (frobeniusAlgHom k Ω ^ m) (AlgHom.id k Ω)).1
    (by rw [spec_map_id, Category.id_comp]; exact hc)
  have h2 := (hs ψ (AlgHom.id k Ω)).2 fun x hx => by
    apply hψ
    have hx' : x ^ (Fintype.card k ^ m) = x := by simpa [frobenius_pow_eq_card_pow] using h1 x hx
    refine ⟨Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow hm.ne' Fintype.one_lt_card), ?_⟩
    simp [hx']
  rwa [spec_map_id, Category.id_comp] at h2

open MonObj in
theorem no_nontrivial_p_torsion_immersion (lower_bound_on_true_count : character_range_cardinality_bound) (sigma_is_unit : valuation_subring_construction_neron_group_law_main_theorems) (symmetric_complement_splitting : matrix_equivalence) (lan : parametrized_height_bounds)
    (red : extension_data_valuation_ring_integral_closure) {p : ℕ} [Fact p.Prime] [CharP k p] (B : geometrically_integral_proper_over_spec k) {R : Type}
    [CommRing R] [Algebra k R] (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] integral_span k)
    (hj : IsImmersion j.left) (h_nonneg_3 : j ^ p = 1) (hf : special_alg_hom_property f) : False := by
  obtain ⟨hfin, hrange, hint⟩ := hf
  obtain ⟨y₀, hy₀⟩ := (AlgHom.mem_range f).1 hrange
  obtain ⟨t, ht⟩ := hfin.out
  set s : Set (integral_span k) := f '' (t : Set R) with h_s_def
  have hs : s.Finite := t.finite_toSet.image f
  have hfix : ∀ ψ : integral_span k →ₐ[k] integral_span k, (∀ x ∈ s, ψ x = x) → ψ.comp f = f :=
    fun ψ hψ => AlgHom.ext_of_adjoin_eq_top ht fun x hx => by
      simp only [AlgHom.comp_apply]
      exact hψ _ ⟨x, hx, rfl⟩
  set P : spec k (integral_span k) ⟶ B.toOver := spec_map_of_ring_hom_galois_stabilizer_spec f ≫ j with h_p_def_2
  have h_agreement : ∀ ψ : integral_span k →ₐ[k] integral_span k, (∀ x ∈ s, ψ x = x) → spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ P = P :=
    fun ψ hψ => by rw [h_p_def_2, ← Category.assoc, spec_preserves_composition, hfix ψ hψ]
  have hPp : P ^ p = 1 := by rw [h_p_def_2, ← MonObj.comp_pow, h_nonneg_3, MonObj.comp_one]
  obtain ⟨r, hr⟩ := lower_bound_on_true_count k p s hs
  obtain ⟨m, a, O, φ, hm, ha, hφ⟩ := sigma_is_unit k s (r + 1) hs
  obtain ⟨Q, hQ⟩ := lan k (integral_span k) B m P hm
  have h_martingale_sym : ∀ c : spec k (integral_span k) ⟶ B.toOver, iterated_frobenius k _ m ≫ c = c →
      ∀ σ : galois_group_fixing_set s, spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : integral_span k →ₐ[k] integral_span k) ≫ c = c := fun c hc σ =>
    frobenius_fixed_point_implies_trivial_action symmetric_complement_splitting hm c hc _ fun x hx => galois_fixed_on_algebraic_elements σ (Or.inr hx)
  have h_fixed_on_s : ∀ ψ : integral_span k →ₐ[k] integral_span k, (∀ x ∈ s, ψ x = x) →
      iterated_frobenius k _ m ≫ ((spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ Q) / Q) = (spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ Q) / Q := fun ψ hψ => by
    rw [GrpObj.comp_div, frobenius_commutes_with_morphism, hQ, MonObj.comp_mul, h_agreement ψ hψ, mul_div_mul_left_eq_div]
  have hQp : iterated_frobenius k _ m ≫ Q ^ p = Q ^ p := by
    rw [MonObj.comp_pow, hQ, _root_.mul_pow, hPp, _root_.one_mul]
  have hgs : ∀ σ : galois_group_fixing_set s, ∀ x ∈ s, (σ.1 : integral_span k →ₐ[k] integral_span k) x = x :=
    fun σ x hx => galois_fixed_on_algebraic_elements σ (Or.inl (Set.mem_insert_of_mem _ hx))
  let χ : galois_group_fixing_set s →* (spec k (integral_span k) ⟶ B.toOver) :=
    { toFun := fun σ => (spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : integral_span k →ₐ[k] integral_span k) ≫ Q) / Q
      map_one' := by
        have e : ((1 : galois_group_fixing_set s).1 : integral_span k →ₐ[k] integral_span k) = AlgHom.id k _ :=
          AlgHom.ext fun _ => rfl
        simp only [e, spec_map_id, Category.id_comp, div_self']
      map_mul' := fun σ τ => by
        have e : ((σ * τ).1 : integral_span k →ₐ[k] integral_span k) =
            (σ.1 : integral_span k →ₐ[k] integral_span k).comp (τ.1 : integral_span k →ₐ[k] integral_span k) :=
          AlgHom.ext fun _ => rfl
        have hτ := h_martingale_sym _ (h_fixed_on_s _ (hgs τ)) σ
        rw [e, ← spec_preserves_composition, Category.assoc]
        conv_lhs => rw [← div_mul_cancel (spec_map_of_ring_hom_galois_stabilizer_spec (τ.1 : integral_span k →ₐ[k] integral_span k) ≫ Q) Q]
        rw [MonObj.comp_mul, hτ, _root_.mul_div_assoc, _root_.mul_comm] }
  have hχ : ∀ σ, χ σ = (spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : integral_span k →ₐ[k] integral_span k) ≫ Q) / Q := fun _ => rfl
  have point_separation : ∀ σ, χ σ ^ p = 1 := fun σ => by
    rw [hχ, div_pow, ← MonObj.comp_pow, h_martingale_sym _ hQp σ, div_self']
  have h_product_bound_8 : ramification_character_condition χ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s', hs', hQs⟩ := symmetric_complement_splitting k (integral_span k) B.toOver Q inferInstance
      refine ⟨s', hs', fun σ hσ => ?_⟩
      rw [hχ, (hQs _ (AlgHom.id k _)).2 (fun x hx => hσ x hx), spec_map_id, Category.id_comp,
        div_self']
    · intro σ O' h_comap_bound hc
      obtain ⟨N, hN1, hN2⟩ := red k (integral_span k) B O' h_comap_bound
      have hmem : χ σ ∈ N := by
        have := hN1 (σ.1 : integral_span k →ₐ[k] integral_span k) (AlgHom.id k _) Q hc
        rwa [spec_map_id, Category.id_comp] at this
      exact (hN2 m (χ σ) hm (h_fixed_on_s _ (hgs σ))).1 hmem
  have hr_applied_2 := hr _ χ point_separation h_product_bound_8
  have h_val_iff_mem : ∀ i, ∀ y, IsAlgebraic k y → y ∈ O i := fun i y hy =>
    (hφ i).2.1 y (algebraic_element_in_algebraic_closure_spectrum_map_and_frobenius_properties hy)
  have hφc : ∀ i, ∀ x, IsAlgebraic k x → φ i x = x ^ (Fintype.card k ^ m) := fun i x hx =>
    alg_aut_power_on_valuation_subring (h_val_iff_mem i) (φ i) _ (hφ i).2.2.2.2 hx
  have tau_choice : ∀ i, (φ 0)⁻¹ * φ i ∈ galois_group_fixing_set s := fun i => by
    rw [galois_group_fixing_set, mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    rcases hy with hy | hy
    · rw [(hφ i).2.2.2.1 y hy, (hφ 0).2.2.2.1 y hy]
    · rw [hφc i y hy, hφc 0 y hy]
  have hg : ∀ i, ∃ g : R →ₐ[k] integral_span k,
      spec_map_of_ring_hom_galois_stabilizer_spec g ≫ j = (spec_map_of_ring_hom_galois_stabilizer_spec (φ i : integral_span k →ₐ[k] integral_span k) ≫ Q) / Q ∧
        ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ (O i).nonunits := fun i => by
    obtain ⟨N, hN1, hN2⟩ := red k (integral_span k) B (O i) fun c => h_val_iff_mem i _ (isAlgebraic_algebraMap c)
    have h_fixes_3 : ∀ x ∈ s, (φ i : integral_span k →ₐ[k] integral_span k) x = x := fun x hx =>
      (hφ i).2.2.2.1 x (Set.mem_insert_of_mem _ hx)
    have e : ⇑(frobeniusAlgHom k (integral_span k) ^ m) = (· ^ (Fintype.card k ^ m)) :=
      funext (frobenius_pow_eq_card_pow m)
    have hcong : congruent_mod_lattice_matrix_quadratic_forms_2 (O i) (φ i : integral_span k →ₐ[k] integral_span k)
        ((frobeniusAlgHom k (integral_span k) ^ m : integral_span k →ₐ[k] integral_span k)) := by
      rw [AlgEquiv.coe_toAlgHom, e]
      exact (hφ i).2.2.2.2
    have h1 := hN1 _ _ Q hcong
    change (spec_map_of_ring_hom_galois_stabilizer_spec _ ≫ Q) / (iterated_frobenius k _ m ≫ Q) ∈ N at h1
    rw [hQ] at h1
    have h2 : (spec_map_of_ring_hom_galois_stabilizer_spec f ≫ j) / ((spec_map_of_ring_hom_galois_stabilizer_spec (φ i : integral_span k →ₐ[k] integral_span k) ≫ Q) / Q) ∈ N := by
      have e2 : ∀ x : spec k (integral_span k) ⟶ B.toOver, P / (x / Q) = (x / (P * Q))⁻¹ := fun x => by
        rw [_root_.inv_div, _root_.div_div_eq_mul_div]
      rw [← h_p_def_2, e2]
      exact inv_mem h1
    exact (hN2 m _ hm (h_fixed_on_s _ h_fixes_3)).2 R j f hj (fun y => (hφ i).2.1 _ (hint y)) h2
  choose g h_gj_eq_zero coeff_eval_eq using hg
  have hga : ∀ i, g i y₀ = a i := fun i => by
    have h1 := (coeff_eval_eq i y₀).2
    rw [hy₀] at h1
    have h3 : g i y₀ - a i ∈ (O i).nonunits := by
      have := sub_mem (hφ i).2.2.1 h1
      rwa [sub_sub_sub_cancel_left] at this
    have halg : IsAlgebraic k (g i y₀ - a i) := mem_algebraicClosure_iff.1
      (sub_mem (mem_algebraicClosure_iff.2 (coeff_eval_eq i y₀).1) (mem_algebraicClosure_iff.2 (hφ i).1))
    exact sub_eq_zero.1 (valuation_subring_nonunit_is_zero (h_val_iff_mem i) halg h3)
  let τ : Fin (r + 1) → galois_group_fixing_set s := fun i => ⟨_, tau_choice i⟩
  have hnot : ¬ Function.Injective (χ ∘ τ) := fun hinj => by
    have h1 := hinj.encard_range
    have h2 : (Set.range (χ ∘ τ)).encard ≤ (Set.range χ).encard :=
      Set.encard_le_encard (Set.range_comp_subset_range τ χ)
    rw [h1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    have h3 := h2.trans hr_applied_2
    norm_cast at h3
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, i', hii, kernel_nonzero⟩ := hnot
  have hc : ∀ l, spec_map_of_ring_hom_galois_stabilizer_spec (φ l : integral_span k →ₐ[k] integral_span k) ≫ Q =
      spec_map_of_ring_hom_galois_stabilizer_spec (φ 0 : integral_span k →ₐ[k] integral_span k) ≫ (χ (τ l) * Q) := fun l => by
    have e : (φ l : integral_span k →ₐ[k] integral_span k) =
        (φ 0 : integral_span k →ₐ[k] integral_span k).comp ((τ l).1 : integral_span k →ₐ[k] integral_span k) :=
      AlgHom.ext fun x => by simp [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [hχ, _root_.div_mul_cancel, e, ← spec_preserves_composition, Category.assoc]
  have hcc : spec_map_of_ring_hom_galois_stabilizer_spec (g i) ≫ j = spec_map_of_ring_hom_galois_stabilizer_spec (g i') ≫ j := by
    rw [h_gj_eq_zero, h_gj_eq_zero, hc i, hc i']
    simp only [Function.comp_apply] at hii
    rw [hii]
  have := hj
  have hl := congrArg (fun h => h.left) hcc
  simp only [Over.comp_left] at hl
  have hgg := spec_injective_dual_space_heights ((cancel_mono j.left).1 hl)
  exact kernel_nonzero (ha (by rw [← hga i, ← hga i', hgg]))

end finite_field_all_frobenius_powers

theorem main_implication_from_hypotheses : main_implication_f_neron_group_law_main_theorems := by
  intro lower_bound_on_true_count sigma_is_unit h_lower_bound_10 symmetric_complement_splitting lan red k _ _ p _ _ B
  rcases h_lower_bound_10 k (.mk B.toOver) p ⟨inferInstance, inferInstance⟩ with
    h | ⟨R, _, _, j, f, hj, h_nonneg_3, hf⟩
  · exact h
  · exact (finite_field_all_frobenius_powers.no_nontrivial_p_torsion_immersion lower_bound_on_true_count sigma_is_unit symmetric_complement_splitting lan red B j f hj h_nonneg_3 hf).elim

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
