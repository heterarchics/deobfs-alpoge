import Proofs.flat_derivation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.galois_automorphism_lift

open IntermediateField Polynomial

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem unique_extension_of_automorphism (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) {σ : Ω → Ω} {j j' : F ≃+* F}
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c))
    (hj' : ∀ c, j' (algebraMap Ω F c) = algebraMap Ω F (σ c)) : j = j' := by
  have h := hA (AlgEquiv.ofRingEquiv (f := j.trans j'.symm) fun c => by
    rw [RingEquiv.trans_apply, hj, RingEquiv.symm_apply_eq, hj'])
  ext f
  have hf := DFunLike.congr_fun h f
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.one_apply] at hf
  exact (RingEquiv.symm_apply_eq _).mp hf

variable (F) {L : Type} [Field L] [Algebra L Ω] {t : Ω} (N : finite_intermediate_fields L t)

def lift_spec_morphism (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, valuation_basis_data F γ) (γ : Ω ≃ₐ[N.1] Ω) : F ≃+* F := (hL γ).choose

theorem lift_galois_automorphism_spec (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, valuation_basis_data F γ) (γ : Ω ≃ₐ[N.1] Ω) (c : Ω) :
    lift_spec_morphism F N hL γ (algebraMap Ω F c) = algebraMap Ω F (γ c) :=
  (hL γ).choose_spec c

def galois_action_homomorphism (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, valuation_basis_data F γ) :
    (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F) where
  toFun := lift_spec_morphism F N hL
  map_one' := unique_extension_of_automorphism hA (lift_galois_automorphism_spec F N hL 1) fun c => rfl
  map_mul' γ δ := unique_extension_of_automorphism hA (lift_galois_automorphism_spec F N hL (γ * δ)) fun c => by
    show lift_spec_morphism F N hL γ (lift_spec_morphism F N hL δ _) = _
    rw [lift_galois_automorphism_spec, lift_galois_automorphism_spec]
    rfl

variable {F N}
variable (hA : ∀ j : F ≃ₐ[Ω] F, j = 1) (hL : ∀ γ : Ω ≃ₐ[N.1] Ω, valuation_basis_data F γ)

theorem galois_action_homomorphism_mul (γ δ : Ω ≃ₐ[N.1] Ω) (y : F) :
    galois_action_homomorphism F N hA hL γ (galois_action_homomorphism F N hA hL δ y) = galois_action_homomorphism F N hA hL (γ * δ) y := by
  rw [map_mul]
  rfl

theorem galois_action_homomorphism_inv (γ : Ω ≃ₐ[N.1] Ω) (y : F) :
    galois_action_homomorphism F N hA hL γ⁻¹ (galois_action_homomorphism F N hA hL γ y) = y := by
  rw [galois_action_homomorphism_mul, inv_mul_cancel, map_one]
  rfl

theorem galois_action_finite_stabilizer [alg_closed_char_zero_with_transcendental_ext Ω F] (hB : transcendental_extension_setup L t) (hD : has_basis_decomposition) (f : F) :
    ∃ N' : finite_intermediate_fields L t, ∀ γ : Ω ≃ₐ[N.1] Ω, (∀ a ∈ N'.1, γ a = a) → galois_action_homomorphism F N hA hL γ f = f := by
  obtain ⟨s, hs⟩ := hD Ω F f
  have := hB.alg
  refine ⟨⟨adjoin L⟮t⟯ (s : Set Ω), finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩, fun γ hγ => ?_⟩
  obtain ⟨j, hj, differentiability_of_specific_matrix_map⟩ := hs γ.toRingEquiv fun c hc => hγ c (subset_adjoin _ _ hc)
  have he : galois_action_homomorphism F N hA hL γ = j := unique_extension_of_automorphism hA (σ := γ) (lift_galois_automorphism_spec F N hL γ) fun c => hj c
  rw [he, differentiability_of_specific_matrix_map]

def set_indicator_linear_map (N' : finite_intermediate_fields L t) (γ : Ω ≃ₐ[N.1] Ω) : N'.1 →ₐ[L⟮t⟯] Ω :=
  ((γ.restrictScalars L⟮t⟯ : Ω ≃ₐ[L⟮t⟯] Ω) : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val

theorem galois_orbit_finite_galois_automorphism_lift [alg_closed_char_zero_with_transcendental_ext Ω F] (hB : transcendental_extension_setup L t) (hD : has_basis_decomposition) (x : F) :
    (Set.range fun γ : Ω ≃ₐ[N.1] Ω => galois_action_homomorphism F N hA hL γ x).Finite := by
  obtain ⟨N', hN'⟩ := galois_action_finite_stabilizer hA hL hB hD x
  have := N'.2
  have key : ∀ γ δ, set_indicator_linear_map N' γ = set_indicator_linear_map N' δ →
      galois_action_homomorphism F N hA hL γ x = galois_action_homomorphism F N hA hL δ x := by
    intro γ δ h
    have h1 : ∀ a ∈ N'.1, (δ⁻¹ * γ) a = a := by
      intro a ha
      have h_sum_bound_28 : γ a = δ a := DFunLike.congr_fun h ⟨a, ha⟩
      show δ.symm (γ a) = a
      rw [h_sum_bound_28, AlgEquiv.symm_apply_apply]
    have e : γ = δ * (δ⁻¹ * γ) := (mul_inv_cancel_left δ γ).symm
    rw [e, ← galois_action_homomorphism_mul, hN' _ h1]
  let φ : (N'.1 →ₐ[L⟮t⟯] Ω) → F := fun ψ =>
    galois_action_homomorphism F N hA hL (Classical.epsilon fun γ => set_indicator_linear_map N' γ = ψ) x
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨set_indicator_linear_map N' γ, key _ _ (Classical.epsilon_spec (p := fun δ => set_indicator_linear_map N' δ = set_indicator_linear_map N' γ) ⟨γ, rfl⟩)⟩

theorem exists_transcendental_fixed_element [alg_closed_char_zero_with_transcendental_ext Ω F] (hB : transcendental_extension_setup L t) (hD : has_basis_decomposition) :
    ∃ y : F, (∀ c : Ω, y ≠ algebraMap Ω F c) ∧ ∀ γ, galois_action_homomorphism F N hA hL γ y = y := by
  obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := Ω) (F := F)
  set O := (galois_orbit_finite_galois_automorphism_lift hA hL hB hD x).toFinset with hO
  have hmem : ∀ y, y ∈ O ↔ ∃ γ, galois_action_homomorphism F N hA hL γ x = y := fun y => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  set P : F[X] := ∏ y ∈ O, (X - C y) with hP
  have h_nat_degree_bound_3 : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have bounded_integral_power_and_root : P.eval x = 0 := by
    rw [hP, eval_prod]
    refine Finset.prod_eq_zero ((hmem x).2 ⟨1, by rw [map_one]; rfl⟩) ?_
    rw [eval_sub, eval_X, eval_C, sub_self]
  have hfix : ∀ γ n, galois_action_homomorphism F N hA hL γ (P.coeff n) = P.coeff n := by
    intro γ n
    have is_unit_preserved_under_ring_map : P.map (galois_action_homomorphism F N hA hL γ).toRingHom = P := by
      rw [hP, Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_nbij' (galois_action_homomorphism F N hA hL γ) (galois_action_homomorphism F N hA hL γ⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ * δ, (galois_action_homomorphism_mul hA hL γ δ x).symm⟩
      · intro y hy
        obtain ⟨δ, rfl⟩ := (hmem y).1 hy
        exact (hmem _).2 ⟨γ⁻¹ * δ, (galois_action_homomorphism_mul hA hL γ⁻¹ δ x).symm⟩
      · intro y _
        exact galois_action_homomorphism_inv hA hL γ y
      · intro y _
        have hi := galois_action_homomorphism_inv hA hL γ⁻¹ y
        rwa [inv_inv] at hi
      · intro y _
        rfl
    have hc := congrArg (fun p : F[X] => p.coeff n) is_unit_preserved_under_ring_map
    rw [coeff_map] at hc
    exact hc
  by_cases hc : ∀ n, P.coeff n ∈ Set.range (algebraMap Ω F)
  · exfalso
    obtain ⟨Q, hQ, -, h_witness_exists_3⟩ :=
      lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap Ω F) P).2 hc) h_nat_degree_bound_3
    apply hx
    refine ⟨Q, h_witness_exists_3.ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hQ, bounded_integral_power_and_root]
  · simp only [not_forall] at hc
    obtain ⟨n, hn⟩ := hc
    exact ⟨P.coeff n, fun c h => hn ⟨c, h.symm⟩, fun γ => hfix γ n⟩

end galois_automorphism_lift

open galois_automorphism_lift in
theorem valuation_isomorphism_implication_chain : setup_skeleton_isomorphism_implies_action_condition := by
  intro orbit_separation hD L Ω F _ _ _ _ _ _ t hB N hA hL
  obtain ⟨y, hy, hfix⟩ := exists_transcendental_fixed_element hA hL hB hD
  obtain ⟨D, hD1⟩ := orbit_separation.exists_derivation_unit Ω F y hy
  exact ⟨⟨N, ⟨y, D, hD1⟩, galois_action_homomorphism F N hA hL, lift_galois_automorphism_spec F N hL, hfix, galois_action_finite_stabilizer hA hL hB hD⟩, rfl⟩

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
