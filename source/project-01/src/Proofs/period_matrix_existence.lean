import Proofs.abelian_variety_heights_2
import Proofs.torus_lattice_existence
import Proofs.prime_avoidance_descend
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Matrix theta_abelian_variety_heights.P.spec_lattice_torus in
open lattice_reindexing_linear_maps.finite_cover_structure (low_rank_decomposition_circuit_complexity_encoding_3 conjugate_clm) in
theorem theta_abelian_variety_heights.P.preliminaries_imply_period_matrix_exists (main_result_3_2 : theta_abelian_variety_heights.good_height_property) (polarization_existence_assertion : theta_abelian_variety_heights.polarization_existence_theta_abelian_variety_heights) : theta_abelian_variety_heights.period_matrix_exists := by
  intro K _ A m c e
  obtain ⟨y, hy⟩ := (main_result_3_2 K A m c).1
  obtain ⟨Ω₀, j₀, t₀⟩ := lattice_reindexing_linear_maps.finite_cover_structure.existence_of_frame_galois_lattice_torsion (g := A.dim) (to_algebra_object A) e rfl
  obtain ⟨U, t, u, N₀, x, -⟩ := t₀.exp
  let mem : low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e → Fin m → Prop := fun P j => ⊤ ≤ P.additive_spec_hom_left_component ⁻¹ᵁ c.U j
  let val : low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e → Fin m → Fin m → ℂ := fun P j i => axiom_bundle.ev P.additive_spec_hom_left_component (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => val_compatibility P.additive_spec_hom_left_component c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (axiom_bundle.ev P.additive_spec_hom_left_component (c.U j)) (c.self j)).trans (ev_field_point_unit P.additive_spec_hom_left_component _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => pair_eval_alg_hom P.additive_spec_hom_left_component p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨Ω, N, n, j, Λ, H, ϑ, sg, dt, n0, hj, nat_index_eq, pair_two_eq_add, hΛ, lt, pr, fin_measurable, t1, t2, bound_on_bind_one_pow_height_bound_parameters, symplectic_action_implies_matrix_en⟩ :=
    tor polarization_existence_assertion u (axiom_bundle.tangent_space_surjectivity_main_result K (to_algebra_object A) U t _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.c_prime_is_valid (c.U j) (c.s j i)
  let ι : main_structure_unitary_approximation_setup A →+ low_rank_decomposition_circuit_complexity_encoding_3 (to_algebra_object A) e := axiom_bundle.valuation_ring_structure.map (to_algebra_object A) e rfl
  obtain ⟨G, hG⟩ := opaque_five_hypothesis_claim u N ι
  refine ⟨y, Ω, j, Λ, G, hy, ⟨rfl, sg, ⟨nat_index_eq, n, n0, pair_two_eq_add⟩, U, t, u, N, x, dt, hj⟩, ⟨fun a => ?_, fun a P => ?_⟩,
    ⟨lt, pr, fun a => ?_, ⟨fun z => ?_, fun a h => ?_⟩, fun z n n0 h => ?_⟩, H, ϑ, fin_measurable, t1, t2, fun z P h => ?_, bound_on_bind_one_pow_height_bound_parameters, fun z κ η h => ?_⟩
  · rw [hΛ, hj]
  · rw [hG, hj]
  · obtain ⟨w, hw⟩ := x.surj (ι a)
    obtain ⟨z, rfl⟩ := posdef_matrix_surjectivity dt w
    exact ⟨z, (hG z a).2 hw⟩
  · rw [hG, hΛ, map_zero]
  · rw [hG, mulVec_zero, map_zero] at h
    exact axiom_bundle.map_injective_for_fields (to_algebra_object A) e rfl (h.symm.trans (map_zero ι).symm)
  · obtain ⟨P, hP⟩ := reduction_map_lift_addMonoidHom (u (N *ᵥ z)) fun σ k => lattice_reindexing_linear_maps.finite_cover_structure.ring_aut_trivial_on_gen k (finite_order_from_nonscalar_kernel u N n0 ((hΛ _).1 h))
    exact ⟨P, (hG z P).2 hP.symm⟩
  · obtain ⟨i, p, q⟩ := hy P
    obtain ⟨p1, p2⟩ := eval_map_iff_aeval (to_algebra_object A) e rfl P (U := c.U i) p
    have h5 := symplectic_action_implies_matrix_en z i
    rw [(hG z P).1 h] at h5
    obtain ⟨κ, -, r⟩ := h5 p1
    refine ⟨κ, r.trans (congrArg (κ • ·) (funext fun l => ?_))⟩
    exact (p2 (c.s i l)).trans (congrArg e (congrFun q l).symm)
  · obtain ⟨i, p⟩ := h0 (u (N *ᵥ z))
    obtain ⟨a, ha, r⟩ := symplectic_action_implies_matrix_en z i p
    obtain ⟨P, hP⟩ := reduction_map_lift_addMonoidHom (u (N *ᵥ z)) fun σ k => by
      have q : mem (conjugate_clm (to_algebra_object A) (fun z _ => k z) (u (N *ᵥ z))) i ∧ ∀ s, axiom_bundle.ev (conjugate_clm (to_algebra_object A) (fun z _ => k z) (u (N *ᵥ z))).additive_spec_hom_left_component (c.U i) s =
          (σ : ℂ →+* ℂ) (axiom_bundle.ev (u (N *ᵥ z)).additive_spec_hom_left_component (c.U i) s) := eval_map_iff_aeval (to_algebra_object A) (σ : ℂ →+* ℂ) _ (u (N *ᵥ z)) (U := c.U i) p
      exact h4 _ _ i q.1 p fun l => (q.2 (c.s i l)).trans (holds_operator_norm_indicator_properties e (σ : ℂ →+* ℂ) k ha (h1 _ i p) (r.symm.trans h) l)
    exact ⟨P, (hG z P).2 hP.symm⟩
