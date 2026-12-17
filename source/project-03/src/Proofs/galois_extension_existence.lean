import Proofs.empty_module_25
import Proofs.modular_symbol_congruence
import Proofs.valuation_norm_equivalences

namespace matrix_quadratic_forms

open NumberField galois_stabilizer_spec in
theorem ramification_index_one_for_trivial_galois_action {K L : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] [NumberField L] [Algebra K L]
    (hKL : ∀ x : K, (algebraMap K L x : algebraic_closure_Q_galois_stabilizer_arithmetic) = x) (v : rule_entry L)
    (h : ∀ g, galois_ramification_condition (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := kz_exponential_property.nonempty_kz_exponential_property v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := galois_stabilizer_arithmetic.padic_norm_roots_of_unity.padic_norm_property_padic_norm_roots_of_unity K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, kz_exponential_property.valuation_integrality_spectral.tensor_val_log_bound E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

open ring_automorphism_lifting.K galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T vanishing_ideal_cone_geometry lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion Matrix Module NumberField bounded_height_framework.gaussian_theta_transformations discriminant_bound_number_field

theorem existence_of_bounded_extension_containing_roots_of_unity {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] (B : proper_integral_group_object_galois_stabilizer_arithmetic K) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ (L : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ (N ^ (2 * kz_exponential_property.dim B)).factorial * (finrank ℚ K * N) ∧
      (∀ z, z ^ N = 1 → z ∈ L) ∧ ∀ γ : stabilizer_of_intermediate_field K, (∀ z ∈ L, γ.1 z = z) ↔
        (∀ z, z ^ N = 1 → γ.1 z = z) ∧ ∀ P : kz_exponential_property.main_structure_unitary_approximation_setup B, N • P = 0 → γ • P = P := by
  have := NeZero.mk N₀
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot algebraic_closure_Q_galois_stabilizer_arithmetic N
  obtain ⟨K₁, _, le₁, mem, neg_log_V1_weight, spec_map_compat⟩ := root_of_unity_extension (K := K) N₀ hζ.1
  have fin := lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight B N₀
  obtain ⟨L, _, le₂, neg_log_V2_weight, h_spec_map_comp⟩ := torsion_extension_criterion
    ((DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (kz_exponential_property.main_structure_unitary_approximation_setup B)).comp (galois_stabilizer_arithmetic.project_x le₁)) fin (vanishing_ideal_cone_geometry.summand_weight _ B _ N₀).2.le
    ((lie_adjugation_intertwining.finite_set_fixed_point_via_finset fin).imp fun S k γ => k (galois_stabilizer_arithmetic.project_x le₁ γ))
  have root (z) (h : z ^ N = 1) : z ∈ L := (hζ.eq_pow_of_pow_eq_one h).elim fun i q => q.2 ▸ le₂ (pow_mem mem i)
  exact ⟨L, ‹_›, le₁.trans le₂, neg_log_V2_weight.trans (Nat.mul_le_mul_left _ neg_log_V1_weight), root, fun γ =>
    ⟨fun h => ⟨fun z q => h z (root z q), (h_spec_map_comp ⟨γ.1, fun z m => h z (le₂ m)⟩).1 h⟩,
      fun h => (h_spec_map_comp ⟨γ.1, spec_map_compat γ (h.1 ζ hζ.1)⟩).2 h.2⟩⟩

theorem galois_extension_existence_for_abelian_variety : main_existence_statement_gaussian_theta_transformations_2 := by
  intro M hM z_sub_x_ne_zero g d
  have N₀ : 4 * M ^ 2 ≠ 0 := by positivity
  refine ⟨((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2, by positivity, ?_⟩
  rintro K _ A σ Ω S rfl rfl s ⟨U, t, u, N, x, hN, ker⟩ good
  obtain ⟨e, rfl⟩ : ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩
  let B : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : schematization_data (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : symmetric_positive_definite_imaginary Ω := s
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  let j : V (Fin A.dim) →+ low_rank_decomposition_circuit_complexity_encoding_3 B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ affine_transform Ω a) := by rw [← hP]; rfl
  have principal (l) : j (energy_vector l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, matrix_column_identity_galois_lattice_torsion Ω (Sum.elim l.1 l.2)⟩)
  have tr : periodicity_data_structure B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← matrix_column_identity_galois_lattice_torsion, ← hP] at q
    exact mem_lattice_iff_exists_index.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_exists_index.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  obtain ⟨L, _, le, deg, root, fix⟩ := existence_of_bounded_extension_containing_roots_of_unity B N₀
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  let ι : L →ₐ[K] algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic, fun _ => rfl⟩
  have emb := module_property_of_basis_function s (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) hM.ne'
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (emb.2 (affine_transform Ω 0))
  choose y hy using fun c => ring_automorphism_lifting.K.fixed_point_in_subfield 1 (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)).fieldRange
    (x := bilinear_form_evaluation_matrix_quadratic_forms c * (discrete_gaussian_lattice M Ω (affine_transform Ω 0) c / discrete_gaussian_lattice M Ω (affine_transform Ω 0) c₀)) fun τ hτ => by
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ _ ⟨⟨z, le m⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := ring_aut_extends_to_group_action e hσ
      obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
      obtain ⟨phase, k⟩ := main_congruence_result_matrix_quadratic_forms (hσ := hσ) tr principal hM.ne' z_sub_x_ne_zero (hτ _ ⟨⟨ε (1 / 8), root _ (e.injective (by
        obtain ⟨k, rfl⟩ := z_sub_x_ne_zero
        rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_mul_pow,
          approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) (16 * k ^ 2) (by push_cast; ring), approximation_hypotheses_valuation_definitions.ex_zero]))⟩, (hε _).trans (by simp)⟩) fun Q o => by
        obtain ⟨Q, rfl⟩ := torsion_element_lifts_kz_exponential_property (conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl N₀ o
        exact ((is_fourier_type.module_map_composition_commutes rfl _ _ (ring_aut_fixes_composite_map hσ) Q).trans (is_fourier_type.module_map_composition_commutes (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (((fix γ).1 fun z m => e.injective ((hγ z).symm.trans (hτ _ ⟨⟨z, m⟩, rfl⟩))).2 Q
            (map_injective_for_fields B e rfl (((tree_truncation_data.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨a, ha⟩ := k 0 0 (by rw [map_zero, map_zero])
      have a₀ : a ≠ 0 := fun o => n₀ (by simpa [o] using congrFun ha c₀)
      rw [map_mul, map_div₀, phase, congrFun ha, congrFun ha]
      exact congrArg _ (mul_div_mul_left _ _ a₀)
  simp only [one_pow, pow_one] at hy
  clear y
  choose y hy using hy
  have := galois_ring_of_integers.is_galois_extension_galois_ring_of_integers K
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun δ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let δ' : stabilizer_of_intermediate_field K := ⟨δ.toRingEquiv, fun z m => δ.commutes ⟨z, m⟩⟩
    refine ⟨⟨δ z, kz_exponential_property.fixed_point_in_subfield fun γ => δ.symm_apply_eq.1 ((fix (δ'⁻¹ * galois_stabilizer_arithmetic.project_x le γ * δ')).2
      ⟨fun r q => δ.symm_apply_eq.2 (γ.2 _ (root (δ r) (by rw [← map_pow, q, map_one]))), fun Q q => ?_⟩ z z.2)⟩, rfl⟩
    rw [mul_smul, mul_smul, ((fix (galois_stabilizer_arithmetic.project_x le γ)).1 γ.2).2 _ (by rw [smul_comm, q, smul_zero]), inv_smul_smul]
  have : Normal K L := .of_algEquiv (show L ≃ₐ[K] ι.fieldRange from .ofInjectiveField ι).symm
  have := NeZero.mk (pow_ne_zero 2 hM.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot algebraic_closure_Q_galois_stabilizer_arithmetic (M ^ 2)
  refine ⟨L, _, ‹_›, _, ι, e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic), y, ⟨⟩, le_add_right (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank ℚ K L)).trans deg), rfl, ⟨discrete_gaussian_lattice M Ω (affine_transform Ω 0) c₀, funext fun c => ?_⟩,
    ⟨⟨ζ, root _ (by rw [mul_comm, pow_mul, hζ.1, one_pow])⟩, .of_map_of_injective (f := algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic) hζ
      Subtype.val_injective⟩, fun γ k q => ((fix ⟨γ.toRingEquiv, fun z m => k ⟨z, m⟩⟩).1 fun z m => q ⟨z, m⟩).2,
    fun w hw hf p _ fiber_ideal_recovery => Ideal.ramificationIdx_eq_one_iff.1 ?_⟩
  · have v := congrFun (s.gaussian_power_formula M 0) c
    simp only [ring_automorphism_lifting.K.one_point_coords, ring_automorphism_lifting.K.alg_ev_map, smul_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      show embed_real_to_complex_complex_exponential_fundamentals (0 : Fin A.dim → ℝ) = 0 from rfl] at v
    rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ n₀,
      twisted_eval_symmetric_case s.1]
    simpa [approximation_hypotheses_valuation_definitions.ex_zero] using Or.inl v
  let v : galois_stabilizer_spec.rule_entry L := ⟨p, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot p⟩
  rw [show w = v.under (𝓞 K) from IsDedekindDomain.HeightOneSpectrum.ext fiber_ideal_recovery.1] at hw hf
  have nd : ((4 * M ^ 2 : ℕ) : 𝓞 K) ∉ (v.under (𝓞 K)).asIdeal := fun c => hf
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial N₀.bot_lt le_add_self)) c)
  refine ramification_index_one_for_trivial_galois_action (fun _ => rfl) v fun γ ⟨F, h⟩ => (fix γ).2
    ⟨fun z => euclidean_plane.frobenius_fixed_point_root_unity ⟨F.p, F.e, F.above⟩ (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) h, fun Q => ?_⟩
  exact good _ hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
    ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ _ Q nd

end matrix_quadratic_forms
