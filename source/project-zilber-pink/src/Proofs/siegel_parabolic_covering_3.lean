import Proofs.siegel_parabolic_covering

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem dimension_invariance_under_equal_closure {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.ring_like_structure_on_relation X 𝓕 = F.ring_like_structure_on_relation X 𝓕') (is_toric_image_set : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ (F.least_witness_exists X 𝓕 is_toric_image_set → F.least_witness_exists X 𝓕' is_toric_image_set) ∧ (F.finite_witness_set X 𝓕 is_toric_image_set → F.finite_witness_set X 𝓕' is_toric_image_set) := by
  have a : F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 = F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕' := by unfold F.is_irreducible_component_irreducible_component_dimension_3; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.irreducible_chain_indices; rw [a]
  refine ⟨b, ?_, ?_⟩
  · unfold F.least_witness_exists; rw [a]; exact id
  · unfold F.finite_witness_set F.is_maximal_irreducible_in F.codimension_irreducible_component_dimension_3; rw [a, b]; exact id

theorem preimage_closure_membership (H : derivation_basis_structure) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {γ : multiplicative_submultiplicative (g + r)} (p : fixes_low_vectors γ) {W} (h : F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) W) :
    F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) {T ∈ extended_siegel_domain g r | multiplicative_action_instance γ.1 T ∈ W} := by
  obtain ⟨e, e0, monomial_to_poly⟩ := graded_alg_hom_iterated.mono
  obtain ⟨π, ζ, -, -, k⟩ := monomial_to_poly γ p
  refine separation_pullback_along_map (fun T t => H.action_preserves_parabolic p t) (fun x => ζ (x.1, (π x.1).symm x.2)) (fun x => (x.1, (π x.1).symm x.2))
    (fun T t => ?_) h
  obtain ⟨s, s1, s2⟩ := k T t
  refine ⟨s, fun z => pow_ne_zero e (H.det_nonzero_one_point p t) (by rw [← s1, z, zero_pow (by omega)]), funext fun x => ?_⟩
  simpa [mul_assoc] using s2 (x.1, (π x.1).symm x.2)

theorem scaled_preimage_closure_membership (H : derivation_basis_structure) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (hM : 0 < M) {N : ℕ} (dvd_map : N ∣ M) {γ : multiplicative_submultiplicative (g + r)} (p : fixes_low_vectors γ)
    {W} (h : F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization (co M)) W) :
    F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.theta_specialization fun T => co M (scaled_matrix (N : ℚ)⁻¹ T)) {T ∈ extended_siegel_domain g r | scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) ∈ W} := by
  obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element p
  obtain ⟨δ, e⟩ := H.existence_of_theta γ₀ (0 : is_product_function g r ℤ) (c := 0) isSymm_zero fun i j => ⟨0, by simp [nat_matrix_to_int]⟩
  obtain ⟨L, rfl⟩ := dvd_map
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hM).ne'
  have p_adic_prime_nonzero : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hM).ne'
  have inv_apply_2 : ∀ (o : optional_ordered_pair r) j, ∃ n : ℤ, fin_enum_to_poly_ring o j = n := fun o j => by
    rcases o with _ | o
    · exact ⟨0, rfl⟩
    · simp only [fin_enum_to_poly_ring, Option.elim]; split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  choose m hm using inv_apply_2
  have embed_torsion : ∀ o, (map_to_real_x ((N : ℚ)⁻¹ • nat_matrix_to_int b) *ᵥ fun j => (fin_enum_to_poly_ring o j : ℝ)) =
      fun i => ((L * (b *ᵥ m o) i : ℤ) : ℝ) / (N * L : ℕ) := fun o => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hm, map_to_real_x, nat_matrix_to_int, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  choose π ζ hπ using fun x : coefficient_sum_type g r (N * L) => transcendence_measure_surjection hM (fun i => L * (b *ᵥ m x.1) i) x.2
  have witt_trunc_lift := fun v => preserves_symmetry_siegel_parabolic_covering (H.quadratic_form_symmetry_parabolic_decomposition 1 ((N : ℚ)⁻¹ • nat_matrix_to_int b) (d.witt_trunc_lift.smul ((N : ℚ)⁻¹ * (N : ℚ)⁻¹)) v)
  have t1 : toR (1 : matrix_over g ℚ) = 1 := by simp [toR]
  have c1 := separation_pullback_along_map (a := fun T => scaled_y0 (delta_i T) (abs_ev T + map_to_real_x ((N : ℚ)⁻¹ • nat_matrix_to_int b))
    (at_5 T + real_cast_bound_at_level (coprimality_of_Z_up 1 ((N : ℚ)⁻¹ • nat_matrix_to_int b) (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ) (abs_ev T))))
    (fun T t => H.lift_zero_mem t.2 _ (((H.ad_J_is_idempotent_cubed g r).1 T t).2.1.add (witt_trunc_lift _)))
    (fun x => ζ x * weighted_trace (filter_mul_step x.1) (real_cast_bound_at_level (map_to_real_x (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) (fun x => (x.1, π x)) (fun T t => by
      obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
      rw [H.proj_left_inverse hτ v hs, H.representative_v_projection hτ v hs, H.representative_s_projection hτ v hs]
      have u := hs.add (witt_trunc_lift v)
      refine ⟨1, one_ne_zero, funext fun x => ?_⟩
      rw [one_smul, co_gaussian_formula bound_iterated (H.lift_zero_mem hτ _ u), co_gaussian_formula bound_iterated t, H.proj_left_inverse hτ v hs, H.representative_v_projection hτ v hs, H.representative_s_projection hτ v hs,
        H.proj_left_inverse hτ _ u, H.representative_v_projection hτ _ u, H.representative_s_projection hτ _ u, coprimality_of_Z_up, t1, Matrix.one_mul, real_cast_bound_at_level, Matrix.map_add _ ofReal_add,
        weighted_trace_additive_to_multiplicative, weighted_trace_additive_to_multiplicative, ← real_cast_bound_at_level, ← real_cast_bound_at_level, cayley_transform_inner_product_identity, Matrix.add_mulVec, embed_torsion]
      linear_combination (weighted_trace (filter_mul_step x.1) s * weighted_trace (filter_mul_step x.1) (real_cast_bound_at_level (map_to_real_x (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) * hπ x τ _) h
  convert teichmuller_downward (σ := scaled_matrix (N : ℚ)⁻¹) (fun T t => (H.scaling_preserves_structure_properties _ t).1) (preimage_closure_membership H graded_alg_hom_iterated e.h_fixes_low_vectors c1) using 1
  refine Set.ext fun T => and_congr_right fun t => ?_
  have a1 := (H.scaling_preserves_structure_properties (N : ℚ)⁻¹ t).1
  simp only [Set.mem_ofPred_eq, a1, H.action_preserves_parabolic e.h_fixes_low_vectors a1, true_and]
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  have z : ∀ v : is_product_function g r ℝ, real_cast_bound_at_level (coprimality_of_Z_up (omega_is_good γ₀.1) (nat_matrix_to_int 0) 0 v) = 0 ∧ map_to_real_x (nat_matrix_to_int (0 : is_product_function g r ℤ)) = 0 := fun v => by
    simp [coprimality_of_Z_up, make_tuple, map_to_real_x, nat_matrix_to_int, real_cast_bound_at_level]
  have a2 := poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ
  rw [H.scaling_compatibility_with_construction _ d hτ v hs, scaling_action_triple_compatibility, H.action_preserves_structure hτ _ (hs.smul _) e, (z _).1, (z v).2, add_zero, add_zero,
    H.proj_left_inverse a2 _ (hs.smul _), H.representative_v_projection a2 _ (hs.smul _), H.representative_s_projection a2 _ (hs.smul _), coprimality_of_Z_up, coprimality_of_Z_up, t1, Matrix.one_mul]

theorem up_image_equals_image_set (H : derivation_basis_structure) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {σ : triplet_structure (g + r) → triplet_structure (g + r)} {D} (m : ∀ T ∈ D, σ T ∈ extended_siegel_domain g r) :
    up (extended_siegel_domain g r) (co M) σ D = jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (σ '' D) := by
  ext T; constructor
  · rintro ⟨t, p, hp, e⟩
    obtain ⟨γ, a, b⟩ := graded_alg_hom_iterated.sep _ (m p hp) T t e
    exact ⟨γ, a, _, ⟨p, hp, rfl⟩, b⟩
  · rintro ⟨γ, a, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨H.action_preserves_parabolic ((graded_alg_hom_iterated.mem γ).1 a).1 (m p hp), p, hp, ((graded_alg_hom_iterated.mem γ).1 a).2 _ (m p hp)⟩
theorem scaling_preserves_lie_structure (H : derivation_basis_structure) (transfer_integral_closure : orbit_stabilizer_axioms) (pu : rational_pullback_bounds_axioms) (t : ℚ) {𝔥 : Lie (g + r)} {T} (a : good_sequence_properties 𝔥 T) :
    ∃ witness_lie, good_sequence_properties witness_lie (scaled_matrix t T) ∧ scaled_matrix t '' shifted_set 𝔥 T = shifted_set witness_lie (scaled_matrix t T) := by
  obtain ⟨x, y, -, -, z⟩ := (pu g r r (t • 1)).1 T a.1
  obtain ⟨-, le, ad, -⟩ := (transfer_integral_closure g r).2.2 T a.1
  obtain ⟨n, e, -⟩ := z 𝔥 (ad 𝔥 a).1
  rw [(H.scaling_preserves_structure_properties t a.1).2.2.2.1, Set.image_congr fun T' (h : T' ∈ shifted_set 𝔥 T) => (H.scaling_preserves_structure_properties t h.1).2.2.2.1]
  refine ⟨_, ⟨x, n.2.1, Submodule.span_mono (Set.image_mono ?_) ((transfer_integral_closure g r).2.2 _ x).1.2.2⟩, e⟩
  rw [y]
  exact LieSubalgebra.lieSpan_mono fun A ⟨c, a', v, S, h, k⟩ => ⟨c, a', v, S, le 𝔥 a.2.2 h, k⟩
theorem domain_equiv_map_iff (H : derivation_basis_structure) (action_preserves_subspace_and_rank : axiom_equivariance) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) {γ : multiplicative_submultiplicative (g + r)} (p : fixes_low_vectors γ) {𝔥 : Lie (g + r)} {T} (a : good_sequence_properties 𝔥 T) :
    ∃ witness_lie, good_sequence_properties witness_lie (multiplicative_action_instance γ.1 T) ∧ multiplicative_action_instance γ.1 '' shifted_set 𝔥 T = shifted_set witness_lie (multiplicative_action_instance γ.1 T) := by
  obtain ⟨witness_lie, j⟩ := (action_preserves_subspace_and_rank _ _ (H.seminorm_structure_existence γ)).1 𝔥
  obtain ⟨-, x, y, -⟩ := ((galois_analytic_div g r _ ((H.double_poly_map g r).2.2.1 γ p).1).2.2.2 𝔥 witness_lie j).2.2 T a.1
  rw [show multiplicative_action_instance γ.1 = mobius_transform_matrix_quadratic_form_bounds (omega_is_good γ.1) from funext (action_via_norm _)]
  exact ⟨witness_lie, x a, y⟩

theorem main_result_siegel_parabolic_covering_2 (f_i_nonzero : height_machine_full_bundle) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (pu : rational_pullback_bounds_axioms) (tr : transfer_principle_theta_series_lie_algebra)
    (bound_iterated : germ_valuation_axioms) (go : base_data_existence_prop) (hb : measurable_bounded_measurable_bounded_integrability) (monomial_to_poly : theta_series_lie_algebra.m_property) (mu' : symmetric_sub_algebra_nonempty) (weighted_matrix_sum : transcendence_rank_stratification_properties) (al : spectral_dimension_formula) (main_bounded_result : main_conjecture_unfolded) : implication_to_theta_series_lie_algebra_2 := by
  intro z g r Γ hΓ
  have H : derivation_basis_structure := ⟨f_i_nonzero.gram_det_bounds, f_i_nonzero.diff_order_2, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩
  obtain ⟨N, triangular_action_conditions, hN⟩ := hΓ.2
  obtain ⟨M₀, p₀, h⟩ := (((go g).tower_le_prod (mu' g)).tower_le_prod (al g)).tower_le_prod (z g)
  have hM := Nat.mul_pos p₀ triangular_action_conditions
  have dvd_map : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ hM (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  have s0 : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  obtain ⟨D⟩ := mu' r ⊥ s0
  have graded_alg_hom_iterated := hb g r M c 𝒯 G
  obtain ⟨⟨hl_bound, md'⟩, -⟩ := monomial_to_poly g r M c 𝒯 G
  obtain ⟨sp, good_dim⟩ := al r ⊥ D
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have i_two_ge_one := graded_scaling_inverse (g := g) (r := r) (inv_mul_cancel₀ n)
  have inv_gamma_mul_eq_one := graded_scaling_inverse (g := g) (r := r) (mul_inv_cancel₀ n)
  have submatrix_2 := fun t T (h : T ∈ extended_siegel_domain g r) => (H.scaling_preserves_structure_properties t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), pair_well_formed g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  obtain ⟨e1, e2, final_cond⟩ := dimension_invariance_under_equal_closure (X := extended_siegel_domain g r) (𝓕 := D.theta_specialization) (𝓕' := F.theta_specialization (co M)) (funext fun W => propext (by
    have := ((weighted_matrix_sum g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((transfer_integral_closure g r).2.2 T (v_subset_x cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [extend_scalars_submodule_theta_series_lie_algebra] using h
    simpa [corner_pair] using t)) D.is_toric_image_set
  have p_lifts_to_ring : ∀ δ ∈ star_preserves_lie_bracket g r M, ∃ γ ∈ Γ, ∀ T ∈ extended_siegel_domain g r, scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : multiplicative_submultiplicative (g + r), fixes_low_vectors δ → approx_mod_integer (2 * M) (submatrix_top_left_sum_type δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ extended_siegel_domain g r, scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.h_fixes_low_vectors (k (poly_q.rel_dvd_of_dvd (dvd_map.mul_left 2) (H.top_left_block_equals_original d ▸ h))), fun T t => H.opaque_ext_implies_bound triangular_action_conditions d e t⟩
    intro δ hδ
    rcases (graded_alg_hom_iterated.gamma_component_divisibility δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((graded_alg_hom_iterated.mem δ).1 hδ).1 h
    · let m : multiplicative_submultiplicative (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (submatrix_top_left_sum_type (m * δ).1 - 1) i j = -(submatrix_top_left_sum_type δ.1 - -1) i j := by
          simp [m, submatrix_top_left_sum_type]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.bounded_mul_F (fun j => j.elim0) (fun j => j.elim0) (submatrix_2 _ T t), action_via_norm m.1,
        show omega_is_good m.1 = -1 by rw [← poly_q.ring_hom_one_matrix_quadratic_form_bounds_2, ← poly_q.norm_neg_lie_ideal_classification_and_cocycle]]
      exact ((H.choice_q_H_pi_bound _).2.2.1 _).2
  have proper_subgroup_existence : ∃ S : Set (multiplicative_submultiplicative (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ span_implies H fun T => co M (scaled_matrix (N : ℚ)⁻¹ T) := by
    obtain ⟨S, element_of_S_j, ad_scaling_real_extended⟩ := finite_transversal (g := g) (r := r) (N * N) (Nat.mul_pos triangular_action_conditions triangular_action_conditions) fixes_low_vectors
    obtain ⟨S', rp'⟩ := graded_alg_hom_iterated.fin
    have : ∀ δ : multiplicative_submultiplicative (g + r), ∃ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors δ → fixes_low_vectors γ ∧
        ∀ T ∈ extended_siegel_domain g r, scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T) = multiplicative_action_instance δ.1 (scaled_matrix (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : fixes_low_vectors δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.h_fixes_low_vectors, fun T t => H.opaque_ext_implies_bound triangular_action_conditions d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine finite_coset_selection (element_of_S_j.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := ad_scaling_real_extended γ (hΓ.1 γ m)
    have perm_cond_apply := fixes_low_vectors.mul (fixes_low_vectors.action_preserves_membership b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop triangular_action_conditions perm_cond_apply d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨fixes_low_vectors.mul (fixes_low_vectors.action_preserves_membership (hu δ' y).1) perm_cond_apply, fun T t => ?_⟩
    have t1 := H.action_preserves_parabolic (fixes_low_vectors.action_preserves_membership (hu δ' y).1) (H.action_preserves_parabolic perm_cond_apply t)
    have := (hu δ' y).2 _ t1
    rw [(H.action_inverse_id (hu δ' y).1 (H.action_preserves_parabolic perm_cond_apply t)).1, k T t] at this
    have q := ((graded_alg_hom_iterated.mem _).1 w).2 _ (submatrix_2 (N : ℚ)⁻¹ T t)
    rwa [H.bounded_mul_F p (fixes_low_vectors.action_preserves_membership y) (submatrix_2 _ T t), this, (H.action_inverse_id y (submatrix_2 _ _ t1)).2, ← H.bounded_mul_F perm_cond_apply (fixes_low_vectors.action_preserves_membership (hu δ' y).1) t] at q
  obtain ⟨e, e0, holds_quadratic_form_packing_bounds⟩ := wt H f_i_nonzero.power_existence_subgroups G.compatible_structure_canonical_family (θ := fun T => co M (scaled_matrix (N : ℚ)⁻¹ T)) fun T t x => by
    rw [co_none_eq bound_iterated (submatrix_2 _ T t), (H.scaling_preserves_structure_properties _ t).2.1]
  have s1 : ∀ S', D.is_toric_image_set S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ Y = shifted_set 𝔥 T}, S' = up (extended_siegel_domain g r) (co M) (scaled_matrix (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨witness_lie, x, y⟩ := scaling_preserves_lie_structure H transfer_integral_closure pu N a
      refine ⟨_, ⟨witness_lie, _, x, rfl⟩, ?_⟩
      rw [up_image_equals_image_set H graded_alg_hom_iterated fun T t => submatrix_2 _ T t.1, ← y, Set.image_image]
      simp only [i_two_ge_one, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨witness_lie, x, y⟩ := scaling_preserves_lie_structure H transfer_integral_closure pu (N : ℚ)⁻¹ a
      exact ⟨witness_lie, _, x, u0 _, by rw [up_image_equals_image_set H graded_alg_hom_iterated fun T t => submatrix_2 _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (f_i_nonzero.complexification_tensor_lift g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (transfer_integral_closure g r).2.1
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := hp _ (H.lift_zero_mem hτ 0 isSymm_zero)
  refine fin f_i_nonzero.height_bound_implies_2 f_i_nonzero.integral_closure_trace f_i_nonzero.valuation_bounds_3 f_i_nonzero.group_action_dim_transfer tr (a := fun γ : multiplicative_submultiplicative (g + r) => multiplicative_action_instance γ.1) (Γ := Γ) (σ := scaled_matrix (N : ℚ)⁻¹)
    (f_i_nonzero.dimension_equals_height _ _ _ _ _ md').1 (e2 (f_i_nonzero.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ D.model sp).1) (final_cond fun V h => z r ⊥ D V h trivial) md'.ne
    (submatrix_2 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩) ?_
    (fun T t => ⟨poly_q.gl_rep_one H.choice_q_H_pi_bound T, fun γ a => ⟨H.action_preserves_parabolic (hΓ.1 γ a) t, fun δ b => H.bounded_mul_F (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => scaled_preimage_closure_membership H bound_iterated graded_alg_hom_iterated hM dvd_map (hΓ.1 γ a) h)
    (proper_subgroup_existence.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, good_sequence_properties 𝔥 T ∧ Y = shifted_set 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'
  · have := good_dim 𝔭 _ p1 (u0 _)
    rw [finrank_bot, add_zero, p2, two_pow_le_ack_three, e1] at this
    rw [up_image_equals_image_set H graded_alg_hom_iterated (submatrix_2 _), ← this]
    congr 2
    exact Set.Subset.antisymm (by rintro _ ⟨T, t, rfl⟩; exact submatrix_2 _ T t) fun T t => ⟨_, submatrix_2 N T t, i_two_ge_one T⟩
  · obtain ⟨δ, x, y⟩ := graded_alg_hom_iterated.sep _ (submatrix_2 _ p a) _ (submatrix_2 _ q b) h
    obtain ⟨γ, u, w⟩ := p_lifts_to_ring δ x
    exact ⟨γ, u, by rw [← inv_gamma_mul_eq_one q, y, ← w p a, inv_gamma_mul_eq_one]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have inv_apply_2 : structure_involution_properties Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [inv_apply_2 γ a T t, h, mul_zero]⟩
    have w := pow_preserves_growth_class full_space_dense (d := 0) (linear_map_preserves_growth_class (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (scaled_matrix N))
      (fun μ _ f h => (h.scaled_matrix H N).shifted_set trivial)
      (Submodule.sum_mem _ fun μ m => (subgroup_property_doubling H G hΓ (hf μ m)).shifted_set trivial)) e
    generalize ∑ μ ∈ s, f μ = F at inv_apply_2 w
    have := teichmuller_downward (σ := scaled_matrix (N : ℚ)⁻¹) (submatrix_2 _) (zero_locus_finite_siegel_parabolic_covering bound_iterated main_bounded_result G graded_alg_hom_iterated w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := graded_alg_hom_iterated.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := p_lifts_to_ring δ x
      have one_le_y_x := y _ (submatrix_2 N T t)
      rw [i_two_ge_one] at one_le_y_x
      have := holds_quadratic_form_packing_bounds γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((graded_alg_hom_iterated.mem δ).1 x).2 _ (submatrix_2 _ T t)) _ (submatrix_2 N T t) s
        (by rw [one_le_y_x, i_two_ge_one, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← one_le_y_x, inv_gamma_mul_eq_one, inv_apply_2 γ u _ (submatrix_2 N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [submatrix_2 _ T t, inv_gamma_mul_eq_one, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := pow_preserves_growth_class nonneg_trace_set_dense (d := 0) (homogeneous_eval_preserves_growth_class nonneg_trace_set_dense (d := 0) (x := fun T => co M (scaled_matrix (N : ℚ)⁻¹ T))
      (fun x => ((co_is_approximation H bound_iterated G graded_alg_hom_iterated x).scaled_matrix H _).shifted_set (scaled_gram_matrix_nonneg_trace _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := norm_exp_lam_k H G.compatible_structure_canonical_family hΓ.1 proper_subgroup_existence nonneg_trace_set_dense (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : valid_params_probabilistic_independence_bounds (co M (scaled_matrix (N : ℚ)⁻¹ T)) (co M (scaled_matrix (N : ℚ)⁻¹ (multiplicative_action_instance γ.1 T))) := m.2 T t
      have := poly_q.aeval_homogeneous_scaling_rank_dimension_growth hP (RingHom.id ℂ) s (co M (scaled_matrix (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← holds_quadratic_form_packing_bounds γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.four_point_cayley_matrix H f_i_nonzero.quad_norm_bound G.compatible_structure_canonical_family (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨witness_lie, x, y⟩ := domain_equiv_map_iff H f_i_nonzero.equivariance_axiom galois_analytic_div (hΓ.1 γ m) a; ⟨witness_lie, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (transfer_integral_closure g r).2.2 T t.1
    obtain ⟨witness_lie, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨witness_lie, T, a, rfl⟩, by rw [(x witness_lie a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((transfer_integral_closure g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end theta_series_lie_algebra.siegel_parabolic_covering
