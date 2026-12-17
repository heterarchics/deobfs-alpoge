import Proofs.subalgebra_rational_maps
import Proofs.bounded_geometry_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
open Matrix NormedSpace matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.galois_descent_framework.adjoint_action_invariant_subspace Module
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element irreducibility_and_nonzero height_growth_structure Pair theta_functoriality root_system_parameters)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound quaternion_structure)
open matrix_determinant_diophantine_approximation.A
open affine_map_intertwining (proj_second_component mem_proj_second_iff rank_decomposition_formula_affine_map_intertwining height_inv_real_le_two iterated_power_tower_bounded_height_finiteness exp_pair_in_subalgebra eval_pair_in_subalgebra)

variable {D₀ : data_bundle_almost_complex_lattice_automorphic} {m₀ : ℕ} (ρ₀ : Fin D₀.n → sq_matrix m₀ ℚ) (h_iso_2 a₀ : sq_matrix m₀ ℚ) (z₀ : sq_matrix m₀ ℝ) (y₀ : vec_2 D₀.n ℝ) (t₀ : Fin 2 → sq_matrix D₀.n ℚ)
  (e₀ : Fin 2 → sq_matrix m₀ ℚ)
def rank_bound_condition_rank_bound_group_action (η : ℝ) : Prop := ∀ D ι X t m ρ ψ a z e q, theta_functoriality D₀ D ι X X → root_system_parameters D ι t₀ t → lie_algebra_data (m := m) ρ ψ a z (integrality_conditions_main ι y₀) t e X q →
  germ_data_structure ρ ψ a z ι ρ₀ h_iso_2 a₀ z₀ e₀ e X → ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x,
    (∀ i, matrix_determinant_diophantine_approximation.admissible_automorphism D B (α i) ∧ l i * α i = α i * t i ∧ structure_morphism_data ρ ψ a (over_morphism_component_properties (α i)) (e i) (e' i)) →
      matrix_determinant_diophantine_approximation.contraction_condition_matrix_determinant_diophantine_approximation D (integrality_conditions_main ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem existence_of_positive_eta : rank_bound_under_embedding = ∀ D₀ m₀ ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀, quaternion_structure (D := D₀) (m := m₀) ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, rank_bound_condition_rank_bound_group_action ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀ η := rfl
theorem eta_inverse_satisfies_rank_bound (pos : antitone_cone_extension) {F : ℕ → ℕ} (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure F) (eta : fast_growing_bounds_algebraic.growth_bounds_and_global_properties.rank_bound_property F) {R : ℕ} (b : fast_growing_bounds_algebraic.growth_param_conditions R) (sl : fast_growing_bounds_algebraic.growth_bounds_and_global_properties.bounded_by_s_class R D₀) (right_mul_end : m₀ ≤ R)
    (ay : fast_growing_bounds_algebraic.coordinate_integrality ℝ R y₀) (al : fast_growing_bounds_algebraic.coordinate_integrality ℝ R (fun i => over_morphism_component_properties (ρ₀ i), over_morphism_component_properties h_iso_2, over_morphism_component_properties a₀, fun i => over_morphism_component_properties (t₀ i), fun i => over_morphism_component_properties (e₀ i)))
    (d : quaternion_structure ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀) : 0 < F R ∧ rank_bound_condition_rank_bound_group_action ρ₀ h_iso_2 a₀ z₀ y₀ t₀ e₀ (F R : ℝ)⁻¹ := by
  have ackermann_13 : 0 < F R := ((ack_pos 6 _).trans_eq (Function.iterate_succ_apply' (ack 6) 8 R).symm).trans_le (to_onnf_abbrev.le R)
  obtain ⟨p, mp, p0, pp, hη⟩ := eta D₀ m₀ ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀ R b sl right_mul_end ay al d
  have solve_linear_system : (0 : ℝ) < F R := Nat.cast_pos.2 ackermann_13
  simp only [← le_inv_mul_iff₀ solve_linear_system] at hη
  have eta_pos := inv_pos.2 solve_linear_system
  refine ⟨ackermann_13, ?_⟩
  generalize (F R : ℝ)⁻¹ = η at hη eta_pos
  clear eta to_onnf_abbrev b sl ay al
  rintro D ι X t m ρ ψ a z e q quarter_min ex r ⟨κ, span_of_algebra_map_image, -⟩ B T α l e' x hα ⟨-, -, h, mul_height_exp_bound_algebraic_dependence_transfer_3, trace_norm_lt_one_implies_x_small⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => central_elements_commute_with_subalgebra (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (span_of_algebra_map_image b).1
  have on : ∀ x, Commute (over_morphism_component_properties a₀) x → ∃ y, (x, y) ∈ fast_growing_structure κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (fast_growing_structure κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, basis_elements_in_adjoin_pair κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (centralizer_in_adjoin q₀ k₀ d.eventually_bounded_equiv c.symm)
    exact ⟨_, u⟩
  have gamma_bound_to_self_bound : ∀ c ∈ Algebra.adjoin ℝ {over_morphism_component_properties a₀}, ∃ c' ∈ Algebra.adjoin ℝ {over_morphism_component_properties a}, (c, c') ∈ fast_growing_structure κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (affine_map_intertwining.ofR_adjoin_mem ((span_of_algebra_map_image ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), eval_pair_in_subalgebra (basis_elements_in_adjoin_pair κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (over_morphism_component_properties (e₀ i), over_morphism_component_properties (e i)) ∈ fast_growing_structure κ := fun i => by
    obtain ⟨w, u⟩ := on _ (idempotent_commutes_with_a q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := rational_map_factorization_through_basis u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (span_of_algebra_map_image b).2.2.2.1 i this ▸ basis_elements_in_adjoin_pair κ b
  have term_dnkaor : ∀ u, (linear_map_from_basis ρ₀ u, linear_map_from_basis ρ (map_to_real_x ι *ᵥ u)) ∈ fast_growing_structure κ := fun u => by
    rw [show linear_map_from_basis ρ (map_to_real_x ι *ᵥ u) = _ from affine_map_intertwining.equivariant_mul_vec_expand ρ (map_to_real_x ι) u, linear_map_from_basis, prod_mk_sum]
    exact sum_mem fun j _ => (fast_growing_structure κ).smul_mem (x := (_, _)) (by
      have := basis_elements_in_adjoin_pair κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(span_of_algebra_map_image _).2.2.1 j rfl, representation_map_on_linear_combination] at this) _
  obtain ⟨p', h_self_bound, gp⟩ := gamma_bound_to_self_bound p mp
  have h_idempotent_5 : p' * p' = p' := sub_eq_zero.1 (first_component_zero_implies_second_zero (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, def_height_bounds_and_constructions_5, hY, P0⟩ : ∃ ε Y, matrix_mv_polynomial_entries D ε ∧ Y ∈ Algebra.adjoin ℝ {over_morphism_component_properties a} ∧ (∀ u, linear_map_from_basis ρ (ε *ᵥ u) = Y * linear_map_from_basis ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := decomposition_of_identity D
    obtain ⟨-, -, -, ht⟩ := affine_map_intertwining.hat (R := ℝ) q₁
    choose Y def_height_bounds_and_constructions_5 hY using fun j => ht (ε j) (E.centralizer_idempotent_matrix_embedding.mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := affine_map_intertwining.dual_annihilator_of_submodule q₁ r.pair.2.2 r.eventually_bounded_equiv r.cut.1.1
    obtain rfl : p' = 0 := affine_map_intertwining.equivariant_cancellation hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (affine_map_intertwining.adjoin_sq_subset_adjoin (def_height_bounds_and_constructions_5 j)) (hY j), zero_mul]
    refine p0 (smul_zero_is_zero fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := rational_map_factorization_through_basis gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ pair_action_identity q₀.cm.2.2.2.1 (affine_map_intertwining.map_adjoin_mem_rational φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := finite_selection_bound quarter_min pm
  have action_end := mul_mem h_self_bound def_height_bounds_and_constructions_5
  let 𝓡 := isomorphism_data_affine_map_intertwining κ (p' * Y) fun w u => (commute_with_adjoin_element (gc u).2.symm action_end).symm
  have le : ∀ {w}, w ∈ fast_growing_structure κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← commute_with_adjoin_element (commute_with_adjoin_element rfl h_self_bound).symm def_height_bounds_and_constructions_5, ← mul_assoc, h_idempotent_5]⟩
  have r2 : ∀ x, (linear_map_from_basis ρ₀ (s *ᵥ x), linear_map_from_basis ρ x) ∈ 𝓡 := fun x => ⟨_, term_dnkaor _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.embed_to_r_vector]⟩
  have all := lift_equiv (D := D) (P := fun g => ∃ g₀ ∈ height_growth_structure D₀, ∃ A₀ A, Lift ρ₀ h_iso_2 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * map_to_real_x ι)) = 1 - s * (ε * map_to_real_x ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, one_mem_central_idempotent_decomposition, 1, 1, lift_one_eq_one, lift_one_eq_one, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ => ⟨_, subgroup_closed_under_mul (exp_ad_mem _) m₀, _, _, lift_mul_reflection_lift_homomorphism (lift_of_exponential q₀ (s *ᵥ x)) u₀, lift_mul_reflection_lift_homomorphism (lift_of_exponential q₁ x) u,
      mul_mem (exp_pair_in_subalgebra (S := iterated_power_tower_bounded_height_finiteness s) (ad_conjugation_by_s pm S x)) (show (g₀, g) ∈ iterated_power_tower_bounded_height_finiteness s from a1), by
      have := exp_pair_in_subalgebra (S := iterated_power_tower_bounded_height_finiteness (1 - s * (ε * map_to_real_x ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, ad_s_g_w_right_identity S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (exp_pair_in_subalgebra (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem a_le_t_minus_invR_times_J_with_Q (exp_pair_in_subalgebra (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := every_group_element_has_lift q₁ h mul_height_exp_bound_algebraic_dependence_transfer_3
  have entropy_bound_m := fun i => subgroup_closed_under_mul (subgroup_closed_under_inv mul_height_exp_bound_algebraic_dependence_transfer_3) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 a_le_t_minus_invR_times_J_with_Q using fun i => all _ (entropy_bound_m i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {ω} {t : sq_matrix D.n ℚ}, is_idempotent_adjoint_compatible D ω → (∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω) → over_morphism_component_properties t * ω = ω * over_morphism_component_properties t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {over_morphism_component_properties _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm rat_matrix_to_real_matrix) (D_in_span_of_generators c) _ rfl
    rw [integrality_transfer_through_injective_map S.embed_to_r_vector S.property_embedding_monotone_in_R (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((rat_det_mul (t i) ι).symm.trans ((congrArg map_to_real_x (ex i).1).trans (rat_det_mul ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (rapid_growth_sequence (entropy_bound_m i)).1 (rapid_growth_sequence (m₀ i)).2]
    refine approximation_by_root_set pm S d.cut.exists_decomposition.2.2.2 r.cut.2.1 eta_pos.le (fun v => ?_) v
    rw [← metric_invariant_under_group_action mul_height_exp_bound_algebraic_dependence_transfer_3, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show over_morphism_component_properties (l i) * over_morphism_component_properties (α i) = over_morphism_component_properties (α i) * over_morphism_component_properties (t i) from
      (map_mul rat_matrix_to_real_matrix _ _).symm.trans ((congrArg rat_matrix_to_real_matrix (hα i).2.1).trans (map_mul rat_matrix_to_real_matrix _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (implies_central_idempotent_decomposition mul_height_exp_bound_algebraic_dependence_transfer_3).1.1]
    simpa only [← mul_assoc, (rapid_growth_sequence mul_height_exp_bound_algebraic_dependence_transfer_3).1, one_mul, mul_assoc _ (over_morphism_component_properties (α i)), (rapid_growth_sequence (hα i).1.2.1).1, mul_one] using trace_norm_lt_one_implies_x_small i v⟩
  clear hη trace_norm_lt_one_implies_x_small all ex quarter_min span_of_algebra_map_image
  have c_i_in_E := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (idempotent_commutes_with_a q₀ i)).mul_left (height_inv_inv_le q₀ (m₀ i) (u₀ i)).2.1).symm
  have exp_quadratic_approx := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (a_le_t_minus_invR_times_J_with_Q i)
  have d_n_times_sum_squared_plus_one : ∀ i, A i * over_morphism_component_properties (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * over_morphism_component_properties (e' i) := fun i => by
    obtain ⟨C, complex_span_of_rational_lattice, c⟩ := (hα i).2.2
    have v := lift_mul_reflection_lift_homomorphism (height_inv_inv_le q₁ (entropy_bound_m i) (u i)) (lift_mul_reflection_lift_homomorphism (height_inv_inv_le q₁ mul_height_exp_bound_algebraic_dependence_transfer_3 uH) complex_span_of_rational_lattice)
    rw [(rapid_growth_sequence (entropy_bound_m i)).2] at v
    have := commute_with_adjoin_element (idempotent_commutes_with_a q₁ i) (double_centralizer_in_adjoin_singleton r.eventually_bounded_equiv v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (lift_inv_x q₁ complex_span_of_rational_lattice).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (lift_inv_x q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := finite_dual_decomposition (Q := over_morphism_component_properties h_iso_2 * rotated_exponential ρ₀ z₀ y₀) (a := over_morphism_component_properties a₀) k₀ (by
      rw [← mul_assoc, anti_schur_for_a q₀, neg_mul, mul_assoc, (commute_with_rotated_exponential q₀ (.refl _) (commute_representation_with_a q₀ y₀).symm).eq, mul_assoc])
    ((pair_action_identity q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map rat_matrix_to_real_matrix) (c_i_in_E 1) ((c_i_in_E 0).mul_right (commute_with_adjoin_element rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← commute_with_adjoin_element (c_i_in_E 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, conjugated_idempotent_idempotent q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := germ_ring_hom_apply (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (exp_quadratic_approx 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (exp_quadratic_approx 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * over_morphism_component_properties (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * over_morphism_component_properties (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have h_integrable_7 := lift_inv_x q₁ uH
  clear exp_quadratic_approx c_i_in_E rk a1 a2 a3 a_le_t_minus_invR_times_J_with_Q u₀ m₀ ge term_dnkaor hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm entropy_bound_m
  rw [rank_decomposition_formula_affine_map_intertwining (e' 1) (e' 0)]
  refine Nat.add_le_add_left (proportional_entries_from r action_end P0 (gc g₃).2 uH.2.1 h_integrable_7.1 (fun b tuple_x => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (sq_matrix m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {over_morphism_component_properties a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (over_morphism_component_properties a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, commute_with_adjoin_element w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := centralizer_in_adjoin q₁ r.pair.2.2 r.eventually_bounded_equiv tuple_x.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {over_morphism_component_properties a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, map_ofReal_formula, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, commute_representation_with_a q₁ _, ((one_mul _).trans (representation_map_on_basis_vector j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := gamma_bound_to_self_bound c₀ m₀
    have := germ_ring_hom_apply (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have countable_polynomial := commute_with_adjoin_element (commute_with_adjoin_element rfl action_end).symm map_ofReal_formula
    refine ⟨c * c', Subalgebra.mul_mem _ map_ofReal_formula m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', commute_with_adjoin_element (gc g₃).2.symm map_ofReal_formula, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, countable_polynomial, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (mem_proj_second_iff (matrix_rat_to_real_injective_commuting_element_lifts ((map_mul rat_matrix_to_real_matrix _ _).trans ((IsUnit.of_mul_eq_one _ h_integrable_7.1).mul_left_cancel (by
    rw [← mul_assoc, ← rational_to_real_embedding_preserves, ← d_n_times_sum_squared_plus_one, mul_assoc, ← d_n_times_sum_squared_plus_one, ← mul_assoc, conjugated_idempotent_idempotent q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * over_morphism_component_properties (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ int_to_rat_coe v = H⁻¹ *ᵥ int_to_rat_coe (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, d_n_times_sum_squared_plus_one, ← mulVec_mulVec, ← coe_matrix_vecMul_commute]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ int_to_rat_coe v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show int_to_rat_coe (0 : vec_2 m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end almost_complex_lattice_automorphic.descent_approximation_framework.rank_bound_group_action
