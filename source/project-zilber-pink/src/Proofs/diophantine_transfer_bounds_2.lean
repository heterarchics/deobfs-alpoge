import Proofs.covering_density_bounds
import Proofs.admissible_set_height
import Proofs.subgroup_span_decomposition
import Proofs.bounded_lattice_approximation_2
import Proofs.delta_bound_existence
import Proofs.orbit_closure_finite_action
import Proofs.power_tower_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers Matrix MvPolynomial
open matrix_quadratic_form_bounds.F (theta_specialization)
open approximation_growth_bounds (definable_set_via_polynomials complex_structure_matrix)
open approximation_growth_bounds.transcendence_degree.K (symplectic_structure)
open automorphic_forms.complex_factorization (separation_iff_pointwise group_action_separation_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M : ℕ} {Γ : Subgroup (gl_int D.n)}

theorem dimension_bound_via_homogeneous_polynomials (f : symplectic_structure) {A κ : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯} (m : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) (h : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) Y)
    {w : ℕ} (k : ∀ c : Fin (w + 2) → κ, ∃ P e, P ≠ 0 ∧ IsHomogeneous P e ∧ ∀ τ ∈ Y, eval (θ τ ∘ c) P = 0) : matrix_quadratic_form_bounds.F.dim X (theta_specialization θ) Y ≤ w := by
  obtain ⟨τ, hτ⟩ := h.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (m.ne τ (approximation_growth_bounds.orbit_closure_filter.filter_set_subset_of_base h.1 hτ))
  rw [(f.dimension_equals_height A κ X θ 𝒯 m).2 Y c h ⟨τ, hτ, hc⟩]
  by_contra! l
  obtain ⟨j, hj⟩ := ((f.smoothness_lifted_2 κ _ (((f.clifford_identities A κ X θ 𝒯 m).2 c).1 Y h ⟨τ, hτ, hc⟩).1).1 (w + 1)).1 l
  obtain ⟨P, e, p0, p1, p2⟩ := k (Fin.cons c j)
  have t : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → aeval (fun i : Fin (w + 1) => x i.succ / x 0)
      (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ e * eval x P := fun x z => by
    rw [comp_aeval_apply, ← approximation_growth_bounds.bounded_lattice_approximation.eval_homogeneous_scaling_coeff_subfield_rescaling p1, aeval_eq_eval]
    exact congrArg (eval · P) (funext (Fin.cases (by simp [z]) fun i => by simp [div_eq_inv_mul]))
  rw [hj (aeval (Fin.cons 1 MvPolynomial.X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (mem_vanishingIdeal_iff.2 (by
    rintro _ ⟨σ, s, rfl⟩
    rw [aeval_rename]
    exact (t (θ σ ∘ Fin.cons c j) s.2).trans (by rw [p2 σ s.1, mul_zero])))] at t
  refine mul_ne_zero p0 (X_ne_zero 0) (MvPolynomial.funext fun x => ?_)
  by_cases z : x 0 = 0
  · simp [z]
  · simpa [z] using t x z
theorem p_adic_norm_formula (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) : ∀ γ ∈ D.tag_of 1, ∀ s ∈ D.tag_of M, γ * s * γ⁻¹ ∈ D.tag_of M := fun γ g s h => by
  obtain ⟨a, c⟩ := ((lv D M).1 s).1 h
  refine ((lv D M).1 _).2 ⟨gamma_in_level3_implies_L_property lv (mul_mem (mul_mem g (((lv D 1).1 s).2 ⟨a, fun _ _ => one_dvd _⟩)) (inv_mem g)), fun i j => ?_⟩
  rw [show (γ * s * γ⁻¹).1 - 1 = γ.1 * (s.1 - 1) * γ⁻¹.1 by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl, mul_apply]
  refine Finset.dvd_sum fun _ _ => Dvd.dvd.mul_right ?_ _
  rw [mul_apply]; exact Finset.dvd_sum fun _ _ => (c _ _).mul_left _
theorem block_to_move_alt (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (fintype_index : refined_iterate_covering) (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv) (M0 : 0 < M) {𝓕} (n : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 D.X 𝓕)
    (cl : ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X 𝓕 W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ jet_universe_contains_special_set (D.tag_of M) W = W) (l : D.tag_of M ≤ Γ) (a : Γ ≤ D.tag_of 1) :
    group_action_separation_structure (fun γ : Γ => multiplicative_action_instance γ.1) ((D.tag_of M).subgroupOf Γ) D.X 𝓕 (alternating_form D Γ) :=
  ⟨fun x u => ⟨bounded_lattice_approximation.gl_rep_one x, fun γ _ => ⟨group_action_preserves_subset lv (a γ.2) u, fun _ _ => bounded_lattice_approximation.action_composition_group_action_height_bounds_2 _ _ x⟩⟩,
    ⟨fun z => ((fintype_index D).1 M M0).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩, n.empty, n.union, fun W h γ => by
      obtain ⟨h1, h2⟩ := separation_iff_pointwise.1 ((cl W).1 h).1
      refine (cl _).2 ⟨separation_iff_pointwise.2 ⟨Set.forall_mem_image.2 fun x u => group_action_preserves_subset lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (image_measure_invariance (p_adic_norm_formula lv) (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h2 _ (group_action_preserves_subset lv (a γ⁻¹.2) u) fun v => n ⟨_, v, action_inv_right γ.1⁻¹ x⟩
      exact ⟨_, compose_group_action_preserves_subring ho (gamma_in_level3_implies_L_property lv (a γ⁻¹.2)) bound_iterated, k_leq_R_bound, Set.forall_mem_image.2 fun y v =>
        (congrArg f (action_inv_right γ.1 y)).trans (card_le_two_pow_T y v)⟩,
    fun W h s u => closure_eq_invariant_set.1 ((cl W).1 h).2 s.1 u, fun W => ((embed_to_r_vector D Γ a).2.1 W).trans (by
      rw [group_span_via_action]
      exact and_congr_left fun e => ((cl W).trans (and_iff_left (closure_eq_invariant_set.2 fun γ u => closure_eq_invariant_set.1 e γ (l u)))).symm)⟩
theorem auxiliary_analytic_bound (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (l : D.tag_of M ≤ Γ) {PP c} {b ω : ℝ} (re : uniform_bounded_approximation D M PP c) (monomial_inverse_map : ∀ P ∈ PP, lie_lattice_approximation_property D P c b)
    {S N} (h : standard_set_property D M S N) (o : b * N ^ 2 ≤ ω) : lattice_invariant_set D.L D.y₀ Γ ω (jet_universe_contains_special_set Γ S) := by
  obtain ⟨U, y, a, d, rfl⟩ := h
  obtain ⟨γ, g, P, hP, r⟩ := re y a.1
  obtain ⟨n, e, -⟩ := bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank (gamma_in_level3_implies_L_property lv g) (bounded_lattice_approximation.strong_implies_weak_condition a)
  obtain ⟨v, v1, v2⟩ := monomial_inverse_map P hP _ _ N r n (bounded_lattice_approximation.map_preserves_dependence (gamma_in_level3_implies_L_property lv g) d)
  rw [← (membership_gives_decomposition ⟨n.1, n.2.1, bounded_lattice_approximation.span_membership_under_map a.2.2⟩).2] at e
  generalize U.map (int_vec_to_rat γ).mulVecLin = U' at n e v2
  have s : ∀ j, cast_vec_int_to_rat (Pi.single j 1 : vec_2 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [cast_vec_int_to_rat, Pi.single_apply]
  have : Submodule.span ℚ (cast_vec_int_to_rat '' Set.range fun j => v *ᵥ Pi.single j 1) = U' := by
    have le : Submodule.span ℚ (cast_vec_int_to_rat '' Set.range fun j => v *ᵥ Pi.single j 1) ≤ U' := Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact (v2 _).1)
    refine le.antisymm fun x m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d.1.ne' : (N : ℚ) ≠ 0)).1 ?_
    have t : ∑ j, x j • cast_vec_int_to_rat (v *ᵥ Pi.single j 1) ∈ Submodule.span ℚ (cast_vec_int_to_rat '' Set.range fun j => v *ᵥ Pi.single j 1) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
    refine Set.mem_of_eq_of_mem (sub_eq_zero.1 (bounded_lattice_approximation.lie_module_property n (sub_mem (U'.smul_mem _ m) (le t)) fun z u => ?_)) t
    rw [show (N : ℚ) • x = ∑ j, x j • (N : ℚ) • cast_vec_int_to_rat (Pi.single j 1) by
      simp only [s, smul_comm (x _), ← Finset.smul_sum, ← pi_eq_sum_univ'], ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [← smul_sub, smul_dotProduct, (v2 _).2 z u, smul_zero]
  subst this
  refine ⟨_, ?_, n.2.1, (hull_idempotent_subset l _).trans (.trans (Set.Subset.antisymm ?_ ?_) (congrArg (jet_universe_contains_special_set Γ) e))⟩
  · rintro _ ⟨j, rfl⟩ i
    simpa using (v1 i j).trans o
  · rintro _ ⟨δ, h, x, b, rfl⟩
    exact ⟨δ * γ⁻¹, mul_mem h (inv_mem (l g)), _, ⟨x, b, rfl⟩, by rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩
  · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem h (l g), x, b, (bounded_lattice_approximation.action_composition_group_action_height_bounds_2 _ _ _).symm⟩
open IntermediateField in
theorem intermediate_field_extension_with_algebraic_element {d : ℕ} {K : IntermediateField ℚ ℂ} (h : graded_finite_generation d K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ d' K', graded_finite_generation d' K' ∧ ζ ∈ K' ∧ K ≤ K' := by
  obtain ⟨m, t, K₀, a1, a2, -, rfl⟩ := h
  have := adjoin.finiteDimensional (a.isIntegral.tower_top (A := adjoin ℚ (Set.range t)))
  exact ⟨_, _, ⟨m, t, K₀ ⊔ adjoin _ {ζ}, a1, finiteDimensional_sup _ _, le_rfl, rfl⟩,
    (le_sup_right : _ ≤ K₀ ⊔ _) (mem_adjoin_simple_self _ ζ), fun _ u => (le_sup_left : K₀ ≤ _) u⟩
theorem rename_preserves_polynomial_condition {κ ι : Type} {K : Subfield ℂ} {δ : ℕ} {P : MvPolynomial ι ℂ} (h : complex_structure_matrix K δ P) (c : ι → κ) : complex_structure_matrix K δ (rename c P) := by
  obtain ⟨⟨k, a, b⟩, e⟩ := h
  obtain ⟨Q, rfl⟩ : P ∈ (map K.subtype).range := mem_range_map_iff_coeffs_subset.2 fun x u => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 u
    exact ⟨⟨_, e m⟩, rfl⟩
  exact ⟨⟨k, a, b.rename_isHomogeneous⟩, fun m => by rw [← map_rename, coeff_map]; exact Subtype.property _⟩

open approximation_growth_bounds.power_inequality_bounds_2 approximation_growth_bounds.orbit_closure_filter approximation_growth_bounds.transcendence_degree.K in
theorem param_matrix (f : symplectic_structure) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : almost_complex_lattice_automorphic.F.axiom_equivariance) (main_bounded_result : approximate_eigenvector_condition) (fintype_index : refined_iterate_covering) (ho : automorphic_function_algebra) (embed_to_r_vector : automorphic_form_invariance_equiv) (fr : analytic_torsor_property) (galois_span : iterative_bound_property_covering_density_bounds) : reduction_exists := by
  intro D M κ _ θ 𝒯 M0 block_matrix_type B ζ b C complex_norm_bound exists_integer_valued_element_sharing_kernel exists_decomposition hX hb hm Γ l g V hV
  classical
  have infimum_related_value := B.model
  have hno := (f.dimension_equals_height _ _ _ _ _ infimum_related_value).1
  have c := block_to_move_alt lv fintype_index ho embed_to_r_vector M0 hno (main_bounded_result D M κ θ 𝒯 M0 block_matrix_type B) l g
  have e : ring_like_structure_on_relation D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (alternating_form D Γ) := funext fun W => propext (fr D Γ g W)
  have C_times_plus_T_pow : is_irreducible_component_irreducible_component_dimension_3 D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (alternating_form D Γ) := by unfold is_irreducible_component_irreducible_component_dimension_3; rw [e]; rfl
  have e_maps_into_O : is_maximal_irreducible_in D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) := by
    unfold is_maximal_irreducible_in codimension_irreducible_component_dimension_3 dim irreducible_chain_indices; rw [C_times_plus_T_pow]; rfl
  rw [e] at hV
  rw [e_maps_into_O]
  refine ⟨?_, fun δ d e K he hK hζ h_k_g_snd => ?_⟩
  · obtain ⟨δ, d, K, k, 𝒢, a, h⟩ := approximation_growth_bounds.exists_approximation_with_small_disagreement hno ((c.cl V).1 hV).1
    obtain ⟨d', K', k', z, le⟩ := intermediate_field_extension_with_algebraic_element k complex_norm_bound
    exact ⟨δ, d', K', k', z, 𝒢, fun P u => ⟨(a P u).1, fun m => le ((a P u).2 m)⟩, h⟩
  have hK' : approximation_growth_bounds.transcendence_degree.has_transcendence_degree_transcendence_degree d K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  obtain ⟨u, -, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4, h_snd_bound, h_inv_pow6_lower⟩ := flatten_syntax_tree (M := 1) hb (by omega) hm
  have corollary_Q : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => theta_ratio_finset (C := b * C (δ + 1) (2 * (8 * e * b)) * b) (c := C (δ + 1) (16 * b * e) + 1) corollary_Q he hK'.to_nat_primrec
    one_pos (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul double_submodule_via_product double_submodule_via_product) (Nat.le_succ _)) (by omega) u4 h_snd_bound
  have hO := fun e (he : 0 < e) => galois_span D M κ θ 𝒯 M0 block_matrix_type B b C (δ + 1) (8 * e * b) exists_decomposition (by positivity)
  obtain ⟨d₀, n₀, a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := hnum e he
  obtain ⟨d₁, -, -, k_leq_R_bound, card_le_two_pow_T, -⟩ := hnum 1 one_pos
  have fiber_count_indexed := cardinality_bound_finite_family_K f infimum_related_value exists_integer_valued_element_sharing_kernel one_pos hζ hK' h_k_g_snd corollary_Q hX (hO e he) a3 a1 a_le_t_minus_invR_times_J_with_Q
  have hfin : {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (theta_specialization θ) (specific_abbreviation D M) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) + 1)
    have := fiber_count_indexed s fun W hW => h1 hW
    omega
  have hq := fun W' => orbit_quotient_minimal_set_correspondence (W' := W') c.cl f.height_bound_implies_2 hno c.act c.box_projection_property (is_toric_image_set := specific_abbreviation D M) (nullstellensatz_hyp := schneider_transcendence_height D.L D.y₀ Γ) (by
      rintro _ ⟨U, a, b, rfl⟩ γ -
      obtain ⟨U', a', e⟩ := exists_image_cover lv (g γ.2) a
      exact ⟨U', a', e ▸ b.image _, (image_measure_invariance (p_adic_norm_formula lv) (g γ.2) _).trans (congrArg _ e)⟩)
    (fun S => by simpa only [group_span_via_action] using dense_set_propagation l S) (f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ infimum_related_value exists_integer_valued_element_sharing_kernel).1 hV
  have hsub : {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (alternating_form D Γ) (schneider_transcendence_height D.L D.y₀ Γ) V W} ⊆ _ '' {W | matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (theta_specialization θ) (specific_abbreviation D M) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, _, real_kth_root_bound he (ackermann_bound_by_A.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (power_inequality_u16c5 h_inv_pow6_lower (Nat.succ_pos _)) _))), ?_, fun W' hW' => ⟨?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (fiber_count_indexed _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (vec_2 D.n ℝ)), ∀ W, W ∈ s ↔ matrix_quadratic_form_bounds.F.is_maximal_irreducible_in D.X (theta_specialization θ) (specific_abbreviation D M) V W ∧
        matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W = matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) W' :=
      ⟨hfin.toFinset.filter _, fun W => Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose Q q_bracket_bound pm_identity ev_negation_identity using fun j : Fin (matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) W' + 2) → κ => show ∃ Q, Q ≠ 0 ∧ complex_structure_matrix K.toSubfield
        (n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) * ((Fintype.card κ + 1) * (1 * d₀) + 1)) Q ∧ ∀ τ ∈ W', eval (θ τ ∘ j) Q = 0 by
      choose! P p1 p2 two_pow_le_ack_three using fun W hW => (auxiliary_polynomial_and_height_bound f infimum_related_value exists_integer_valued_element_sharing_kernel one_pos hζ hK' h_k_g_snd corollary_Q hX (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
      choose! k matrix_right_inverse matrix_left_inverse using fun W hW => (p2 W hW).1
      refine ⟨∏ W ∈ s, P W, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, (Finset.sum_le_card_nsmul _ _ _ matrix_right_inverse).trans (Nat.mul_le_mul_right _
        (fiber_count_indexed s fun W hW => ((hs W).1 hW).1)), IsHomogeneous.prod s P k matrix_left_inverse⟩,
        approximation_growth_bounds.bounded_lattice_approximation.coeff_prod_in_subfield (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
      obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (two_pow_le_ack_three W ((hs W).2 ⟨h1, h3⟩) τ h2)
    refine ⟨_, ⟨Set.range fun j => rename j (Q j), Set.forall_mem_range.2 fun j => rename_preserves_polynomial_condition (pm_identity j) j, rfl⟩, ?_⟩
    rw [supported_on_finset, C_times_plus_T_pow]
    refine ⟨⟨hW'.1, fun τ h => ⟨filter_set_subset_of_base hW'.1.1 h, Set.forall_mem_range.2 fun j => (eval_rename _ _ _).trans (ev_negation_identity j τ h)⟩⟩,
      fun Y' ⟨one_le_y_x, y2⟩ le => by_contra fun z => ?_⟩
    have := strict_subset_increases_dim c.cl f.height_bound_implies_2 hno c.act c.box_projection_property hW'.1 one_le_y_x ⟨le, z⟩
    obtain ⟨Y, y, rfl⟩ := exists_preimage_under_gamma c.cl f.height_bound_implies_2 hno c.act c.box_projection_property one_le_y_x
    have d1 := dim_invariant_under_gamma_closure c.cl f.height_bound_implies_2 hno c.act c.box_projection_property ((c.cl W').1 hW'.1.1).2.le
    have block_extract_lower_right : Y ⊆ matrix_quadratic_form_bounds.F.theta_image_set (fun γ : Γ => multiplicative_action_instance γ.1) ⊤ Y := fun τ h => ⟨1, trivial, τ, h, (bounded_lattice_approximation.gl_rep_one τ).symm⟩
    have d2 := dim_gamma_image_equals_dim c.cl f.height_bound_implies_2 hno c.act c.box_projection_property y
    rw [matrix_quadratic_form_bounds.F.dim, dim_invariant_under_gamma_closure c.cl f.height_bound_implies_2 hno c.act c.box_projection_property ((c.cl _).1 one_le_y_x.1).2.le] at d2
    exact ((congrArg sSup d1).trans_lt (this.trans_eq d2)).not_ge (dimension_bound_via_homogeneous_polynomials (w := matrix_quadratic_form_bounds.F.dim D.X (alternating_form D Γ) W') f infimum_related_value y fun j => let ⟨k, _, h⟩ := (pm_identity j).1; ⟨_, k, q_bracket_bound j, h, fun τ h =>
      (eval_rename _ _ _).symm.trans ((y2 (block_extract_lower_right h)).2 _ ⟨j, rfl⟩)⟩)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, reduction_coordinate_height_dichotomy⟩ := (auxiliary_polynomial_and_height_bound f infimum_related_value exists_integer_valued_element_sharing_kernel one_pos hζ hK' h_k_g_snd corollary_Q hX (hO 1 one_pos) card_le_two_pow_T h1 rfl).2
    obtain ⟨-, PP, c, -, re, monomial_inverse_map⟩ := exists_decomposition
    refine ⟨_, group_span_via_action Γ _ ▸ h3 _ h4, auxiliary_analytic_bound lv action_preserves_subspace_and_rank l re (fun P h => (monomial_inverse_map P h).1) reduction_coordinate_height_dichotomy ?_⟩
    exact_mod_cast (bound_bN_squared corollary_Q hK'.to_nat_primrec (Nat.succ_pos _) double_submodule_via_product (by omega) k_leq_R_bound h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (power_inequality_u16c5 h_inv_pow6_lower (Nat.succ_pos _))) _)

theorem transfer_of_bound_across_maps {κ : Type} {θ : vec_2 D.n ℝ → κ → ℂ} {r a k : ℕ} {θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ} {ζ C C'} (t : structure_equiv_lift D θ θ' ζ a)
    (h : field_covering_bound D M θ ζ C k) (le : ∀ δ e, (a + 1) * C (a * δ) e ≤ C' δ e) : height_bounded_by D.L D.y₀ θ' M ζ C' k := fun Γ l g V hV => by
  obtain ⟨⟨δ, d, K, a1, a2, a3⟩, h⟩ := h Γ l g V hV
  refine ⟨⟨_, d, K, a1, a2, (t K a2 δ V).2 a3⟩, fun δ d e K e0 k z c => ?_⟩
  obtain ⟨proper_subgroup_existence, ω, o, n, h⟩ := h _ d e K e0 k z ((t K z δ V).1 c)
  have o' : (((a + 1) * ω : ℕ) : ℝ) ≤ C' δ e * (d : ℝ) ^ (1 / (e : ℝ)) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left o (by positivity)).trans ?_
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le δ e)) (by positivity)
  refine ⟨proper_subgroup_existence, (Nat.cast_le.2 (n.trans (Nat.le_mul_of_pos_left _ a.succ_pos))).trans o', fun W u => ?_⟩
  obtain ⟨⟨Z, integer_matrix_one, total_scale⟩, S, s, A, s1, s2⟩ := h W u
  obtain ⟨𝒢, g1, g2⟩ := (t K z ω Z).2 integer_matrix_one
  refine ⟨⟨Z, ⟨𝒢, fun P u => ⟨(g1 P u).1.trans ((Nat.cast_le.2 (Nat.mul_le_mul_right _ a.le_succ)).trans o'), (g1 P u).2⟩, g2⟩, total_scale⟩,
    S, s, A, fun x u i => (s1 x u i).trans ?_, s2⟩
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ a.succ_pos).trans (le δ 1))) _
theorem univ_case_consequence (fr : reduction_exists) (re : existence_positive_bound) (monomial_inverse_map : def_integral_approximation_bound) (sp : spec_condition_for_adjoined) (cast_to_complex : function_property) (cn : density_bound_existence) (product_height : auxiliary_field_reduction) {S : zeta_measure_structure} (h : trivial_spectrum S) :
    uniform_bounded_degree := fun n L J M _ m _ M0 block_matrix_type _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : data_bundle_almost_complex_lattice_automorphic, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 block_matrix_type
  have s₀ := sp S D M M0 block_matrix_type _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', monomial_to_poly, t⟩ := product_height D M _ _ _ M0 block_matrix_type B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨c, PP, c0, re⟩ := re D M M0
  choose l monomial_inverse_map using fun P => monomial_inverse_map D P c c0
  choose C cn using fun P => cn D M _ _ _ M0 block_matrix_type B P c c0
  obtain ⟨b₀, cast_to_complex⟩ := cast_to_complex S h D M M0 block_matrix_type
  obtain ⟨b, hb⟩ : ∃ b, 16 + PP.card + ∑ P ∈ PP, ⌈l P⌉₊ + b₀ + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  refine ⟨R, r, θ, ζ, _, _, monomial_to_poly, transfer_of_bound_across_maps t (fr D M _ _ _ M0 block_matrix_type B ζ b (fun δ e => ∑ P ∈ PP, C P δ e) ?_ (sp S D M M0 block_matrix_type ζ z')
    ⟨by omega, PP, c, by omega, re, fun P u => ⟨fun U y N a1 a2 a3 => (monomial_inverse_map P U y N a1 a2 a3).imp fun v k => ⟨fun i j => (k.1 i j).trans
      (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.2 ?_)) (by positivity)), k.2⟩,
      fun δ e V e0 v T s w t1 a1 a2 => cn P δ e V e0 v T s w t1 a1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (Finset.single_le_sum (f := fun P => C P δ e) (fun _ _ => Nat.zero_le _) u)) (by positivity)).trans_lt a2)⟩⟩
    (cast_to_complex b (by omega)) (by omega) (by rw [Fintype.card_fin]; omega)) fun _ _ => le_rfl⟩
  · obtain ⟨P, p0, -, p⟩ := monomial_to_poly.alg
    by_contra k
    exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
      fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)
  · have := Finset.single_le_sum (f := fun P => ⌈l P⌉₊) (fun _ _ => Nat.zero_le _) u
    omega

end fast_growing_bounds_algebraic.F
