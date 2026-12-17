import Proofs.growth_function_iteration
import Proofs.orbit_transfer_conclusion

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition
open almost_complex_lattice_automorphic Matrix Module Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top.U
open almost_complex_lattice_automorphic.Lie (root_data_structure matrix_entrywise_bounded_analytic embedding_data_automorphic_transfer_framework delta_to_real_matrix W_x_T_l main_structural_properties abelian_or_exceptional_root_system commutator_x)
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition morphism_data_spectral_diophantine_framework main_hypothesis_bundle_derivation_property_equivalence complex_structure_matrix)
variable {F G : Sc} {R r : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {E E' : filtration_structure_filtration_weight_decomposition} {A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r}

theorem embedding_extension_basis_existence_decomposition (mv : Lie.conjugate_symmetry_step) {n} {L : structure_alt_jac n} {J} (P : root_data_structure L J E A ⊤) (j : J ∈ special_mu_set L) (bounded_index_implies_property : matrix_entrywise_bounded_analytic E') (cm : matrix_entrywise_bounded_analytic E) (le : E' ≤ E)
    (hk : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) (F : P.normalization_structure) (h : ∀ σ σ' : fixed_weight_structure, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') :
    ∃ (J' : _) (P' : root_data_structure L J' E A ⊤), ∀ σ, W_x_T_l A (P.μ σ) (P'.μ σ) ∧ ∀ ν, W_x_T_l A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (3 ^ r) → Fin r → ℤ, Set.Icc (-1) 1 ⊆ Set.range f :=
    ⟨fun i j => (finFunctionFinEquiv.symm i j).1 - 1, fun ν a => ⟨finFunctionFinEquiv fun j => ⟨(ν j + 1).toNat, by
      have : ν j ≤ 1 := a.2 j
      omega⟩, funext fun j => by
        have : -1 ≤ ν j := a.1 j
        simp only [Equiv.symm_apply_apply]; omega⟩⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := p_adic_main_theorem (fun L c => (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := bounded_index_implies_property.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((bounded_index_implies_property.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := refinement_with_imaginary_part_condition mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → W_x_T_l A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := refinement_with_imaginary_part_condition mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', P', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [bounded_commuting_family.conj P σ _ fun _ _ => rfl]; exact negation_of_bounded_function w)
    exact ⟨σ'.trans starRingAut, by rw [bounded_commuting_family.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
theorem subtype_construction (s : bounded_integral_element_bounded_integrality D R) {J} (x : J ∈ special_mu_set D.L) (v : vector_weight_support R J) : bounded_integral_element_bounded_integrality ⟨_, D.L, J, x⟩ R := property_iff.2 ⟨(property_iff.1 s).1, v⟩
theorem lie_algebra_instance_basis_existence_decomposition (s : W.irreducibility_and_nonzero D) : Lie.finite_dg_structure D.L := ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
theorem sym (gaussian_sum_modulus : abelian_or_exceptional_root_system) {n} {L : structure_alt_jac n} {J} (P : root_data_structure L J E A ⊤) (y : ∀ σ, Lie.dominant_weight_condition A (P.μ σ)) {σ} (z : P.μ σ ≠ 0)
    (le_add_dup : ¬ Lie.Ab A (Set.range P.μ)) : Aᵀ = A ∧ 2 ≤ r := by
  rcases (gaussian_sum_modulus r A (Set.range P.μ) P.eval_shift_hom.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left le_add_dup with h | h | h
  · exact (is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
  · exact (is_relation_implies_symmetry_and_dimension h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
  · exact ⟨(is_relation_implies_symmetry_and_dimension h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
section
variable (g : fast_growing_structure F)
include g
theorem existence_of_lattice_and_compatible_predicate (hc : main_structural_properties) (m0 : Lie.conjugate_symmetry_step) (ext : algebra_extension_step F) (mv : conjugate_symmetry_step F) (P : root_data_structure D.L D.y₀ E' A ⊤) (s : bounded_integral_element_bounded_integrality D R) (p : multiplicative_submultiplicative R P) (f : bounded_moment_condition R E)
    (bounded_index_implies_property : matrix_entrywise_bounded_analytic E') (cm : matrix_entrywise_bounded_analytic E) (le : E' ≤ E) (h : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) :
    ∃ (D' : data_bundle_almost_complex_lattice_automorphic) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), embedding_data_automorphic_transfer_framework D'.L D.L φ ∧ morphism_data_spectral_diophantine_framework D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      complex_structure_matrix D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ bounded_integral_element_bounded_integrality D' (F (F R)) ∧ neighborhood_structure (F (F R)) (φ.map (Int.cast : ℤ → ℚ)) ∧
      ∃ P' : root_data_structure D'.L D'.y₀ E A ⊤, P'.normalization_structure ∧ multiplicative_submultiplicative (F (F R)) P' ∧ ∀ σ, W_x_T_l A (P.μ σ) (P'.μ σ) ∧ ∀ ν, W_x_T_l A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨D₁, φ, s1, s2, a, b, c, Q, u, e, q⟩ := ext D E' r A P R s bounded_index_implies_property p E cm le f
  obtain ⟨J₀, P₀, y⟩ := embedding_extension_basis_existence_decomposition m0 Q D₁.mem bounded_index_implies_property cm le h u fun σ σ' h => e ▸ neg_inj.1
    ((bounded_commuting_family.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (bounded_commuting_family.conj P σ' _ fun a b => congrArg star (h a b)))
  obtain ⟨J', x, P', v1, v2, v3, bound_g_by_beta_J⟩ := mv D₁ E r A Q _ s1 cm q u P₀.μ (fun σ => (y σ).1) (bounded_commuting_family.conj P₀)
  rw [e, ← v2] at y
  rw [integer_vector_coeq_real] at b
  refine ⟨⟨_, D₁.L, J', connectedComponentIn_subset _ _ x⟩, φ, a, intertwiner_trivial_at_zero hc (rank_preservation_under_integer_cast a) (full_rank_integer_matrix_injective_on_rationals a.1)
    (mem_connectedComponentIn D.mem) (b ▸ D₁.mem) (b ▸ x), ⟨range_is_submodule_lie_algebra_intertwining (rank_preservation_under_integer_cast a), c.trans (Submodule.span_mono ?_)⟩,
    subtype_construction (diag_bound_mono (r_le_f_r g _) s1) _ bound_g_by_beta_J, (s2.map (Int.castRingHom ℚ)).mono (r_le_f_r g _), P', v1, v3, y⟩
  rintro _ ⟨ω, s, v, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem existence_of_common_refinement_and_factorization (prod_card_bound : product_lattice_decomposition F) {m : ℕ} {B H : Fin m → data_bundle_almost_complex_lattice_automorphic} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin D.n) ℚ} {α : ∀ j, Matrix (Fin (H j).n) (Fin (B j).n) ℚ}
    (b : growth_param_conditions R) (l : m ≤ R) (h : ∀ j, D.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe x = 0)
    (a : ∀ j, morphism_data_spectral_diophantine_framework (B j) (H j) (α j) 0) (s : ∀ j, bounded_integral_element_bounded_integrality (H j) R ∧ (B j).n ≤ R ∧ neighborhood_structure R (α j) ∧ neighborhood_structure R (ρ j)) : ∃ D' ι π γ, transfer_structure_transfer_structure_and_integral_closure D' H ι π ∧
      bounded_integral_element_bounded_integrality D' (F^[3] R) ∧ (∀ j, neighborhood_structure (F^[3] R) (π j) ∧ π j * γ = α j * ρ j) ∧ morphism_data_spectral_diophantine_framework D D' γ 0 ∧ neighborhood_structure (F^[3] R) γ := by
  obtain ⟨D', ι, π, d, s1, s2⟩ := prod_card_bound R m H b l fun j => (s j).1
  obtain ⟨γ, e, u⟩ := d.lift_concat h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at u
  refine ⟨D', ι, π, γ, d, diag_bound_mono (up g R 1 3) s1, fun j => ⟨theta_function_properties_trace_identities_and_valuation_bounds.mono (up g R 1 3) (s2 j).2, e j⟩, u, ?_⟩
  rw [← Matrix.one_mul γ, ← d.sum, Matrix.sum_mul]
  refine sup_norm_finset_sum_matrix g (iterate_preserves_bound g b 2) (((Finset.card_fin m).trans_le l).trans (up g R 0 2)) fun j _ => ?_
  rw [Matrix.mul_assoc, e]
  exact strong_pred_mul_left g (f_preserves_bound g b) (((Fintype.card_fin _).trans_le (s j).1.2.1.1).trans (r_le_f_r g R)) (s2 j).1
    (strong_pred_mul_left g b ((Fintype.card_fin _).trans_le (s j).2.1) (s j).2.2.1 (s j).2.2.2)
end

theorem transfer_of_property_G (h : separable_property F G) (hc : main_structural_properties) (gaussian_sum_modulus : abelian_or_exceptional_root_system) (m0 : Lie.conjugate_symmetry_step) (pj : bounded_by_power_of_scheme F) (ite_choice : consequences F) (linear_form_in_ideal : coefficient_valuation_transfer F) (mv : conjugate_symmetry_step F) (ext : algebra_extension_step F) (trace_zero_sl2_subalgebra : nonzero_basepoint_extension F)
    (dec : decomposition_conjecture F) (prod_card_bound : product_lattice_decomposition F) (tower_one_lower_bound : prime_field_extension F) : reduction_existence G := fun D R s => by
  classical
  have g := h.1
  have b := iterate_preserves_bound g s.1
  obtain ⟨m, weight_div_mul_left, H, π, ι₀, a, -, k⟩ := dec D R s
  replace weight_div_mul_left := fun j => (weight_div_mul_left.trans s.2.1.1).trans (up g R 0 j)
  have one : ∀ j, ∃ (B : data_bundle_almost_complex_lattice_automorphic) (α : _) (E : _) (r : ℕ) (A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r) (Q : root_data_structure B.L B.y₀ E A ⊤), morphism_data_spectral_diophantine_framework (H j) B α 0 ∧ matrix_entrywise_bounded_analytic E ∧
      (Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, Q.μ σ ≠ 0) ∧ bounded_integral_element_bounded_integrality B (F^[4] R) ∧ neighborhood_structure (F^[4] R) α ∧ multiplicative_submultiplicative (F^[4] R) Q := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y, p, v⟩ := linear_form_in_ideal _ _ (a j).1 (lie_algebra_instance_basis_existence_decomposition (a j).2.1)
    have x' := connectedComponentIn_subset _ _ x
    have eisenstein_lambert_series : J ≠ 0 := fun z => (a j).2.1.1 (zero_basepoint_implies_trivial (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (H j).mem)))
    obtain ⟨σ, z⟩ := nonzero_mu_component P x' eisenstein_lambert_series
    have e : map_to_real_x 1 *ᵥ J = J := by simp [map_to_real_x]
    have l : morphism_data_spectral_diophantine_framework (H j) ⟨_, _, J, x'⟩ 1 0 := intertwiner_trivial_at_zero hc (fun x => by simp) (fun _ _ e => by simpa using e) x (e.symm ▸ x')
      (e.symm ▸ mem_connectedComponentIn x')
    have s1 := subtype_construction (diag_bound_mono (up g R 1 2) (a j).1) x' v
    by_cases c : Lie.Ab A (Set.range P.μ)
    · obtain ⟨B, α, c1, c2, abs_le_one_cases, r', main_result_step_three, P', -, linear_bound_coefficient, main_result_final⟩ := trace_zero_sl2_subalgebra ⟨_, _, J, x'⟩ E r A P _ s1 cm p eisenstein_lambert_series c
      exact ⟨B, α, E, r', _, P', by simpa using composition_of_intertwiners l c1, cm, ⟨CartanMatrix.A_isSymm r', main_result_step_three, linear_bound_coefficient⟩, diag_bound_mono (up g R 3 4) abs_le_one_cases, theta_function_properties_trace_identities_and_valuation_bounds.mono (up g R 3 4) c2,
        main_result_final.mono (up g R 3 4)⟩
    · exact ⟨⟨_, _, J, x'⟩, 1, E, r, A, P, l, cm, ⟨(sym gaussian_sum_modulus P y z c).1, (sym gaussian_sum_modulus P y z c).2, σ, z⟩, diag_bound_mono (up g R 2 4) s1, fun i k => by
        rw [one_apply]; split_ifs; exacts [limit_coordinate_one (b 4), tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (b 4))], p.mono (up g R 2 4)⟩
  choose B α E' r A Q l bounded_index_implies_property t s1 s2 cancellation_mod_three using one
  obtain ⟨G₀, ι, ρ, γ, d, d1, d2, d3, D4_vec_mul_injective⟩ := existence_of_common_refinement_and_factorization g prod_card_bound (b 4) (weight_div_mul_left 4) (fun j => (a j).2.2.2.2.1) k l fun j =>
    ⟨s1 j, (a j).1.2.1.1.trans (up g R 1 4), s2 j, theta_function_properties_trace_identities_and_valuation_bounds.mono (up g R 1 4) (a j).2.2.1⟩
  obtain ⟨p, pl, E, r1, r2, cm, f, sp, e⟩ := tower_one_lower_bound (F^[7] R) (Finset.univ.image E') _ (b 7) le_rfl fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨bounded_index_implies_property j, (cancellation_mod_three j).1.mono (up g R 4 7)⟩
  choose H' φ _ q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product P' field_extension_rational_function_closure _ pointwise_has_witness using fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    existence_of_lattice_and_compatible_predicate g hc m0 ext mv (Q j) (diag_bound_mono (up g R 4 8) (s1 j)) ((cancellation_mod_three j).mono (up g R 4 8)) f (bounded_index_implies_property j) cm t.1 (le_trans (Nat.mul_le_mul_right _
      ((three_pow_k_le_F_R g (b 4) ((pj _ _ _ _ _ _ _ _ (property_iff.1 (s1 j)).1 (mem_connectedComponentIn (B j).mem) (bounded_index_implies_property j) (cancellation_mod_three j)).1.trans (s1 j).2.1.1)).trans
        (up g R 5 7))) t.2)
  obtain ⟨D', ι', ρ', β, c, c1, c2, abs_le_one_cases, main_result_step_three⟩ := existence_of_common_refinement_and_factorization g prod_card_bound (b 10) (weight_div_mul_left 10) (fun j => (d.submatrix_2 j).hom (d.y0_in_domain_X j)) (fun x h y _ => by
    rw [partition_of_unity_separation d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show int_to_rat_coe (0 : vec_2 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) q_bracket_bound fun j =>
    ⟨ev_negation_identity j, (s1 j).2.1.1.trans (up g R 4 10), four_arg_typed_product j, theta_function_properties_trace_identities_and_valuation_bounds.mono (up g R 7 10) (d2 j).1⟩
  obtain ⟨q, w⟩ := c.pre cm fun j => by
    obtain ⟨t1, t2, σ, sum_bounded_by_next_growth⟩ := t j
    obtain ⟨σ', opaque_implication_3⟩ := (pointwise_has_witness j σ).2 _ cartan_image_property_reflexive
    exact ⟨lift_to_extended_parameter_data (P' j) cm ⟨field_extension_rational_function_closure j, t1, t2, σ', by rwa [opaque_implication_3]⟩, fun _ σ ν w => (pointwise_has_witness j σ).2 ν (relation_transitivity_lie_algebra_intertwining (pointwise_has_witness j σ).1 w)⟩
  refine ⟨D', _, 0, _, by simpa using composition_of_intertwiners d3 abs_le_one_cases, good_subspace_with_prime_rank.mono (h.iterate_le_g_r R 14) ⟨(range_mulVecLin_is_integral main_result_step_three).mono (up g R 13 14), c.four_point_cayley_matrix (range_is_submodule_lie_algebra_intertwining abs_le_one_cases.lie) pm_identity ?_, E,
    D'.n.eq_zero_or_pos.elim (fun z => ⟨diag_bound_mono (up g R 13 14) c1, f.mono (up g R 8 14), q, w, fun j => (((q.P j).mem ⟨0, (q.P j).eval_shift_hom.2⟩).1
      (funext fun i => (Fin.cast z i).elim0)).elim⟩) ((ite_choice D' _ c1 ⟨E, q, w⟩).2.2.2 E q w), p, pl.trans (up g R 8 14), r1, r2,
      fun ν n1 shift_two f f1 f2 => sp ν n1 shift_two f f1 (f2.trans ((β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    theta_function_properties_trace_identities_and_valuation_bounds.mono (h.iterate_le_g_r R 14) (strong_pred_mul_left g (b 13) (((Fintype.card_fin _).trans_le d1.2.1.1).trans (up g R 7 13)) main_result_step_three (theta_function_properties_trace_identities_and_valuation_bounds.mono (up g R 7 13) D4_vec_mul_injective)),
    fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds ((k_leq_R_bound s.1).trans (h.iterate_le_g_r R 0)), fun y _ => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    exact ⟨_, ⟨ι j *ᵥ x, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (c2 j).2, ← mulVec_mulVec, (d.submatrix_2 j).iInf_mem_x]⟩
  · rw [add_zero, rat_det_mul, ← mulVec_mulVec, LinearMap.range_eq_map, span_map_eq_map_span]
    exact ⟨_, mem_real_span_top, rfl⟩

theorem transfer_of_property_basis_existence_decomposition (h : separable_property F G) (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (hc : main_structural_properties) (c0 : Lie.function_growth_property) (gaussian_sum_modulus : abelian_or_exceptional_root_system) (m0 : Lie.conjugate_symmetry_step) (pj : bounded_by_power_of_scheme F) (linear_form_in_ideal : coefficient_valuation_transfer F)
    (block_to_move_alt : function_growth_property F) (mv : conjugate_symmetry_step F) (ext : algebra_extension_step F) (tower_one_lower_bound : prime_field_extension F) (p_lifts_to_ring : all_decomposable F) : coefficient_data_from_nonempty G := by
  have g := h.1
  refine ⟨fun D R d s implies_E => ?_, fun D R d s ⟨_, _, ⟨c⟩⟩ => ?_⟩ <;> obtain ⟨J, x, E', r, A, bounded_index_implies_property, P, y, p, v⟩ := linear_form_in_ideal D R d (lie_algebra_instance_basis_existence_decomposition s) <;>
    have x' := connectedComponentIn_subset _ _ x <;> have idempotent_commutes_with_ad : D.X = affine_set D.L J := connectedComponentIn_eq x <;>
    have d1 := subtype_construction (diag_bound_mono (r_le_f_r g R) d) x' v
  swap
  · obtain ⟨k, matrix_right_inverse, m, m1, c', c1, c2, abs_le_one_cases⟩ := block_to_move_alt ⟨_, _, J, x'⟩ E' r A P _ d1 bounded_index_implies_property p ((c0 _ _ _ x' _ _ _ P bounded_index_implies_property).2 ⟨_, _, orbit_nonempty_transfer l1 on c x⟩)
    obtain ⟨τ, a, b⟩ := on k _ m _ J c' x' _ (idempotent_commutes_with_ad.le (mem_connectedComponentIn D.mem))
    have l := h.iterate_le_g_r R 2
    exact ⟨k, matrix_right_inverse.trans l, m, m1.trans l, { c' with τ₀ := τ, mem := a.1, cast_to_complex := (((l1 k).1 τ a.1).2.2.2.2 _).2 b.symm },
      fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono l (c1 i), fun i => theta_function_properties_trace_identities_and_valuation_bounds.mono l (c2 i), abs_le_one_cases.mono l⟩
  have b := iterate_preserves_bound g d.1
  obtain ⟨eisenstein_lambert_series, le_add_dup⟩ := not_or.1 fun h => implies_E (let ⟨g, m, ⟨c⟩⟩ := (c0 _ _ _ x' _ _ _ P bounded_index_implies_property).1 h
    ⟨g, m, orbit_nonempty_transfer l1 on c (idempotent_commutes_with_ad.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := nonzero_mu_component P x' eisenstein_lambert_series
  have t := sym gaussian_sum_modulus P y z le_add_dup
  obtain ⟨q, ql, E, p1, p2, cm, lift_to_zmod_p_pow, sp, e⟩ := tower_one_lower_bound (F R) {E'} _ (b 1) le_rfl (by simpa using ⟨bounded_index_implies_property, p.1⟩)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := bounded_index_implies_property.1
  have f_i_nonzero : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, s1, s2, P', triple_y_one_one_y_inv, cancellation_mod_three, w⟩ := existence_of_lattice_and_compatible_predicate g hc m0 ext mv (D := ⟨_, _, J, x'⟩) P (diag_bound_mono (up g R 1 2) d1) (p.mono (up g R 1 2)) lift_to_zmod_p_pow bounded_index_implies_property cm le
    (le_trans (Nat.mul_le_mul_right _ (three_pow_k_le_F_R g d.1 ((pj D _ _ _ _ _ _ P (property_iff.1 d1).1 x bounded_index_implies_property p).1.trans d.2.1.1))) e)
  obtain ⟨σ', o⟩ := (w σ).2 _ cartan_image_property_reflexive
  have i := full_rank_integer_matrix_injective_on_rationals a.1
  obtain ⟨y', t', m, ϱ, ψ, a', z', e', dt, -⟩ := p_lifts_to_ring D' _ ⟨fun h => z (funext fun i => by
      have := P'.eigenvalue_equation_for_P_e σ' i
      rw [show unit_conjugate D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), commutator_x, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, o] at this
      simpa using (smul_eq_zero.1 this.symm).resolve_right (bounded_commuting_family.spectrum_ncard P' σ' i)), (separating_polynomial_existence_for_L P' D'.mem).2⟩
    (central_element_not_scalar P' D'.mem cm triple_y_one_one_y_inv (((k_leq_R_bound (b 1)).trans (Nat.le_mul_of_pos_right _ f_i_nonzero)).trans e))
    ⟨s1, _, mem_connectedComponentIn D'.mem, E, r, A, P', cm, triple_y_one_one_y_inv, t.1, t.2, cancellation_mod_three⟩
  refine ⟨D', _, (transpose_relation D'.L ℤ).det.natAbs, le_trans (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (height_int_abs_bound (det_algebraic_bound g (b 7)
      (((Fintype.card_fin _).trans_le s1.2.1.1).trans (up g R 4 7)) (D_L_K_is_FF g (property_iff.1 s1).1))))) (h.iterate_le_g_r R 8),
    good_subspace_with_prime_rank.mono (h.iterate_le_g_r R 4) ⟨range_mulVecLin_is_integral s2, f, E, ⟨s1, cancellation_mod_three.1, lift_to_extended_parameter_data P' cm ⟨triple_y_one_one_y_inv, t.1, t.2, σ', o ▸ z⟩, fun _ σ ν v => (w σ).2 ν (relation_transitivity_lie_algebra_intertwining (w σ).1 v),
      fun _ => cancellation_mod_three⟩, q, ql.trans (up g R 2 4), p1, p2, fun ν n1 shift_two g g1 g2 => sp ν n1 shift_two g g1 (g2.trans
        (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    ⟨y', t', m, ϱ, ψ, a', z', e', dt.mono (h.iterate_le_g_r R 5)⟩, ⟨⟨1, one_pos, le_rfl, fun i j => by simp⟩,
      (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
      fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (idempotent_commutes_with_ad.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩, theta_function_properties_trace_identities_and_valuation_bounds.mono (h.iterate_le_g_r R 4) s2⟩
  rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨ω, v, c, rfl⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition
