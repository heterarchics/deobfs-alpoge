import Proofs.homomorphism_surjectivity_growth
import Proofs.extension_construction
import Proofs.lie_algebra_orthogonal_complement

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.lie_adjugation_intertwining.R
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
variable {l : ℕ} [Fact l.Prime] {S : zeta_measure_structure} {D D₁ : data_bundle_almost_complex_lattice_automorphic} {k : vector_field_and_frame_conditions} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {C : D.galois_descent_data_approximation_admissibility}
variable (l C k y) in
def span_of_algebra_map_image : is_symplectic_form D.n (def_null_condition l) := Submodule.span (def_null_condition l) ((algebraMap ℚ_[l] (def_null_condition l) ∘ ·) '' (p_adic_span_submodule l C k y : Set _))
theorem algebra_map_image_in_span {a} (h : a ∈ p_adic_span_submodule l C k y) : ack_monotone_add l ∘ a ∈ span_of_algebra_map_image l k y C := Submodule.subset_span ⟨a, h, rfl⟩
theorem stable_under_module_action {g : sq_matrix D.n ℚ_[l]} (h : ∀ a ∈ p_adic_span_submodule l C k y, g *ᵥ a ∈ p_adic_span_submodule l C k y) : ∀ v ∈ span_of_algebra_map_image l k y C, g.map (ack_monotone_add l) *ᵥ v ∈ span_of_algebra_map_image l k y C :=
  (Submodule.span_le (p := (span_of_algebra_map_image l k y C).comap (g.map (ack_monotone_add l)).mulVecLin)).2 fun _ ⟨a, u, e⟩ =>
    Submodule.subset_span ⟨_, h a u, e ▸ ring_hom_map_matVec_mul (ack_monotone_add l) g a⟩
theorem stable_under_matrix_action {X} (c : X ∈ compose_single D.L (def_null_condition l)) : ∀ v ∈ span_of_algebra_map_image l k y C, X *ᵥ v ∈ span_of_algebra_map_image l k y C :=
  invariant_subspace_from_rational_scalars (fun ω w => rational_matrix_map_field_hom (ack_monotone_add l) ω ▸ stable_under_module_action (stable_under_e7_padic_matrix_and_dense_action (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w))) c
theorem submodule_le_kernel_intersection (poly_size_bound : central_element_commutation_transfer_structure_congruence) : span_of_algebra_map_image l k y C ≤ top_divides_y0 D.L (span_of_algebra_map_image l k y C) := Submodule.span_le.2 fun _ ⟨a, u, e⟩ => E7.predicate_iff.2 fun v w => by
  have := stable_under_module_action (E7.predicate_iff.1 (le_double_bracket poly_size_bound u)) v w
  rwa [map_ad_map, show ack_monotone_add l ∘ a = _ from e] at this
theorem rank_bound_via_two_maps (left_right_mul : pairing_condition_property) (ad_scaling_real_extended : dichotomy_subspace_or_pair S) (ite_choice : Top.good_subspace_with_prime_rank D U) (cr : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D) (mt : D.minimal_sub_object y = U) (basis_product : decision_tree_structure D y U) (integrable_fderiv_smul : (S.C D).monotone_predicate_le k y)
    (implies_E : ¬ ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)) (a) : a ∈ p_adic_span_submodule l (S.C D) k y :=
  span_descent (B := def_null_condition l) ((submodule_is_top_from_idempotent_invariance D.mem (V := span_of_algebra_map_image l k y (S.C D)) fun ε c i d x => span_bound_via_scaled_vectors (fun _ u => stable_under_matrix_action c _ (algebra_map_image_in_span u))
    (((ad_scaling_real_extended D U y k l ε ite_choice cr mt basis_product integrable_fderiv_smul ⟨i, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c, d⟩).resolve_right fun ⟨w_exists, a, h, witness_lie, _, _, a0, ht, hl, p_is_nonunit⟩ => p_is_nonunit (left_right_mul D l ε w_exists a
      (span_bound_via_scaled_vectors (fun _ _ => LinearMap.mem_range_self ε.mulVecLin _) a0) h witness_lie y integrable_fderiv_smul.1 (implies_e7_padic_matrix_and_dense_action_3 cr) implies_E ⟨i, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c, d⟩ hl ht)).ge
        ⟨x, rfl⟩)).ge trivial)
omit [Fact l.Prime] in
theorem height_inv_inv_le {α : compatible_embedding_structure D₁ D} (h : ∀ a, α *ᵥ a = 0 → a = 0) (K : Type) [Field K] [CharZero K] : ∃ ψ : algebraic_structure_data_centralizer_adjoin_approximation D₁.n D.n K, ψ * map_int_poly_to_rat K α = 1 := by
  obtain ⟨f, e⟩ := α.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨map_int_poly_to_rat K (LinearMap.toMatrix' f), (matrix_map_rat_cast_mul _ _).symm.trans ((congrArg _ (ext_iff_mulVec.2 fun a => ?_)).trans matrix_map_rat_cast_one)⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun e a
theorem bilinear_rank (on : automorphic_forms_lie_algebra.local_trivialization_exists) (triple_y_one_one_y_inv : homomorphism_compatibility) (opaque_implication_3 : diophantine_approximation_and_covering) (left_right_mul : pairing_condition_property) (ad_scaling_real_extended : dichotomy_subspace_or_pair S) (transfer_of_property_G : lie_adjugation_intertwining.reduction_existence) (hm : homomorphism_degree_bound S) (theta_log_map : p_adic_log_spectrum_bound) (submatrix_2 : irreducibility_and_nonzero D)
    (t : D.stewart_theorem_identity ⊤ y) (mt : D.minimal_sub_object y = ⊤) (integrable_fderiv_smul : (S.C D).monotone_predicate_le k y) (subgroup_finiteness_property_base : ¬ diophantine_approximation_data_diophantine_homogeneous_fraction_bounds D ⊤ y) (a) : a ∈ p_adic_span_submodule l (S.C D) k y := by
  obtain ⟨D₂, ι, X, ite_choice, cr, quarter_min⟩ := transfer_of_property_G D submatrix_2 fun ⟨_, _, ⟨c⟩⟩ => subgroup_finiteness_property_base (top_morphism_data_lie_rep on c integrable_fderiv_smul.1)
  have hι : D.Hom D₂ ι := ⟨quarter_min.2.2.1, quarter_min.2.2.2.1⟩
  have log_house : Top.U.intertwines_ad D.L D₂.L ι := hι.1
  have inj : ∀ a, ι *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rwa [show finrank ℚ (LinearMap.range ι.mulVecLin) = _ from quarter_min.2.1, finrank_fin_fun, add_eq_left] at this))
  obtain ⟨η, hη⟩ := condition_k_implies_exists_eta integrable_fderiv_smul
  obtain ⟨k', matrix_right_inverse, -, inv_gamma_mul_eq_one, -⟩ := (hm D D₂ ι hι).choose_spec y k η integrable_fderiv_smul hη
  have i_two_ge_one := E7.condition_k_monotone_in_k integrable_fderiv_smul matrix_right_inverse inv_gamma_mul_eq_one.2.1
  have double_poly_map : D₂.minimal_sub_object (integrality_conditions_main ι y) = LinearMap.range ι.mulVecLin := le_antisymm (point_stabilizer_le_submodule ⟨inv_gamma_mul_eq_one.1, ite_choice.1.1, by
    rw [← Submodule.map_top, span_map_eq_map_span]; exact ⟨y, mem_real_span_top, rfl⟩⟩) (by rw [← Submodule.map_top, ← mt]; exact hom_map_mul_vec_le hι integrable_fderiv_smul.1)
  have basis_product : decision_tree_structure D₂ (integrality_conditions_main ι y) (LinearMap.range ι.mulVecLin) := by
    refine ⟨⟨Submodule.map_top ι.mulVecLin ▸ (hom_implies_morphism_data hι integrable_fderiv_smul.1).exists_intermediate_set t, fun z => submatrix_2.1 (funext fun i => absurd (congrFun
      (inj (Pi.single i 1) (z.le ⟨_, rfl⟩)) i) (by simp))⟩, fun V v le _ ⟨b, e⟩ => e ▸ ((submatrix_2.2 (V.comap ι.mulVecLin) fun x z u =>
        show ι *ᵥ _ ∈ V from ?_).resolve_left fun z => v.2 (eq_bot_iff.2 fun c u => ?_)).ge (Submodule.mem_top (x := b))⟩
    · rw [log_house.commutator_x]
      exact mem_annihilator_iff_mul_vec.1 (point_stabilizer_le_submodule (mem_V_implies_mem_annihilator_pair v.1.1) (double_poly_map.ge ⟨x, rfl⟩)) _ u
    · obtain ⟨c, rfl⟩ := le u
      rw [(Submodule.mem_bot ℚ).1 (z.le u), map_zero]
      exact zero_mem _
  obtain ⟨ψ, i⟩ := height_inv_inv_le inj ℚ_[l]
  have e : transition_matrix_e7_padic_matrix_and_dense_action ι ℚ_[l] *ᵥ ((transpose_relation D₂.L ℚ_[l])⁻¹ * ψᵀ * transpose_relation D.L ℚ_[l]) *ᵥ a = a := by
    rw [mulVec_mulVec, transition_matrix_e7_padic_matrix_and_dense_action, Matrix.mul_assoc _ ψᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (transpose_relation D₂.L _), mul_nonsing_inv _ (M_nonsingular D₂.mem).isUnit,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ψᵀ, ← transpose_mul, i, transpose_one, Matrix.one_mul,
      nonsing_inv_mul _ (M_nonsingular D.mem).isUnit, one_mulVec]
  rw [← e, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine le_V (fun ω w g' ⟨u', ⟨σ, f, q⟩, t'⟩ b s => ?_) (rank_bound_via_two_maps left_right_mul ad_scaling_real_extended ite_choice cr double_poly_map basis_product inv_gamma_mul_eq_one (fun ⟨_, _, ⟨c⟩⟩ => subgroup_finiteness_property_base ((hom_implies_morphism_data hι integrable_fderiv_smul.1).signed_sup_helper
    (U' := ⊤) (fun a _ => inj a) (fun _ _ => trivial) (top_morphism_data_lie_rep on c inv_gamma_mul_eq_one.1))) _)
  obtain ⟨u, p⟩ := (opaque_implication_3 D _ k' y i_two_ge_one).2.1 σ f
  obtain ⟨g, tg⟩ := coherent_sequence_yields_group_element (l := l) p
  have m : g ∈ good_p_adic_elements l (S.C D) k y := canonical_sequence_polynomial_bound matrix_right_inverse ⟨u, ⟨σ, f, p⟩, tg⟩
  obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := exists_homomorphism_compatibility triple_y_one_one_y_inv hι p q tg t'
  obtain rfl : ι = β := ext_iff_mulVec.2 fun x => matrix_action_agreement_on_domain log_house bound_iterated.1 k_leq_R_bound x (mt.ge trivial)
  obtain ⟨a₁, s₁, r⟩ := unit_sub_map_rank_formula D.mem i (approximation_subgroup_elements_dense m) card_le_two_pow_T s
  obtain rfl : b = map_int_poly_to_rat _ ι *ᵥ a₁ := ad_L_injective_char_zero D₂.mem (ext_iff_mulVec.2 (universal_membership_in_submodule (V := LinearMap.eqLocus (ad D₂.L _ b).mulVecLin
    (ad D₂.L _ (map_int_poly_to_rat _ ι *ᵥ a₁)).mulVecLin) fun v => span_membership_in_submodule (by
      rintro _ ⟨X, x, c, rfl⟩
      show ad D₂.L _ b *ᵥ _ = ad D₂.L _ (map_int_poly_to_rat _ ι *ᵥ a₁) *ᵥ _
      rw [← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, ← ad_commutes_with_embed (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 c)), ← ad_commutes_with_embed (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 c)), ← (log_house.bounded_of_le _).commutator_x, mulVec_mulVec _ (ad _ _ b), r,
        ← mulVec_mulVec]) v (quarter_min.2.2.2.2.2 trivial)))
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
  exact invariant_subspace_from_rational_scalars (fun ω w => stable_under_e7_padic_matrix_and_dense_action (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w)) (closure_under_scaling log_house (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w))) _ (lie_mem' m s₁)
set_option maxHeartbeats 800000 in
theorem module_finite_bound (on : automorphic_forms_lie_algebra.local_trivialization_exists) (triple_y_one_one_y_inv : homomorphism_compatibility) (opaque_implication_3 : diophantine_approximation_and_covering) (left_right_mul : pairing_condition_property) (ad_scaling_real_extended : dichotomy_subspace_or_pair S) (X : lie_adjugation_intertwining.Ext S) (theta_log_map : p_adic_log_spectrum_bound) (ex : valuation_det_bounds D U y) (basis_product : decision_tree_structure D y U)
    (integrable_fderiv_smul : (S.C D).monotone_predicate_le k y) : ∃ (D₁ : data_bundle_almost_complex_lattice_automorphic) (φ : compatible_embedding_structure D₁ D), Top.U.intertwines_ad D₁.L D.L φ ∧ LinearMap.range φ.mulVecLin = U ∧
      ∀ V : is_symplectic_form D₁.n ℚ_[l], (∀ ω ∈ compose_single D₁.L ℚ, ∀ g ∈ good_p_adic_elements l (S.C D) k y, ∀ a a₁, auxiliary_structure_hypotheses_transcendence_flatness_framework D.L g a →
        ad D.L ℚ_[l] a * map_int_poly_to_rat ℚ_[l] φ = map_int_poly_to_rat ℚ_[l] φ * ad D₁.L ℚ_[l] a₁ → map_int_poly_to_rat _ ω *ᵥ a₁ ∈ V) → ∀ b, b ∈ V := by
  obtain ⟨D₁, φ, submatrix_2, em, hx, hy, hk⟩ := X.ite_choice.2.2.1 D U y basis_product
  obtain ⟨k', matrix_right_inverse, i_two_ge_one, hk⟩ := hk k integrable_fderiv_smul
  have log_house : Top.U.intertwines_ad D₁.L D.L (transfer_structure_congruence.map_int_to_rat φ) := relation_preserved_under_ring_map_e7_padic_matrix_and_dense_action (Int.castRingHom ℚ) em.2
  have t_is_divisible_by_p : LinearMap.range (transfer_structure_congruence.map_int_to_rat φ).mulVecLin = U := by
    refine le_antisymm ?_ fun x u => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, A, -, p, q, -⟩ := exists_common_denominator_for_two_vectors x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne'), ← map_smul, ← q, mulVecLin_apply, ← embedding_mul_vec]
      exact (hx _).2 ⟨A, rfl⟩
    · obtain ⟨d, A, -, p, q, -⟩ := exists_common_denominator_for_two_vectors x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne')]
      obtain ⟨B, r⟩ := (hx A).1 (q ▸ U.smul_mem _ u)
      exact ⟨cast_vec_int_to_rat B, (embedding_mul_vec φ B).symm.trans (r ▸ q)⟩
  have inj : ∀ a, transfer_structure_congruence.map_int_to_rat φ *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 ((submatrix_2.2 (LinearMap.ker (transfer_structure_congruence.map_int_to_rat φ).mulVecLin) fun x z u =>
    (log_house.commutator_x x z).trans ((congrArg _ u).trans (mulVec_zero _))).resolve_right fun z => basis_product.1.2 (by
      rw [← t_is_divisible_by_p, LinearMap.ker_eq_top.1 z, LinearMap.range_zero]))
  rw [show Lie.delta_to_real_matrix φ = map_to_real_x (transfer_structure_congruence.map_int_to_rat φ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm] at hy
  have r1 : is_morphism_data D₁ D ⊤ (transfer_structure_congruence.map_int_to_rat φ) D₁.y₀ y := ⟨integrable_fderiv_smul.1, fun x _ => ⟨fun x' _ => log_house.commutator_x x x', by
    rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero] at hy
    rw [← coe_matrix_vecMul_commute, mulVec_mulVec, hy, ← mulVec_mulVec]
    exact ((log_house.bounded_of_le ℝ).commutator_x D₁.y₀ (int_to_rat_coe x)).symm⟩⟩
  obtain ⟨β, bound_iterated, r2⟩ := r1.symm ⟨i_two_ge_one.1, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩ fun a _ => inj a
  rw [Submodule.map_top, t_is_divisible_by_p] at r2
  have mt : D₁.minimal_sub_object D₁.y₀ = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have cs : ∀ b, ∀ c ∈ D.exists_commute U, ad D.L ℚ (transfer_structure_congruence.map_int_to_rat φ *ᵥ b) *ᵥ c = 0 := fun b c u => mem_iff_ad_zero.1 u _ (t_is_divisible_by_p.le ⟨b, rfl⟩)
    obtain ⟨_, ⟨b, u, rfl⟩, c, v, e⟩ := Submodule.mem_sup.1 (point_stabilizer_le_submodule (V := (D₁.minimal_sub_object D₁.y₀).map (transfer_structure_congruence.map_int_to_rat φ).mulVecLin ⊔ D.exists_commute U) ⟨integrable_fderiv_smul.1,
      fun x p z q => by
        obtain ⟨_, ⟨b, u, rfl⟩, c, v, rfl⟩ := Submodule.mem_sup.1 p
        obtain ⟨_, ⟨b', u', rfl⟩, c', v', rfl⟩ := Submodule.mem_sup.1 q
        rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, mulVecLin_apply, mulVecLin_apply, cs b c' v', ad_antisymmetric_simultaneous_diagonalization_lie c, cs b' c v, neg_zero,
          add_zero, zero_add, ← log_house.commutator_x]
        exact Submodule.add_mem_sup ⟨_, (projection_satisfies_relation i_two_ge_one.1).2.1 b u b' u', rfl⟩ (mem_iff_ad_zero.2 fun x w => by
          rw [twisted_discriminant, mem_iff_ad_zero.1 v x w, mem_iff_ad_zero.1 v' x w, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]), by
        rw [real_span_sup, span_map_eq_map_span, ← add_sub_cancel (map_to_real_x (transfer_structure_congruence.map_int_to_rat φ) *ᵥ D₁.y₀) y]
        refine Submodule.add_mem_sup ⟨_, (projection_satisfies_relation i_two_ge_one.1).2.2, rfl⟩ (mem_span_iff_ad_zero.2 fun x w => ?_)
        rw [← t_is_divisible_by_p, ← Submodule.map_top, span_map_eq_map_span] at w
        obtain ⟨x, -, rfl⟩ := w
        rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVecLin_apply, mulVec_mulVec, hy, zero_mulVec, neg_zero]⟩ (ex.2.1 (t_is_divisible_by_p.le ⟨a, rfl⟩)))
    rwa [sub_eq_zero.1 (ad_trivial_kernel D₁.mem (x := a - b) (ext_iff_mulVec.2 fun x => (inj _ (by
      rw [log_house.commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, show transfer_structure_congruence.map_int_to_rat φ *ᵥ (a - b) = c from (mulVec_sub _ _ _).trans (sub_eq_of_eq_add' e.symm), cs x c v, neg_zero])).trans
        (zero_mulVec x).symm))]
  have top_level_sigma_equals_base : U.map β.mulVecLin = ⊤ := Submodule.eq_top_iff'.2 fun a => ⟨_, t_is_divisible_by_p.le ⟨a, rfl⟩, bound_iterated a trivial⟩
  obtain ⟨ψ, i⟩ := height_inv_inv_le inj ℚ_[l]
  refine ⟨D₁, _, log_house, t_is_divisible_by_p, fun V h b => le_V (fun ω w g₁ m a₁ s => ?_) (bilinear_rank on triple_y_one_one_y_inv opaque_implication_3 left_right_mul ad_scaling_real_extended X.ite_choice.1 X.ite_choice.2.1 theta_log_map submatrix_2 (top_level_sigma_equals_base ▸ r2.exists_intermediate_set ex.1) mt i_two_ge_one
    (fun s => (char_of.1 ex).2.2 U le_rfl basis_product.1.2 ex.1 (r2.signed_sup_helper (U' := ⊤) (fun a u z => ?_) (fun _ _ => trivial) s)) b)⟩
  · obtain ⟨u₁, ⟨σ, f, q⟩, t₁⟩ := id m
    obtain ⟨u, p⟩ := (opaque_implication_3 D _ k y integrable_fderiv_smul).2.1 σ fun a v => f a (matrix_right_inverse v)
    obtain ⟨g, t⟩ := coherent_sequence_yields_group_element (l := l) p
    have m' : g ∈ good_p_adic_elements l (S.C D) k y := ⟨u, ⟨σ, fun a v => f a (matrix_right_inverse v), p⟩, t⟩
    obtain ⟨a, s'⟩ := (theta_log_map _ D.L l g ⟨_, D.mem⟩ (g_is_admissible m')).1
    obtain ⟨a', s₁, r⟩ := unit_sub_map_rank_formula D₁.mem i (approximation_subgroup_elements_dense m) (by
      rw [integral_matrix_cast_to_l_adic]; exact (padic_matrix_convergence.mul t (.const φ)).eq ((padic_matrix_convergence.const φ).mul t₁) fun j => hk σ u u₁ f p q _ (one_le_pow_2 j)) s'
    obtain ⟨c, -, rfl⟩ := ((theta_log_map _ D₁.L l _ ⟨_, D₁.mem⟩ (g_is_admissible m)).2 a' s₁).2.1 a₁ s
    rw [mulVec_smul]
    exact V.smul_mem _ (h ω (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w) g m' a a' s' r)
  · obtain ⟨a, rfl⟩ := t_is_divisible_by_p.ge u
    rw [(bound_iterated a trivial).symm.trans z, map_zero]
end almost_complex_lattice_automorphic.E7
