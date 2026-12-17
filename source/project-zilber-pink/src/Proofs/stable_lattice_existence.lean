import Proofs.graded_sign_involution
import Proofs.cartan_killing_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
open almost_complex_lattice_automorphic.matrix_factorization_inductive (algebraic_conditions algebraic_structure_data_centralizer_adjoin_approximation entries_in_ring digit_weighted_with_piecewise_gamma linear_map_lift trace_sequence good_tuple_structure_polynomial_representation_and_determinant_solvers main_structure_valuation_subgroup_factorization theta_function_properties_trace_identities_and_valuation_bounds kl_pair_conditions OpSubgroupStructure type_one_condition local_data_structure_p_adic_valuation_galois_2 rank_preserving_integrality)
open almost_complex_lattice_automorphic.W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)

section
variable {n r : ℕ} {L : structure_alt_jac n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem gcd_in_span_bound (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {V : Submodule ℂ (vec_2 n ℂ)} (h : ∀ σ, ∀ v ∈ V, S σ v ∈ V) : ∃ U : nat_le_mul_class n, cons_bit U = V := by
  classical
  have lt : ∀ {u v : vec_2 n ℂ} {k}, (∀ i, v i = 0 → u i = 0) → v k ≠ 0 → u k = 0 →
      (Finset.univ.filter fun i => u i ≠ 0).card < (Finset.univ.filter fun i => v i ≠ 0).card := fun {u v k} a b c =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i d => by simpa using mt (a i) (by simpa using d)).2
      ⟨k, by simpa using b, by simpa using c⟩)
  have ex : ∀ v ∈ V, ∀ k, v k ≠ 0 → ∃ w j, le_pow_base_bound w ∈ V ∧ le_pow_base_bound w j = 1 ∧ ∀ i, v i = 0 → le_pow_base_bound w i = 0 := fun v => by
    induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
    subst hn
    intro m k d
    have z : ∀ i, v i = 0 → ((v k)⁻¹ • v) i = 0 := fun i a => by simp [a]
    have o : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ d
    have m' := V.smul_mem (v k)⁻¹ m
    generalize (v k)⁻¹ • v = u at *
    by_cases! c : ∀ ρ i, (S ρ u - u) i = 0
    · choose q hq using fun i => galois_fixed_by_valuation_approximation a2 (c := u i) fun ρ => sub_eq_zero.1 (c ρ i)
      obtain rfl : le_pow_base_bound q = u := funext hq
      exact ⟨q, k, m', o, z⟩
    · obtain ⟨ρ, j, c⟩ := c
      have z' : ∀ i, v i = 0 → (S ρ u - u) i = 0 := fun i a => show ρ (u i) - u i = 0 by simp [z i a]
      obtain ⟨w, j, a, b, e⟩ := ih _ (lt z' d (show ρ (u k) - u k = 0 by simp [o])) _ rfl (sub_mem (h ρ u m') m') j c
      exact ⟨w, j, a, b, fun i f => e i (z' i f)⟩
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨x, a, rfl⟩; exact a)) fun v => ?_⟩
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  intro m
  by_cases! c : ∀ k, v k = 0
  · rw [show v = 0 from funext c]; exact zero_mem _
  obtain ⟨k, c⟩ := c
  obtain ⟨w, j, a, b, e⟩ := ex v m k c
  rw [← sub_add_cancel v (v j • le_pow_base_bound w)]
  exact add_mem (ih _ (lt (k := j) (fun i f => by simp [f, e i f]) (fun f => one_ne_zero (b.symm.trans (e j f))) (by simp [b])) _ rfl
    (sub_mem m (V.smul_mem _ a))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, a, rfl⟩))
theorem principal_element_conditions.witt_unitary_product {e f : Fin r → vec_2 n ℂ} {c : Fin r → ℂ} (t : principal_element_conditions L E A e f c) (cm : matrix_entrywise_bounded_analytic E) (eval_shift_hom : finite_type_cartan_matrix A ∧ 0 < r) (F : good_eta_pair L E e f)
    {J : vec_2 n ℝ} {μ : fixed_weight_structure → Fin r → ℤ} (h : ∀ σ i, B L (unit_conjugate J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : nat_le_mul_class n}
    (s : Lie.Sub L (cons_bit U)) (m : ∀ σ i, S σ (e i) ∈ cons_bit U) (g : ∀ W, (∀ σ, ∀ x ∈ vanishing_propagation L e f, S σ x ∈ W) → cons_bit U ≤ W) :
    ∃ P : root_data_structure L J E A U, P.normalization_structure ∧ P.μ = μ := by
  refine ⟨⟨e, f, c, μ, eval_shift_hom, fun i => ⟨t.e0 i, fun k => ⟨t.spectral_sum_mul_e i k, t.auxiliary_complex_matrix_G_result i k⟩, t.property_embedding_monotone_in_R i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.eval_shifted i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => symmetry_maps_minimal_into_sub w.1 (fun i => ⟨w.2 σ i, by
      rw [t.bounded_moment_condition]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W w_of_EE_identity w_of_WEx_identity σ i j => (F σ).elim
    (fun p => minimal_lie_sub_is_least w_of_EE_identity w_of_WEx_identity (minimal_lie_sub_closed_under_B (t.S_sigma_preserves_span_e_f cm p (e_i_in_minimal_lie_sub i)) (e_i_in_minimal_lie_sub j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : transcendental_witness E σ (.refl ℂ)
  · rcases transcendental_witness.iterate_R_ge_two cm p.symm with k | k
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).congr k]; exact t.h_lift_zmod i j
    · rw [((t.spectral_sum_mul_e i).commutator_x (t.auxiliary_complex_matrix_G_result i)).conj k, show S matrix_conjugate (S (.refl ℂ) (B L (e i) (f i))) = _ from t.coprimality_of_Z_up i, map_neg, LinearMap.neg_apply,
        t.h_lift_zmod, neg_zero]
  · exact t.mapped_G_satisfies_condition F p (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)) (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub j) (f_i_in_minimal_lie_sub j))
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : fixed_weight_structure → ι → ℤ}
  {𝔪 h_move_result : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {U : Finset ι} {t : sq_matrix D.n ℚ} (R : algebraic_conditions D J E h ν 𝔪 ρ) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3)
  (l : OpSubgroupStructure E h ν 𝔪 h_move_result U)
include R a2 l
theorem exists_symmetric_integral_lattice : ∃ (V : nat_le_mul_class D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : root_data_structure D.L J E A V), P.normalization_structure ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ cons_bit V ↔ ∀ σ, ρ (S σ v) ∈ h_move_result) ∧ ∀ x ∈ morphism_data_spectral_diophantine_framework E ρ, ρ x ∈ h_move_result → x ∈ cons_bit V := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary, ⟨main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication⟩, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := l.gen
  choose x x1 c0_prime_bound using fun i => rho_surjective_on_m R (l.submatrix_2.2.1 (secondary_hypotheses_implication i).1)
  choose y one_le_y_x y2 using fun i => rho_surjective_on_m R (l.submatrix_2.2.1 (secondary_hypotheses_implication i).2)
  have t : principal_element_conditions D.L E A x y c := ⟨fun i => (existence_bound_lie_auxiliary i).1, fun i z => (existence_bound_lie_auxiliary i).2.1 (by rw [← c0_prime_bound, z, map_zero]),
    fun i => range_implies R a2 (x1 i) (by rw [c0_prime_bound]; exact (existence_bound_lie_auxiliary i).2.2.1), fun i => range_implies R a2 (one_le_y_x i) (by rw [y2]; exact fun p q => (existence_bound_lie_auxiliary i).2.2.1 q p),
    fun i => rho_injective_on_annihilator R (annihilator_submodule_closed_under_S in_E (x1 i)) (Submodule.smul_mem _ _ (one_le_y_x i)) (rho_shift_from_conjugate_relation R (by
      rw [map_smul, c0_prime_bound, y2, mul_smul_comm]; exact (existence_bound_lie_auxiliary i).2.2.2.1)),
    fun i j => rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [rho_of_bracket R, rho_of_bracket R, map_smul, c0_prime_bound, c0_prime_bound, y2, Int.cast_smul_eq_zsmul]; exact ((existence_bound_lie_auxiliary i).2.2.2.2.2 j).2),
    fun i j d => rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R _ (one_le_y_x j)) (zero_mem _) (by rw [rho_of_bracket R, c0_prime_bound, y2, (((existence_bound_lie_auxiliary i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ transcendental_witness E σ (.refl ℂ) → ∀ u ∈ morphism_data_spectral_diophantine_framework E ρ, ∀ v ∈ morphism_data_spectral_diophantine_framework E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R _ b) (zero_mem _) (by rw [rho_of_bracket R, (mem_annihilator_submodule_iff.1 a σ).resolve_left p]; simp)
  have block_extract_lower_right : Lie.Sub D.L (h_move_result.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [commutator_x, R.lie]; exact main_hypotheses_implication_lie_lattice_entry_bounds _ a _ b)
  have w_of_EE_identity : vanishing_propagation D.L x y ≤ morphism_data_spectral_diophantine_framework E ρ := minimal_lie_sub_is_least (fun u _ v b => annihilator_submodule_closed_under_bracket R u b) fun i => ⟨x1 i, one_le_y_x i⟩
  have w_of_WEx_identity : vanishing_propagation D.L x y ≤ h_move_result.comap ρ := minimal_lie_sub_is_least block_extract_lower_right fun i => ⟨Submodule.mem_comap.2 (by rw [c0_prime_bound]; exact (secondary_hypotheses_implication i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (secondary_hypotheses_implication i).2)⟩
  have W_cubed_zero : ∀ u ∈ morphism_data_spectral_diophantine_framework E ρ, ρ u ∈ h_move_result → u ∈ vanishing_propagation D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain (a := (vanishing_propagation D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, minimal_lie_sub_closed_under_B a b, rho_of_bracket R u v⟩, fun i => ⟨⟨_, e_i_in_minimal_lie_sub i, c0_prime_bound i⟩, _, f_i_in_minimal_lie_sub i, y2 i⟩⟩ b
    rwa [← rho_injective_on_annihilator R (w_of_EE_identity c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : fixed_weight_structure, (h_move_result.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ h_move_result := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := gcd_in_span_bound a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have W_Ex_zero_if_EE_eigen : ∀ u ∈ vanishing_propagation D.L x y, u ∈ cons_bit V := fun u a => (mv u).2 fun σ => (mem_annihilator_submodule_iff.1 (w_of_EE_identity a) σ).elim (fun p => w_of_WEx_identity (t.S_sigma_preserves_span_e_f cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl⟩ := t.witt_unitary_product cm ⟨⟨t.two, fun i j d => (((existence_bound_lie_auxiliary i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, analytic_zeta_polynomial_dependence_result⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (one_le_y_x j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← s_symm_inverse_left σ (unit_conjugate J), ← s_preserves_b, rho_injective_on_annihilator R (annihilator_submodule_closed_under_bracket R (S σ.symm (unit_conjugate J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.eigenvalue_equation_for_P_e σ _).trans (by
        rw [map_smul, c0_prime_bound, (existence_bound_lie_auxiliary i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), s_smul_compat, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => comap_lie_sub_of_symmetry block_extract_lower_right σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => linear_map_preserves_set σ _ (W_Ex_zero_if_EE_eigen _ (e_i_in_minimal_lie_sub i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := finite_transversal_decomposition R
      choose u u1 double_submodule_via_product using fun σ : fixed_weight_structure => rho_surjective_on_m R (R.ran (S σ.symm v))
      rw [exists_ring_hom_R_to_H R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (W_cubed_zero _ (u1 σ) (by rw [double_submodule_via_product]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := rho_zero_implies_shifted_zero R p (x := S σ.symm v - u σ) (by rw [map_sub, double_submodule_via_product, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← s_composition τ σ, s_symm_inverse_left] at this
  exact ⟨V, r, A, P, p1, g2, g1, integer_null_vector_existence_result, mv, fun u a b => W_Ex_zero_if_EE_eigen u (W_cubed_zero u a b)⟩
omit a2 in
theorem coset_equals (a : local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence U) t) (i : D.matroid_isomorphism D t) (j : integrality_conditions_main t J = J) {V : nat_le_mul_class D.n} (mv : ∀ v, v ∈ cons_bit V ↔ ∀ σ, ρ (S σ v) ∈ h_move_result)
    (s : Lie.Sub D.L (cons_bit V)) (excluded_index : ∀ v ∈ cons_bit V, B D.L (unit_conjugate J) v ∈ cons_bit V) : {x ∈ affine_set D.L J | x - J ∈ real_span_lie V} = W.symplectic_structure D (over_morphism_component_properties t) := by
  have left_kernel_of_one_minus_eps := X_mem_domain_of_L R.mem.1
  have hb : parabolic_automorphism_structure D.L (over_morphism_component_properties t) := Top.U.intertwines_ad.bounded_of_le ℝ i.2.2.1
  replace j : over_morphism_component_properties t *ᵥ J = J := j
  rw [W.symplectic_structure, ← on_X_is_X R.mem.1]
  refine Set.ext fun x => and_congr_right fun b => ⟨fun c => ?_, fun c => ?_⟩
  · rw [← sub_left_inj (a := J)]
    refine ((congrArg _ j.symm).trans (mulVec_sub _ _ _).symm).trans (real_embed_injective ((map_mulVec_2 t _).trans (exists_ring_hom_R_to_H R fun σ => ?_)))
    rw [S_commutes_with_scalar_mult, ← mul_one (ρ _), ← l.first_coord_increases.inv.1, ← mul_assoc, a, commutation_equivalence.2 (l.submatrix_2.2.2 _ ((mv _).1 (maps_into_submodule.2 c) σ)), mul_assoc, l.first_coord_increases.inv.1,
      mul_one]
  obtain ⟨v, d, rfl⟩ := (complexify_cone_eq_image left_kernel_of_one_minus_eps).1.le b
  have e : over_morphism_component_properties t *ᵥ v = v := (ad_stability_submodule_membership left_kernel_of_one_minus_eps d (U := LinearMap.eqLocus (over_morphism_component_properties t).mulVecLin .id) (fun u (f : over_morphism_component_properties t *ᵥ u = u) w
    (g : over_morphism_component_properties t *ᵥ w = w) => (hb.commutator_x u w).trans (by rw [f, g]; rfl)) fun w (g : over_morphism_component_properties t *ᵥ w = w) => (hb.commutator_x J w).trans
    (by rw [j, g]; rfl)).1 (show over_morphism_component_properties t *ᵥ (real_to_complex D.L J v - J) = real_to_complex D.L J v - J by rw [mulVec_sub, c, j])
  refine (ad_stability_submodule_membership left_kernel_of_one_minus_eps d (fun u f w g => maps_into_submodule.1 (by rw [commutator_x, real_embed_preserves_ad]; exact s _ (maps_into_submodule.2 f) _ (maps_into_submodule.2 g))) fun w g =>
    maps_into_submodule.1 (by rw [real_embed_preserves_ad]; exact excluded_index _ (maps_into_submodule.2 g))).2 (maps_into_submodule.1 ((mv _).2 fun σ =>
      l.tag_of σ.symm _ (R.ran _) (eigenvector_implies_condition R d.1 σ.symm) (commutation_equivalence.1 ?_)))
  rw [← a, ← S_commutes_with_scalar_mult, ← map_mulVec_2, show integrality_conditions_main t v = v from e]
omit R l
theorem sub_2 : rank_preserving_integrality := fun D J E ι _ _ h ν 𝔪 ρ R h_move_result U t l a i j f_preserves_bound => by
  have left_kernel_of_one_minus_eps := X_mem_domain_of_L R.mem.1
  obtain ⟨V, r, A, P, p1, p2, two_pow_le_ack_three, ⟨σ₀, pow_four_le_two_pow⟩, mv, p_lifts_to_ring⟩ := exists_symmetric_integral_lattice R a2 l
  obtain ⟨m, L', φ, J', h', ⟨-, z, -, im, ⟨q, q0, hq⟩, P', e1, e2⟩, inj, hm, hj, t_is_divisible_by_p⟩ := lattice_reduction_main_polarization_weight_structure left_kernel_of_one_minus_eps P
  obtain ⟨α, matrix_right_inverse, matrix_left_inverse⟩ : ∃ α : Matrix (Fin D.n) (Fin m) ℚ, complex_exponential_at_rational φ = map_ofReal_formula α ∧ delta_to_real_matrix φ = map_to_real_x α := ⟨φ.map Int.cast,
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
  rw [matrix_right_inverse] at inj hm hj t_is_divisible_by_p
  rw [matrix_left_inverse] at z im hq
  have three_p_pow_j_pos : J' ∈ affine_set L' J' := mem_connectedComponentIn h'
  have R' : algebraic_conditions ⟨m, L', J', h'⟩ J' E h ν h_move_result (ρ ∘ₗ (map_ofReal_formula α).mulVecLin) := ⟨⟨three_p_pow_j_pos, R.mem.2.1, l.submatrix_2.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (rho_of_bracket R _ _), fun k => E_implies R (x := map_ofReal_formula α *ᵥ Pi.single k 1) (by
      rw [← one_integral_extension_automorphism, ← commutes_with_scalar_mult_polarization_weight_structure_2]; exact preserves_polarization_weight_structure _), fun x => by have := anti_schur_for_representation R (map_ofReal_formula α *ᵥ x); rwa [S_commutes_with_scalar_mult] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (S_commutes_with_scalar_mult α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((t_is_divisible_by_p _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := rho_surjective_on_m R (l.submatrix_2.2.1 b)
      obtain ⟨x, rfl⟩ := (t_is_divisible_by_p x).1 (p_lifts_to_ring x c b)
      exact ⟨x, rfl, fun σ => (mem_annihilator_submodule_iff.1 c σ).imp_right (congrArg ρ (S_commutes_with_scalar_mult α σ x)).symm.trans⟩, fun σ x => by
      have := rho_of_bracket_symm_action R σ (map_ofReal_formula α *ᵥ S σ x)
      rwa [← hj, S_commutes_with_scalar_mult, S_commutes_with_scalar_mult, s_preserves_b, s_symm_inverse_right] at this⟩
  have iterated_power_tower_bounded_height_finiteness : ∀ (ω : sq_matrix D.n ℚ) (ω' : sq_matrix m ℚ) (f : ℂ), (∀ x, ρ (map_ofReal_formula ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (map_ofReal_formula α *ᵥ map_ofReal_formula ω' *ᵥ x) = f • ρ (map_ofReal_formula α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => map_q_matrix_injective (exists_ring_hom_R_to_H R fun σ => by simp only [← mulVec_mulVec, commutes_with_scalar_mult_polarization_weight_structure_2, S_commutes_with_scalar_mult, b, c])
  have qs : ∀ {k} (q : ℚ) (x : vec_2 k ℂ), map_ofReal_formula (q • 1 : sq_matrix k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linear_map_extension_from_reals (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (commutes_with_scalar_mult_polarization_weight_structure_2 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨⟨m, L', J', h'⟩, α, J - integrality_conditions_main α J', J', ⟨⟨⟨fun (b : J' = 0) => pow_four_le_two_pow (funext fun k => ?_), (Top.U.separating_polynomial_existence_for_L P' h').2⟩,
    (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => map_q_matrix_injective (inj ((commutes_with_scalar_mult_polarization_weight_structure_2 α x).symm.trans
      ((congrArg le_pow_base_bound e).trans (commutes_with_scalar_mult_polarization_weight_structure_2 α y))))).trans (Module.finrank_fin_fun ℚ), fun x => ⟨ext_iff_mulVec.2 fun y => map_q_matrix_injective (by
        simp only [← mulVec_mulVec, rational_ad_mul_compat_complex, commutes_with_scalar_mult_polarization_weight_structure_2 α, hm]), by rw [← coe_matrix_vecMul_commute, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (coset_equals R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, add_sub_cancel _ _, ?_,
    ⟨J', three_p_pow_j_pos, E, r, A, P', R.mem.2.1, e2 p1, p2, two_pow_le_ack_three⟩, R'⟩
  · refine integer_scalar_injective (x := S σ₀ (P'.e k)) ?_ (s_nonzero_preservation ((three_way_shifted_sum P').e0 k))
    rw [← e1, ← eigenvalue_equation_for_P_e, show unit_conjugate J' = 0 from congrArg unit_conjugate b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (t_is_divisible_by_p v).1 b
    exact (t_is_divisible_by_p _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := self_adjoint_element_realizes_action R b
    exact (self_adjoint_in_E_is_integral R' a2 c d).imp fun ω' g => ⟨g.1, iterated_power_tower_bounded_height_finiteness ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := self_adjoint_element_realizes_action R' b
    exact (self_adjoint_in_E_is_integral R a2 c d).imp fun ω' g => ⟨g.1, iterated_power_tower_bounded_height_finiteness ω' ω f g.2 e⟩
  · simpa [mul_apply, transpose_relation, map_to_real_x, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := f_preserves_bound
    obtain ⟨f, c, d, e⟩ := self_adjoint_element_realizes_action R b
    obtain ⟨v, boolean_component_weight⟩ := rho_nonzero_on_v R'
    refine (self_adjoint_in_E_is_integral R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => map_q_matrix_injective (exists_ring_hom_R_to_H R fun σ => ?_))⟩
    have := g.2 (le_pow_base_bound v)
    rw [u, qs, map_smul] at this
    rw [commutes_with_scalar_mult_polarization_weight_structure_2, commutes_with_scalar_mult_polarization_weight_structure_2, S_commutes_with_scalar_mult, S_commutes_with_scalar_mult, e, qs, map_smul, smul_left_injective ℂ boolean_component_weight this]

end almost_complex_lattice_automorphic.LT.A
