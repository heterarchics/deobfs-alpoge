import Proofs.approx_preservation
import Proofs.lie_alg_rep_diagonalization

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive.S
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.M
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element height_growth_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs)
open LT.A (fixed_weight_structure transcendental_witness)
open Top.U (p_adic_val map_int_poly_to_rat)
open fast_growing_bounds_algebraic.basis_existence_decomposition (separable_property bounded_coefficient_growth sc_algebraic_structure_property bounded_by_power_of_scheme smooth_implies_smooth_alt r_le_f_r f_preserves_bound iterate_preserves_bound up k_leq_R_bound limit_coordinate_one algebraic_element_preserved_forward height_of_map_injective height_mul_basis_existence_decomposition height_sub_basis_existence_decomposition height_neg_basis_existence_decomposition height_finset_prod_basis_existence_decomposition height_dot_product strong_pred_mul_left sup_norm_finset_sum_matrix adjoint_mult_preserves_integrality property_iff diag_bound_mono)
open fast_growing_bounds_algebraic.basis_existence_decomposition.approximation_preservation_maps
open fast_growing_bounds_algebraic.tower_exp_and_integral_bounds (denominator_monotone zero_bounded_tower_exp_and_integral_bounds alpha_k_is_integer property_preserved_under_inverse mv_poly_height_bound_mono)
variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : filtration_structure_filtration_weight_decomposition} {𝔉 𝔊 : ℕ → ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem construct_rho_representation {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.root_data_structure D.L J E A ⊤) {ϖ s col} (left_kernel_of_one_minus_eps : J ∈ D.X) (cm : Lie.matrix_entrywise_bounded_analytic E) (triple_y_one_one_y_inv : P.normalization_structure)
    (w : cartan_positive_definite_data A ϖ s col) : ∃ ρ, algebraic_conditions D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ) ρ ∧
      ((∀ i, ρ (P.e i) = intertwining_data_cone_pullback_descent s i ∧ ρ (P.f i) = (intertwining_data_cone_pullback_descent s i)ᵀ) ∧ ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) ∧
      (∀ σ, ∃ q : ℚ, filter_add_step ρ σ (unit_conjugate J) = diagonal fun p : s => I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ))) ∧ ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ σ,
        (filter_add_step ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i) * filter_add_step ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i)).trace =
          @ite _ (transcendental_witness E σ.symm (.refl ℂ)) (Classical.dec _) N 0 := by
  have pt : J ∈ special_mu_set D.L := connectedComponentIn_subset _ _ left_kernel_of_one_minus_eps
  have : LieAlgebra.IsKilling ℂ (G D.L) := LT.membership_implies_lie_property D.L ℂ pt
  have d := nonsingular_implies_nonzero_det P.eval_shift_hom.1
  have r' := shift_matrices_form_representation w.two w.neg w.zeta_norm_bounds w.extract_witness_from_existential_bounded_field_degree_framework
  have top := bounded_commuting_family.top P pt cm
  obtain ⟨sf, nat_literal_bound⟩ : _ ∧ projection_pair_data (L := G D.L) A P.e P.f := bounded_commuting_family.nat_literal_bound P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ', h_extension_4, val', z'⟩ := nat_literal_bound.lie_rep_extension_with_vanishing d w.two ne r' shift_matrix_hermitian_eq_transpose top
  have idempotent_commutes_with_ad : ∀ i, def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) = intertwining_data_cone_pullback_descent s i := fun i => Matrix.ext w.col_vector_single_entry
  have sk := ad_L_anticommutes_with (star_linear_map D.L) star_preserves_lie_bracket star_involutive_2 (fun i => (P.mem i).2.2) top h_extension_4 val' z' sf
  have proj_second_component := fun x => equiv_extension_pointwise_iff (x := x) top h_extension_4 val' nat_literal_bound r' d w.two ne fun i => idempotent_commutes_with_ad i ▸ w.col_vector_single_nonzero i
  have dq := fun σ : fixed_weight_structure => sup_of_scaled_elements (L := G D.L) (x := σ.symm ∘ unit_conjugate J) h_extension_4 val' z' nat_literal_bound d (shift_matrix_commutator_diagonal w.two w.zeta_norm_bounds w.extract_witness_from_existential_bounded_field_degree_framework) (γ := σ.symm I) (μ := P.μ σ)
    fun i => ⟨(eigenvector_transfer_under_star (P.eigenvalue_equation_for_P_e σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (eigenvector_transfer_under_star (bounded_commuting_family.unit_factor_of_two P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  have vector_x : ∀ σ : fixed_weight_structure, transcendental_witness E σ (.refl ℂ) ∨ ∀ i, ρ' (σ ∘ P.e i) = 0 ∧ ρ' (σ ∘ P.f i) = 0 := fun σ => (triple_y_one_one_y_inv σ).imp_right fun u i =>
    ⟨z' _ (u i), (smul_eq_zero.1 ((ρ'.map_smul _ _).symm.trans ((congrArg ρ' (bounded_commuting_family.property_embedding_monotone_in_R P cm σ i).symm).trans (z' _ (star_preserves_orthogonal (star_linear_map D.L) star_preserves_lie_bracket
      star_involutive_2 (fun i => (P.mem i).2.2) sf (u i)))))).resolve_left ((bounded_commuting_family.nat_literal_bound P cm σ).1 i).1⟩
  have l := w.orbit_is_least_element (I := Finset.univ)
  have ran := all top ((factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ).comap ρ') fun x u => Submodule.mem_comap.2 (by rw [z' x u]; exact zero_mem _)
  obtain ⟨ρ, rfl⟩ : ∃ ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation s, ρ = ρ' := ⟨_, rfl⟩
  have lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := h_extension_4
  have val : ∀ i, ρ (P.e i) = intertwining_data_cone_pullback_descent s i ∧ ρ (P.f i) = (intertwining_data_cone_pullback_descent s i)ᵀ := val'
  replace vector_x : ∀ σ : fixed_weight_structure, _ ∨ ∀ i, ρ (σ ∘ P.e i) = 0 ∧ ρ (σ ∘ P.f i) = 0 := vector_x
  replace dq : ∀ σ : fixed_weight_structure, ∃ q : ℚ, ρ (σ.symm ∘ unit_conjugate J) = diagonal fun p : s => σ.symm I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ)) := dq
  have m0 : ∀ i, ρ (P.e i) ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ ∧ ρ (P.f i) ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ := fun i => by
    rw [(val i).1, (val i).2, ← idempotent_commutes_with_ad]; exact l.1.2 i (Finset.mem_univ i)
  have m1 : ∀ y x, ρ y ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ → ρ x ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ →
      ρ (ad D.L ℂ y *ᵥ x) ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col Finset.univ := fun y x u v => by rw [lie]; exact l.1.1 _ u _ v
  have E_in_algebra : ∀ i p q, intertwining_data_cone_pullback_descent s i p q ∈ E := fun i p q => by rw [intertwining_data_cone_pullback_descent, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let V : Submodule ℂ (vec_2 D.n ℂ) := ⨅ (σ : fixed_weight_structure) (_ : ¬ transcendental_witness E σ (.refl ℂ)), (LinearMap.ker ρ).comap (LT.A.S σ)
  have hV : ∀ x, x ∈ V ↔ ∀ σ, transcendental_witness E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0 := fun x => by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]; rfl
  refine ⟨ρ, ⟨⟨left_kernel_of_one_minus_eps, cm, w.submatrix_2 w.con, fun p => ⟨prod_mem fun i _ => zpow_mem (inv_mem (neg_mem (bounded_commuting_family.c_i_in_E P cm i))) _, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 (sf i).1))⟩⟩, lie, matrix_entry_in_integral_closure ρ lie (fun i =>
    ⟨(P.mem i).2.1, by rw [(val i).1]; exact E_in_algebra i, by rw [(val i).2]; exact fun p q => E_in_algebra i q p⟩) z' top, sk, fun x b => ad_trivial_kernel pt (ext_of_mulVec_single
    fun l => (bounded_commuting_family.gen P (LinearMap.ker (ad D.L ℂ x).mulVecLin) (fun x u y v => ?_) (fun σ i => ?_) _).trans (zero_mulVec _).symm),
    ran m0 fun i x u => ⟨(m1 _ x (m0 i).1 u :), (m1 _ x (m0 i).2 u :)⟩, fun X u => (mem_lowerBounds.1 l.2 (V.map ρ) ⟨?_, fun i _ => ⟨⟨_, (hV _).2 fun σ => (vector_x σ).imp_right fun y =>
    (y i).1, (val i).1.trans (idempotent_commutes_with_ad i).symm⟩, _, (hV _).2 fun σ => (vector_x σ).imp_right fun y => (y i).2, (val i).2.trans
    (congrArg _ (idempotent_commutes_with_ad i).symm)⟩⟩ u).imp fun x y =>
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, ⟨val, fun x u => z' x u⟩, fun σ => (dq σ).imp fun q e => by simp [filter_add_step, e, mapMatrix_diagonal], fun i => ?_⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [Lie.commutator_x, twisted_discriminant, u, v, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad D.L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : vec_2 D.n ℂ) := congrArg (fun w : vec_2 D.n ℂ => σ ∘ w) (proj_second_component _ (b σ.symm) i).1
    rwa [star_commutes_with_ad_mul_vec, star_left_inverse, Q_times_opaque_zero_le_J] at this
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, (hV _).2 fun σ => ((hV y).1 v σ).imp_right fun u => by rw [star_commutes_with_ad_mul_vec, lie, u]; simp, lie x y⟩
  · obtain ⟨q, e⟩ := dq σ
    ext p p'
    simp only [lie, e, digit_weighted_with_piecewise_gamma, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  obtain ⟨p, p1, p2⟩ := w.exists_weight_one i
  refine ⟨∑ p : s, (wt A ϖ p i).natAbs ^ 2, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨p, p1⟩, Finset.mem_univ _, by simp [p2]⟩,
    fun σ => ?_⟩
  have H : ρ (ad D.L ℂ (P.e i) *ᵥ P.f i) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by
    rw [lie, (val i).1, (val i).2]; exact shift_matrix_commutator_diagonal w.two w.zeta_norm_bounds w.extract_witness_from_existential_bounded_field_degree_framework i
  have residue_field_alg_instance : LT.A.monotone_predicate_le E (LT.A.B D.L (P.e i) (P.f i)) := .commutator_x (fun k => ((P.mem i).2.1 k).1) fun k => ((P.mem i).2.1 k).2
  rw [filter_add_step, ← map_mul, mapMatrix_trace]
  split_ifs with u
  · rw [← map_natCast σ, ← Int.cast_natCast]
    rcases u.symm.iterate_R_ge_two cm with y | y
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = ad D.L ℂ (P.e i) *ᵥ P.f i from residue_field_alg_instance.congr y, H]; simp [pow_two]
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = -(ad D.L ℂ (P.e i) *ᵥ P.f i) from
        (residue_field_alg_instance.conj y).trans ((LT.A.three_way_shifted_sum P).coprimality_of_Z_up i), map_neg, neg_mul_neg, H]
      simp [pow_two]
  · rw [star_commutes_with_ad_mul_vec, lie, ((vector_x _).resolve_left u i).1]; simp
theorem bound_rho_single {r N₀ : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.root_data_structure D.L J E A ⊤) {s : Finset (integer_vector r)} (left_kernel_of_one_minus_eps : J ∈ D.X) (cm : Lie.matrix_entrywise_bounded_analytic E)
    (g₀ : fast_growing_bounds_algebraic.fast_growing_structure 𝔉) (ln : bounded_coefficient_growth 𝔉) (sl : fast_growing_bounds_algebraic.basis_existence_decomposition.bounded_by_s_class N₀ D.L) (sp : fast_growing_bounds_algebraic.basis_existence_decomposition.multiplicative_submultiplicative N₀ P) (ci : Fintype.card s ≤ N₀) {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation s}
    (lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (indicator_index : (∀ i, ρ (P.e i) = intertwining_data_cone_pullback_descent s i ∧ ρ (P.f i) = (intertwining_data_cone_pullback_descent s i)ᵀ) ∧
      ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) (k) : fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (𝔉^[7] N₀) (ρ (Pi.single k 1)) := by
  have l := fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 0 2
  have B := iterate_preserves_bound g₀ sl.1 2
  have e : ∀ i, fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (𝔉^[2] N₀) (intertwining_data_cone_pullback_descent s i) := fun i p q => by
    rw [intertwining_data_cone_pullback_descent, of_apply]; split_ifs; exacts [limit_coordinate_one B, zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound B)]
  refine t_pow_r_eq g₀ ln (ci.trans l) (sl.mono l) lie (fun W u => ?_) k
  have u1 := fun i => u _ ((sp.2 i).1.mono l) ((indicator_index.1 i).1.symm ▸ e i)
  have double_submodule_via_product := fun i => u _ ((sp.2 i).2.mono l) (by rw [(indicator_index.1 i).2]; exact fun p q => e i q p)
  have v : ∀ x : vec_2 D.n ℂ, (of fun (i : (Fin r ⊕ Fin r) × Fin D.n) j => ad D.L ℂ (i.1.elim P.e P.f) i.2 j) *ᵥ x = 0 ↔
      ∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0 := fun x => by
    have a : ∀ y, ad D.L ℂ x *ᵥ y = 0 ↔ ad D.L ℂ y *ᵥ x = 0 := fun y => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    simp only [a]
    exact ⟨fun h i => ⟨funext fun j => congrFun h (.inl i, j), funext fun j => congrFun h (.inr i, j)⟩, fun h => funext fun ⟨i, j⟩ => by
      cases i; exacts [congrFun (h _).1 j, congrFun (h _).2 j]⟩
  have z : ∀ x : vec_2 D.n ℂ, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → x ∈ W := fun x y => Submodule.span_le.2
    (fun y p => (u y p.2.1 (by rw [indicator_index.2 y ((v y).1 p.1)]; exact fun _ _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound B))).1)
    (((ln _ _ _ _ 0 ⊤ (f_preserves_bound g₀ sl.1) ((Fintype.card_fin _).trans_le (sl.2.1.trans (r_le_f_r g₀ N₀))) (fun ⟨i, j⟩ k => by
      cases i; exacts [adjoint_mult_preserves_integrality g₀ sl (sp.2 _).1 j k, adjoint_mult_preserves_integrality g₀ sl (sp.2 _).2 j k]) fun _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (f_preserves_bound g₀ sl.1))).1 fun _ =>
      ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).1 x ((v x).2 y))
  exact all (L := G D.L) (bounded_commuting_family.top P (connectedComponentIn_subset _ _ left_kernel_of_one_minus_eps) cm) W z (fun i => ⟨(u1 i).1, (double_submodule_via_product i).1⟩)
    fun i x y => ⟨(u1 i).2 x y, (double_submodule_via_product i).2 x y⟩
theorem derive_lie_rep_solution (hg : separable_property 𝔉 𝔊) (ln : bounded_coefficient_growth 𝔉) (normal_basis_exists : sc_algebraic_structure_property 𝔉) (linear_form_in_ideal : bounded_by_power_of_scheme 𝔉) (fs : smooth_implies_smooth_alt) (lv : theta_abelian_variety_heights) : fast_growing_bounds_algebraic.basis_existence_decomposition.def_main_existence_statement 𝔊 :=
    fun D N₀ J E r A P ϖ s col n sd sp monomial_inverse_map lw valuation_sum_fn left_kernel_of_one_minus_eps cm triple_y_one_one_y_inv w hn => by
  classical
  have pt : J ∈ special_mu_set D.L := connectedComponentIn_subset _ _ left_kernel_of_one_minus_eps
  have := cm.1
  have cr : ∀ (σ : fixed_weight_structure) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((bounded_commuting_family.nat_literal_bound P cm σ).1 i).2.1]
  obtain ⟨ρ, R, indicator_index, dq, diagonal_torus_element_root_group_frobenius⟩ := construct_rho_representation P left_kernel_of_one_minus_eps cm triple_y_one_one_y_inv w
  choose q dq using dq
  have g₀ := hg.1
  have B := iterate_preserves_bound g₀ sd.1
  have l := fun k => fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 0 k k.zero_le
  have ci : Fintype.card s ≤ N₀ := (Fintype.card_coe s).trans_le monomial_inverse_map
  obtain ⟨-, -, ⟨K, determinant_nat_abs, preserves_mem, bound_composed⟩, -, K_difference_in_span⟩ := normal_basis_exists N₀ E sd.1 sp.1
  obtain ⟨m, lm, β, γ, f, sβ⟩ : ∃ m ≤ 𝔉^[2] N₀, ∃ β : Matrix s (Fin m) ℂ, ∃ γ, LT.M.period_domain_seminorm_axiom_bundle β γ K ∧ fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (𝔉^[1] N₀) β :=
    let ⟨β, γ, f, u, _⟩ := fs _ E K s (B 1) preserves_mem bound_composed
    ⟨_, (Fintype.card_prod _ _).trans_le (product_bound_by_F g₀ (B 1) (ci.trans (l 1)) ((Fintype.card_fin _).trans_le determinant_nat_abs)), β, γ, f, u⟩
  have st := fun a => LT.A.star_mem_x cm (a := a)
  obtain ⟨α, a1, sα, a2, a3⟩ := (K_difference_in_span cm).2.1
  obtain ⟨F, _, hF⟩ := exists_real_form E
  obtain ⟨K'⟩ := nonempty_finite_dim_rational_structure F
  have re : ∀ σ : fixed_weight_structure, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, sum_x_coords, c0_prime_bound⟩ := (normal_basis_exists _ F (B 1) ((K_difference_in_span cm).1 F hF)).2.2.2.1 K' (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) (fun t => re _)
    fun t => mul_ne_zero
    (neg_ne_zero.2 fun u => cm.2.1.elim fun b y => y.2 (conj_eq_iff_im.1 ((K'.s t).injective ((cm.2.2 _ b y.1).2.trans
      (a3 (conjugate_tau _) _ (conj_eq_iff_im.2 u) b y.1))))) (zpow_ne_zero _ (by norm_num))
  have x_i_in_e := (hF x).1 x1
  have hE := fun p => (R.mem.2.2.2 p).1
  obtain ⟨ψ, hψ⟩ := K.galois_sum_is_rational (matrix_product_in_E (matrix_product_in_E (M := βᴴ) (fun p q => st _ (f.graded_alg_hom_iterated q p)) (N := diagonal ((α * x) • fun p : s =>
    ∏ i, (-P.c i)⁻¹ ^ p.1 i)) fun p q => by
      rw [diagonal_apply]; split_ifs; exacts [mul_mem (mul_mem a1 x_i_in_e.1) (hE p), zero_mem _]) f.graded_alg_hom_iterated)
  obtain ⟨a, ha⟩ := f.exists_rational_commutant (X := α • 1) fun p q => mul_mem a1 (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
  choose ϱ h_kernel_cond using fun k => f.exists_rational_commutant (R.matrix_eq_entrywise k)
  have map_to_real_x := quadratic_form_representation h_kernel_cond
  have d0 : ∀ σ, I * (2 * n σ + 1 - 2 * q σ : ℝ) = I * (2 * n σ + 1) - 2 * filter_add_step ρ σ (unit_conjugate J) ⟨0, w.z.1⟩ ⟨0, w.z.1⟩ := fun σ => by
    rw [dq]; simp; ring
  obtain ⟨z, zeta_first_n_coords⟩ := f.exists_real_coefficient (X := fun σ => (I * (2 * n σ + 1 - 2 * q σ : ℝ)) • 1) (fun σ τ e => by
    rw [d0, d0, (hn τ σ).1 e, f.fromBlocks_2 (map_to_real_x _) σ, f.fromBlocks_2 (map_to_real_x _) τ, map_eq_on_E f.graded_alg_hom_iterated e, map_eq_on_E f.entropy_bound_m e]) fun σ => by
    rw [d0, d0, (hn σ (conjugate_tau σ)).2 fun _ _ => rfl, f.exp_action_on_X (show Q β (fun σ => filter_add_step ρ σ (unit_conjugate J)) (real_cast_bound_at_level (∑ k, J k • over_morphism_component_properties (ϱ k))) by
      rw [approx_sum_type_extend]; exact map_to_real_x _) σ, map_star_one_smul]
    simp only [map_apply, star_sub, star_mul', star_add, star_star, star_ofNat, star_intCast, star_one,
      show star I = -I from conj_I]
    congr 1; push_cast; ring
  have h_eta_ne_one : ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) ∈ E := fun i => Set.mem_of_eq_of_mem (cr (.refl ℂ) i) (inv_mem (neg_mem (bounded_commuting_family.c_i_in_E P cm i)))
  obtain ⟨left_right_mul, sc, -, h_sum_identity⟩ := linear_form_in_ideal D N₀ J E r A ⊤ P (property_iff.1 sd).1 left_kernel_of_one_minus_eps cm sp
  replace h_sum_identity := h_sum_identity mem_real_span_top
  have h_vanishing_height := bound_rho_single P left_kernel_of_one_minus_eps cm g₀ ln (property_iff.1 sd).1 sp ci R.lie indicator_index
  have sh : fast_growing_bounds_algebraic.basis_existence_decomposition.vector_weight_support (𝔉^[4] N₀) fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i := fun p => height_finset_prod_basis_existence_decomposition (F := 𝔉) g₀ (B 3)
    ((Finset.card_fin r).trans_le ((left_right_mul.trans sd.2.1.1).trans (l 3))) fun i _ =>
      integer_power (F := 𝔉) g₀ (B 2) (property_preserved_under_inverse (height_neg_basis_existence_decomposition (F := 𝔉) g₀ (B 1) (sc i))) ((lw _ p.2 i).trans (Int.ofNat_le.2 (l 2)))
  have h_cont_diff_residual : fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds (𝔉^[8] N₀) (ψ.map (Rat.cast : ℚ → ℂ)) := by
    rw [hψ]
    exact sup_norm_finset_sum_matrix (F := 𝔉) g₀ (B 7) ((Finset.card_fin _).trans_le (determinant_nat_abs.trans (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 7))) fun t _ => map_preserves_matrix _ (strong_pred_mul_left (F := 𝔉) g₀ (B 6) (ci.trans (l 6))
      (strong_pred_mul_left (F := 𝔉) g₀ (B 5) (ci.trans (l 5)) (fun i j => denominator_monotone (algebraic_element_preserved_forward (starRingEnd ℂ) (sβ j i)) (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 5)) (diagonal_matrix_approximation_preservation_maps (B 5) fun p =>
        height_mul_basis_existence_decomposition (F := 𝔉) g₀ (B 4) (denominator_monotone (height_mul_basis_existence_decomposition (F := 𝔉) g₀ (B 2) (denominator_monotone sα (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 2)) sum_x_coords) (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 3 4)) (sh p))) (sβ.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 6)))
  have property_B_monotone_in_R := rational_vector_intertwining g₀ (B 2) ln (ci.trans (l 2)) f lm (sβ.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 2)) (X := α • 1) (by
    rw [smul_one_eq_diagonal]; exact diagonal_matrix_approximation_preservation_maps (B 2) fun _ => denominator_monotone sα (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 2)) ha
  have sz := scale_integer_matrix g₀ (B 10) ln (ci.trans (l 10)) f (lm.trans (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 2 10)) (sβ.mono (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 10)) zeta_first_n_coords fun σ => by
    have u : |2 * n σ + 1| ≤ (𝔉^[8] N₀ : ℕ) := by
      have := (product_bound_by_F g₀ sd.1 (k_leq_R_bound sd.1 (k := 3)) le_rfl).trans (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 8)
      have := k_leq_R_bound sd.1 (k := 1)
      have := abs_le.1 (valuation_sum_fn σ)
      exact abs_le.2 ⟨by omega, by omega⟩
    have u1 := alpha_k_is_integer (K := ℂ) u (k_leq_R_bound (B 8))
    have double_submodule_via_product := alpha_k_is_integer (K := ℂ) (c := 2) (Int.ofNat_le.2 (k_leq_R_bound (B 8) (k := 2))) (k_leq_R_bound (B 8))
    push_cast at u1 double_submodule_via_product
    rw [d0, smul_one_eq_diagonal, matrix_representation_expansion, Matrix.sum_apply]
    exact diagonal_matrix_approximation_preservation_maps (B 10) fun _ => height_sub_basis_existence_decomposition (F := 𝔉) g₀ (B 9) (height_mul_basis_existence_decomposition (F := 𝔉) g₀ (B 8) (integral_i (B 8)) u1) (height_mul_basis_existence_decomposition (F := 𝔉) g₀ (B 8) double_submodule_via_product (height_dot_product (F := 𝔉) g₀ (B 7)
      ((Finset.card_fin _).trans_le (sd.2.1.1.trans (l 7))) (fun k => denominator_monotone (algebraic_element_preserved_forward ofRealHom (h_sum_identity k)) (fast_growing_bounds_algebraic.basis_existence_decomposition.up g₀ N₀ 1 7)) fun k => map_preserves_matrix σ (h_vanishing_height k) _ _))
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨h_eta_ne_one i, bounded_commuting_family.reindexed_product_function P pt cm (.refl ℂ) i⟩, ρ, m, lm.trans (hg.iterate_le_g_r N₀ 2), β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
  refine ⟨?_, ⟨diag_bound_mono (hg.iterate_le_g_r N₀ 0) sd, h_sum_identity.mono (hg.iterate_le_g_r N₀ 1), sp.1.mono (hg.iterate_le_g_r N₀ 0), ci.trans (hg.iterate_le_g_r N₀ 0), fun k => (h_vanishing_height k).mono (hg.iterate_le_g_r N₀ 7)⟩,
    sh.mono (hg.iterate_le_g_r N₀ 4), sβ.mono (hg.iterate_le_g_r N₀ 1), fun i j => denominator_monotone (height_of_map_injective (Rat.castHom ℂ) Rat.cast_injective (h_cont_diff_residual i j)) (hg.iterate_le_g_r N₀ 8),
    fast_growing_bounds_algebraic.basis_existence_decomposition.theta_function_properties_trace_identities_and_valuation_bounds.mono (hg.iterate_le_g_r N₀ 4) property_B_monotone_in_R, fun i j => denominator_monotone (height_of_map_injective ofRealHom ofReal_injective (sz i j)) (hg.iterate_le_g_r N₀ 12)⟩
  clear sz property_B_monotone_in_R h_cont_diff_residual sh h_vanishing_height h_sum_identity sc left_right_mul sum_x_coords sα sβ lm K_difference_in_span preserves_mem bound_composed determinant_nat_abs ci l B g₀ valuation_sum_fn lw monomial_inverse_map sp sd
  refine ⟨⟨R, (lv r A ϖ s col E 1 0 w (by simp [one_mem]) (by simp)).2.1⟩, ⟨K, γ, α, α * x, f.graded_alg_hom_iterated, f.entropy_bound_m, f.f_preserves_bound, f.gb, hψ, ha, a1,
    mul_mem a1 x_i_in_e.1, a2, by rw [star_mul', a2, x_i_in_e.2, neg_mul], a3, fun σ p => ?_⟩, h_kernel_cond, fun σ => ⟨⟨_, (zeta_first_n_coords σ).trans (by
      rw [Matrix.smul_mul, Matrix.one_mul])⟩, ?_⟩, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ p.1 i := Finset.prod_pos fun i _ => zpow_pos (bounded_commuting_family.reindexed_product_function P pt cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ p.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ p.1 i : ℝ) := by
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, ofReal_prod, ofReal_zpow, cr]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, LT.M.prod_neg_one_pow, mul_comm (P.μ σ _)] at u
    obtain ⟨t, e⟩ := K'.block_to_move_alt σ
    have y : 0 < -(σ α).im * (-1) ^ n σ * (σ x).re := by
      rw [e x x1]
      rcases transcendental_witness.iterate_R_ge_two (σ := K'.s t) (ρ := σ) cm fun b u v => (e b ((hF b).2 ⟨u, v⟩)).symm with y | y
      · rw [y α a1, (hn _ _).1 y]; exact c0_prime_bound t
      · rw [y α a1, (hn _ _).2 y, zpow_sub_one₀ (by norm_num), _root_.zpow_neg, ← _root_.inv_zpow]
        simpa using c0_prime_bound t
    rw [map_mul, map_mul, v, zpow_add₀ (by norm_num), ← mul_assoc I, re_mul_ofReal]
    refine (mul_pos y u).trans_eq ?_
    simp only [dotProduct, mul_re, mul_im, I_re, I_im, re σ x x1]
    ring
  · refine Q.congr (c := real_cast_bound_at_level (eval2_hom_from_subring ϱ z J)) (X' := fun σ => I • digit_weighted_with_piecewise_gamma fun p : s => 2 * n σ + 1 - 2 * (p.1 ⬝ᵥ P.μ σ))
      (by rw [eval2_hom_from_subring, two_smul, map_add, map_add, approx_sum_type_extend]; exact ((map_to_real_x _).add (map_to_real_x _)).add zeta_first_n_coords)
      (fun σ => ?_) σ
    rw [dq, digit_weighted_with_piecewise_gamma, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
    congr; funext p; simp; ring
  obtain ⟨N, triangular_action_conditions, hN⟩ := diagonal_torus_element_root_group_frobenius ⟨0, P.eval_shift_hom.2⟩
  have t := (bounded_commuting_family.nat_literal_bound P cm (.refl ℂ)).2.so3_basis w.two (fun i => (P.mem i).1) ⟨0, P.eval_shift_hom.2⟩
  obtain ⟨N', e⟩ := LT.A.quadratic_form_natural_value (L := D.L) (e := P.e ⟨0, P.eval_shift_hom.2⟩) (f := P.f ⟨0, P.eval_shift_hom.2⟩) rfl
    (t.lie_h_e_smul ℂ) ((t.lie_lie_smul_f ℂ).trans (neg_smul _ _).symm) t.e_ne_zero
  obtain ⟨t₀, u₀⟩ := K.block_to_move_alt (.refl ℂ)
  obtain ⟨T, hT⟩ : ∃ T : sq_matrix D.n ℚ, ∀ x y, (complex_matrix_linear_combination ϱ x * complex_matrix_linear_combination ϱ y).trace = x ⬝ᵥ map_ofReal_formula T *ᵥ y := ⟨of fun i j => (ϱ i * ϱ j).trace, fun x y => by
    simp only [complex_matrix_linear_combination, Finset.sum_mul_sum, trace_sum, dotProduct, mulVec, Finset.mul_sum _ _ (x _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, trace_smul, ← mapMatrix_mul, smul_eq_mul,
      show (map_ofReal_formula (ϱ i * ϱ j)).trace = map_ofReal_formula (of fun i j => (ϱ i * ϱ j).trace) i j from (Rat.cast_sum _ _).symm]
    ring⟩
  let M : ℕ := ∑ t, if transcendental_witness E (K.s t).symm (.refl ℂ) then N else 0
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, by
    rwa [if_pos (show transcendental_witness E (K.s t₀).symm (.refl ℂ) from fun b u _ => (K.s t₀).symm_apply_eq.2 (u₀ b u))]⟩
  have b : ∀ x y, toBilin' (map_ofReal_formula (T - (M / (N' + 4 : ℕ) : ℚ) • transpose_relation D.L ℚ)) x y =
      (complex_matrix_linear_combination ϱ x * complex_matrix_linear_combination ϱ y).trace - (M / (N' + 4 : ℕ) : ℚ) * (x ⬝ᵥ transpose_relation D.L ℂ *ᵥ y) := fun x y => by
    rw [toBilin'_apply', hT, mapMatrix_sub_x, sub_mulVec, dotProduct_sub, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
    congr; ext; simp [map_ofReal_formula, transpose_relation]
  have li := fun x y => f.ext (map_to_real_x _) (((map_to_real_x x).mul (map_to_real_x y)).sub_2 ((map_to_real_x y).mul (map_to_real_x x))) fun σ => respects_commutator R σ x y
  refine ⟨M / (N' + 4 : ℕ), by positivity, fun x => sub_eq_zero.1 ((b x x).symm.trans (LinearMap.congr_fun (LT.A.trace_vanishing_condition (L := D.L)
    (fun x u v => ?_) P (fun x y => by rw [b, b, trace_mul_comm, dot_product_symmetry]) (fun σ x u => LinearMap.ext fun y => ?_)
    (o := ⟨0, P.eval_shift_hom.2⟩) ?_ x) x))⟩
  · rw [b, b, LT.A.b_eq_ad_mul_vec, LT.A.b_eq_ad_mul_vec, li, li, ad_skew_orthogonality, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc]
    ring
  · have := congrArg σ (LinearMap.congr_fun u (σ.symm ∘ y))
    rw [toBilin'_apply', ← gal_commutes_with_matrix_mulVec] at this
    rw [toBilin'_apply']
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, LinearMap.zero_apply,
      map_zero] using! this
  · rw [b, e, LT.A.b_eq_ad_mul_vec, f.trace ((map_to_real_x _).mul (map_to_real_x _)), Finset.sum_congr rfl fun t _ => hN (K.s t), Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    simp [M]
end almost_complex_lattice_automorphic.matrix_factorization_inductive.S
