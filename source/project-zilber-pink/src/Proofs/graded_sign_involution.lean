import Proofs.scalar_mult_polarization
import Proofs.lattice_embedding_galois
import Proofs.lie_algebra_rat_cast

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
open almost_complex_lattice_automorphic.matrix_factorization_inductive (algebraic_conditions algebraic_structure_data_centralizer_adjoin_approximation entries_in_ring digit_weighted_with_piecewise_gamma linear_map_lift trace_sequence good_tuple_structure_polynomial_representation_and_determinant_solvers main_structure_valuation_subgroup_factorization theta_function_properties_trace_identities_and_valuation_bounds kl_pair_conditions OpSubgroupStructure type_one_condition local_data_structure_p_adic_valuation_galois_2 dependence_transfer_lemma)
open almost_complex_lattice_automorphic.W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element)
open almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation (map_ofReal_formula)
variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : fixed_weight_structure → ι → ℤ}
  {𝔪 h_move_result : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {σ τ : fixed_weight_structure} {x y : vec_2 D.n ℂ} {X Y K K' : algebraic_structure_data_centralizer_adjoin_approximation ι} {U : Finset ι}
  {t : sq_matrix D.n ℚ}

theorem conjugation_map_apply (x : vec_2 D.n ℂ) : matrix_factorization_inductive.matrix_conjugate ρ K K' x = K' * ρ x * K := (mul_assoc _ _ _).symm
omit [DecidableEq ι] in
theorem module_tensor_product (a : entries_in_ring E X) (b : entries_in_ring E Y) : entries_in_ring E (X * Y) := fun p q => by
  rw [mul_apply]; exact sum_mem fun k _ => mul_mem (a p k) (b k q)
theorem complement_indicator_formula (U : Finset ι) : trace_sequence U = 1 - (linear_map_lift U + linear_map_lift U) := by
  rw [trace_sequence, linear_map_lift, ← diagonal_one, diagonal_add, diagonal_sub]
  exact congrArg diagonal (funext fun p => by split_ifs <;> norm_num)
theorem commutation_equivalence : trace_sequence U * X = X * trace_sequence U ↔ linear_map_lift U * X = X * linear_map_lift U := by
  rw [complement_indicator_formula]
  exact ⟨fun a => smul_right_injective _ (two_ne_zero (α := ℂ)) (by
    simp only [two_smul]; linear_combination (norm := noncomm_ring) -a), fun a => by linear_combination (norm := noncomm_ring) -a - a⟩
theorem complex_decomposition_graded_complex_eigenspace {n : ℕ} (w : vec_2 n ℂ) : ∃ a b : vec_2 n ℝ, w = unit_conjugate a + I • unit_conjugate b ∧
    ∀ M : sq_matrix n ℝ, M.map ofReal *ᵥ w = w → M *ᵥ a = a ∧ M *ᵥ b = b :=
  ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by simp [unit_conjugate, mul_comm I], fun M e =>
    ⟨funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
      funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i)⟩⟩

variable (R : algebraic_conditions D J E h ν 𝔪 ρ)
include R
theorem order_preservation_under_map (o : kl_pair_conditions E h ν 𝔪 K K') : algebraic_conditions D J E h ν 𝔪 (matrix_factorization_inductive.matrix_conjugate ρ K K') := by
  obtain ⟨i, matrix_right_inverse, matrix_left_inverse, u⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  have j : K'ᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, i, conjTranspose_one]
  refine ⟨R.mem, fun x y => ?_, fun k => ?_, fun x => ?_, fun x a => R.inj x fun σ => ?_, fun x => ?_, fun X a => ?_, fun σ x => ?_⟩
  · rw [conjugation_map_apply, conjugation_map_apply, conjugation_map_apply, R.lie]
    linear_combination (norm := noncomm_ring) K' * ρ y * i * ρ x * K - K' * ρ x * i * ρ y * K
  · rw [conjugation_map_apply]; exact module_tensor_product (module_tensor_product matrix_left_inverse (R.matrix_eq_entrywise k)) matrix_right_inverse
  · rw [conjugation_map_apply, conjugation_map_apply, conjTranspose_mul, conjTranspose_mul]
    have := R.ad_L_anticommutes_with x
    generalize diagonal h = H at *
    linear_combination (norm := noncomm_ring) Kᴴ * this * K - Kᴴ * (ρ x)ᴴ * K'ᴴ * u + Kᴴ * (ρ x)ᴴ * j * H * K -
      u * K' * ρ (star x) * K + Kᴴ * H * i * ρ (star x) * K
  · have := a σ
    rw [conjugation_map_apply] at this
    linear_combination (norm := noncomm_ring) K * this * K' - i * ρ (σ ∘ x) * K * K' - ρ (σ ∘ x) * i
  · rw [conjugation_map_apply]; exact (o.top_divides_y0 _ (R.ran x)).2
  · obtain ⟨x, b, c⟩ := R.lift _ (o.top_divides_y0 X a).1
    exact ⟨x, by rw [conjugation_map_apply, b]; linear_combination (norm := noncomm_ring) i' * X * K' * K + X * i',
      fun σ => (c σ).imp_right fun z => by rw [conjugation_map_apply, z, mul_zero, zero_mul]⟩
  · rw [conjugation_map_apply, conjugation_map_apply, R.eigenvalue_equation_for_P_e, mul_smul_comm, smul_mul_assoc]
    have c := o.mapped_G_satisfies_condition σ
    generalize digit_weighted_with_piecewise_gamma (ν σ) = G at *
    congr 1
    linear_combination (norm := noncomm_ring) -(K' * ρ x * c) + K' * c * K' * ρ x * K - i' * G * K' * ρ x * K + K' * G * i * ρ x * K
theorem reflection_involution_fixed_point : matrix_factorization_inductive.eigenvector_equation (ν σ) (ρ (S σ.symm x)) ↔ ρ (S σ.symm (-B D.L (unit_conjugate J) (B D.L (unit_conjugate J) x))) = ρ (S σ.symm x) := by
  rw [map_neg, map_neg, rho_of_bracket_symm_action R, rho_of_bracket_symm_action R, ← Matrix.ext_iff]
  have c : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  generalize ρ (S σ.symm x) = X, σ.symm I = z at *
  refine forall₂_congr fun p q => ?_
  simp only [digit_weighted_with_piecewise_gamma, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  refine ⟨fun a => (eq_or_ne (X p q) 0).elim (fun e => by simp [e]) fun e => ?_, fun a e => Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ e ?_)⟩
  · have : ((ν σ q : ℂ) - ν σ p) ^ 2 = 1 := by exact_mod_cast a e
    linear_combination X p q * this - ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
  · push_cast; linear_combination a + ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
theorem eigenvector_implies_condition {v : vec_2 D.n ℝ} (a : almost_complex_lattice_automorphic.L.eigenvector_equation D.L J v) (σ : fixed_weight_structure) : matrix_factorization_inductive.eigenvector_equation (ν σ) (ρ (S σ.symm (unit_conjugate v))) :=
  (reflection_involution_fixed_point R).2 (by rw [← real_embed_preserves_ad, ← real_embed_preserves_ad, anti_commutation_iff.1 a, embedding_is_odd, neg_neg])
variable (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3)
include a2
open Classical in
theorem existence_of_projection_with_eigenvalue_filter (σ : fixed_weight_structure) : ∃ P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), ∀ τ v,
    ρ (S τ (unit_conjugate (P *ᵥ v))) = if transcendental_witness E (σ.trans τ) (.refl ℂ) then ρ (S τ (unit_conjugate v)) else 0 := by
  have cm := R.mem.2.1
  obtain ⟨θ, h_lift_indep, -, lift_component, h_alg_indep_2, T, T1, -⟩ := index_to_variable cm
  obtain ⟨ω, omega_embed_inl_zero, omega_embed_inr_inl_one⟩ := self_adjoint_in_E_is_integral R a2 h_lift_indep lift_component
  have ind : ∀ s : Finset fixed_weight_structure, ∃ P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), ∀ τ v,
      ρ (S τ (unit_conjugate (P *ᵥ v))) = (∏ z ∈ s, (θ - τ (z θ)) / (τ (σ θ) - τ (z θ))) • ρ (S τ (unit_conjugate v)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Submodule.subset_span ⟨1, fun z => Commute.one_left _, coe_matrix_one⟩, by simp⟩
    | insert z s d ih =>
      obtain ⟨P, p1, p2⟩ := ih
      refine ⟨((σ θ).re - (z θ).re)⁻¹ • (over_morphism_component_properties ω * P + -(z θ).re • P), Submodule.smul_mem _ _ (add_mem ((Submodule.span_le
        (p := .comap (LinearMap.mulLeft ℝ (over_morphism_component_properties ω)) (Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D)))).2 ?_ p1) (Submodule.smul_mem _ _ p1)), fun τ v => ?_⟩
      · rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨ω * a, fun z => Commute.mul_left (omega_embed_inl_zero z) (b z), rat_det_mul ω a⟩
      · rw [smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, complexification_scalar_compat, complexification_additive, complexification_scalar_compat, show unit_conjugate (over_morphism_component_properties ω *ᵥ _) = _ from map_mulVec_2 ω _]
        push_cast
        rw [real_part_via_conjugate cm σ h_lift_indep lift_component, real_part_via_conjugate cm z h_lift_indep lift_component, s_smul_compat, map_add, s_smul_compat, S_commutes_with_scalar_mult, map_smul, map_add, map_smul, omega_embed_inr_inl_one, p2,
          Finset.prod_insert d, map_inv₀, map_sub, map_neg, div_eq_mul_inv (θ - τ (z θ))]
        module
  obtain ⟨P, p1, p2⟩ := ind (T.filter fun z => z θ ≠ σ θ)
  refine ⟨P, p1, fun τ v => (p2 τ v).trans ?_⟩
  split_ifs with a
  · have e : τ (σ θ) = θ := a θ h_lift_indep lift_component
    rw [Finset.prod_eq_one fun z b => by
      rw [e]; exact div_self (sub_ne_zero.2 (e.symm.trans_ne (τ.injective.ne (Finset.mem_filter.1 b).2.symm))), one_smul]
  · obtain ⟨z, b, c⟩ := T1 τ.symm
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨b, fun e => a (h_alg_indep_2 _ _ (τ.eq_symm_apply.1 (e.symm.trans c)))⟩) (by simp [c]), zero_smul]
variable (l : OpSubgroupStructure E h ν 𝔪 h_move_result U)
include l
theorem minimal_ideal_projection_existence (e : ∀ x, ρ (map_ofReal_formula t *ᵥ x) = trace_sequence U * ρ x * trace_sequence U) : ∃ P ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (vec_2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ transpose_relation D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp J, integrality_conditions_main t v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥ := by
  have left_kernel_of_one_minus_eps := X_mem_domain_of_L R.mem.1
  obtain ⟨σ, hσ⟩ := l.nd
  obtain ⟨P, p1, p2⟩ := existence_of_projection_with_eigenvalue_filter R a2 σ
  refine ⟨P, p1, fun z => (rho_nonzero_on_v R).elim fun v a => a ?_, ext_iff_mulVec.2 fun v => real_embed_injective (exists_ring_hom_R_to_H R fun τ => ?_), fun W w => ?_⟩
  · have := p2 σ.symm (int_to_rat_coe v)
    rw [if_pos (show transcendental_witness E (σ.trans σ.symm) (.refl ℂ) from fun u _ _ => σ.symm_apply_apply u), z, zero_mulVec, show unit_conjugate (int_to_rat_coe v) = le_pow_base_bound v from rfl, conjugate_rational_is_id,
      show unit_conjugate 0 = (0 : vec_2 D.n ℂ) from rfl, map_zero, map_zero] at this
    exact this.symm
  · rw [← mulVec_mulVec, p2, p2]
    split_ifs <;> rfl
  obtain ⟨V, v1, v2⟩ : ∃ V : Submodule ℂ (vec_2 D.n ℂ), (∀ x ∈ W, unit_conjugate x ∈ V) ∧
      ∀ N : Submodule ℂ (vec_2 D.n ℂ), (∀ x ∈ W, unit_conjugate x ∈ N) → ∀ x ∈ V, x ∈ N := ⟨.span ℂ (unit_conjugate '' W), fun x a =>
    Submodule.subset_span ⟨x, a, rfl⟩, fun N a _ b => Submodule.span_le.2 (Set.image_subset_iff.2 a) b⟩
  have p_lifts_to_ring : ∀ x ∈ V, S σ.symm x ∈ morphism_data_spectral_diophantine_framework E ρ := fun x a => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2
    (mem_annihilator_submodule_iff.2 fun τ => (em _).imp_right fun p => by
      rw [s_composition, ← (w x a).1, p2, if_neg fun q => p fun u b c => (congrArg τ (σ.symm_apply_apply u)).symm.trans (q u b c)])) x a)
  have st := hσ ((V.comap (S σ)).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X a b => by
    obtain ⟨u, u1, rfl⟩ := rho_surjective_on_m R (l.submatrix_2.2.1 a)
    obtain ⟨u, rfl⟩ : ∃ u', u = S σ.symm u' := ⟨_, (s_symm_inverse_right σ u).symm⟩
    have inj : ∀ y, S σ.symm y ∈ morphism_data_spectral_diophantine_framework E ρ → ρ (S σ.symm y) = ρ (S σ.symm u) → y = u := fun y c d => by
      rw [← s_symm_inverse_left σ y, rho_injective_on_annihilator R c u1 d, s_symm_inverse_left]
    obtain ⟨c, d, f, g⟩ := complex_decomposition_graded_complex_eigenspace u
    have g1 := g (-(ad D.L ℝ J * ad D.L ℝ J)) (by
      rw [Matrix.map_neg _ ofReal_neg, show (ad D.L ℝ J * ad D.L ℝ J).map ofReal = _ from Matrix.map_mul (f := ofRealHom), neg_mulVec, ← mulVec_mulVec]
      erw [← ad_complex_lifts_real]
      exact inj _ (by rw [map_neg, ← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, s_preserves_b, s_preserves_b]; exact neg_mem (annihilator_submodule_closed_under_bracket R _ (annihilator_submodule_closed_under_bracket R _ u1))) ((reflection_involution_fixed_point R).1 b))
    have g2 := g (over_morphism_component_properties t) (inj (map_ofReal_formula t *ᵥ u) (mem_annihilator_submodule_iff.2 fun τ => (mem_annihilator_submodule_iff.1 u1 τ).imp_right fun z => by
      rw [S_commutes_with_scalar_mult, S_commutes_with_scalar_mult, e, z, mul_zero, zero_mul]) (by rw [S_commutes_with_scalar_mult, e, commutation_equivalence.2 (l.submatrix_2.2.2 _ a), mul_assoc, l.first_coord_increases.inv.1, mul_one]))
    simp only [neg_mulVec, ← mulVec_mulVec, neg_eq_iff_eq_neg, ← anti_commutation_iff, ← pp_membership_iff left_kernel_of_one_minus_eps] at g1
    have k : ∀ v ∈ D.pp J, integrality_conditions_main t v = v → ∀ x ∈ V, B D.L (unit_conjugate v) x ∈ V := fun v i j x m => Submodule.mem_comap.1 (v2 _
      (fun x m => Submodule.mem_comap.2 (by rw [← real_embed_preserves_ad]; exact v1 _ ((w x m).2.2 v i j))) x m)
    rintro _ ⟨z, m, rfl⟩
    refine ⟨_, Submodule.mem_comap.2 ?_, rho_of_bracket R _ z⟩
    rw [s_preserves_b, s_symm_inverse_left, f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (k c g1.1 g2.1 _ m) (V.smul_mem _ (k d g1.2 g2.2 _ m))
  refine eq_bot_iff.2 fun x a => real_embed_injective (Q_to_B left_kernel_of_one_minus_eps (fun y b => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2 (by
    rw [s_fixes_real]; exact v1 x a)) y b)) (fun y b => ?_) _ (v1 x a) fun y b => (toBilin'_apply' _ _ _).symm.trans
      (LinearMap.mem_ker.1 (v2 _ (fun y b => LinearMap.mem_ker.2 ?_) y b)))
  · obtain ⟨z, c, d⟩ := Submodule.smul_mem _ (σ.symm I) (neg_mem (st _ ⟨S σ.symm y, Submodule.mem_comap.2 (by rwa [s_symm_inverse_left]), rfl⟩))
    have f := p_lifts_to_ring _ c
    rw [s_symm_inverse_right] at f
    rw [neg_sub, ← rho_of_bracket_symm_action R] at d
    rw [← s_symm_inverse_left σ (B D.L _ y), ← rho_injective_on_annihilator R f (by rw [s_preserves_b]; exact annihilator_submodule_closed_under_bracket R _ (p_lifts_to_ring y b)) d]
    exact c
  · have c := (w _ (add_mem a b)).2.1
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (w x a).2.1, (w y b).2.1, dot_product_symmetry y] at c
    rw [toBilin'_apply', ← real_bilinear_form_complex_coeq, show x ⬝ᵥ _ = 0 by linarith, ofReal_zero]
theorem mat_inv_preserves_representation : ∃ t, (∀ x, ρ (map_ofReal_formula t *ᵥ x) = trace_sequence U * ρ x * trace_sequence U) ∧ D.matroid_isomorphism D t ∧ t * t = 1 ∧ (∀ ω ∈ commutant_of_lie_element D, ω * t = t * ω) ∧
    integrality_conditions_main t J = J := by
  have R' := order_preservation_under_map R l.first_coord_increases
  obtain ⟨t, e⟩ := galois_equiv_realized_by_integral_element R a2 (LinearMap.mulLeft ℂ (trace_sequence U) ∘ₗ LinearMap.mulRight ℂ (trace_sequence U)) fun v =>
    ⟨R'.ran (le_pow_base_bound v), E_implies R' (preserves_polarization_weight_structure v), by have := anti_schur_for_representation R' (le_pow_base_bound v); rwa [conjugate_rational_is_id] at this⟩
  replace e : ∀ x, ρ (map_ofReal_formula t *ᵥ x) = matrix_factorization_inductive.matrix_conjugate ρ (trace_sequence U) (trace_sequence U) x := e
  have e' := fun x => (e x).trans (conjugation_map_apply x)
  have hb : ∀ x y, map_ofReal_formula t *ᵥ B D.L x y = B D.L (map_ofReal_formula t *ᵥ x) (map_ofReal_formula t *ᵥ y) := fun x y => exists_ring_hom_R_to_H R fun σ => by
    simp only [S_commutes_with_scalar_mult, s_preserves_b, e, rho_of_bracket R, rho_of_bracket R']
  have tt : ∀ x, map_ofReal_formula t *ᵥ map_ofReal_formula t *ᵥ x = x := fun x => exists_ring_hom_R_to_H R fun σ => by
    rw [S_commutes_with_scalar_mult, S_commutes_with_scalar_mult, e', e']
    linear_combination (norm := noncomm_ring) l.first_coord_increases.inv.1 * ρ (S σ x) * trace_sequence U * trace_sequence U + ρ (S σ x) * l.first_coord_increases.inv.1
  have hj : ∀ x, map_ofReal_formula t *ᵥ B D.L (unit_conjugate J) x = B D.L (unit_conjugate J) (map_ofReal_formula t *ᵥ x) := fun x => exists_ring_hom_R_to_H R fun σ => by
    rw [← σ.symm_symm, S_commutes_with_scalar_mult, e, rho_of_bracket_symm_action R', rho_of_bracket_symm_action R, S_commutes_with_scalar_mult, e]
  have t1 : t * t = 1 := ext_iff_mulVec.2 fun v => map_q_matrix_injective (by rw [← mulVec_mulVec, commutes_with_scalar_mult_polarization_weight_structure_2, commutes_with_scalar_mult_polarization_weight_structure_2, tt, one_mulVec])
  have coordinate_growth_bound : integrality_conditions_main t J = J := real_embed_injective (sub_eq_zero.1 (bilinear_form_injectivity (X_mem_domain_of_L R.mem.1) fun y => by
    rw [← tt y, map_sub, LinearMap.sub_apply, map_mulVec_2, ← hb, hj, sub_self]))
  have hq : Top.U.intertwines_ad D.L D.L t := fun x => ext_iff_mulVec.2 fun v => map_q_matrix_injective (by simp only [← mulVec_mulVec, rational_ad_mul_compat_complex, commutes_with_scalar_mult_polarization_weight_structure_2 t, hb])
  refine ⟨t, e', ⟨(rank_of_isUnit t (IsUnit.of_mul_eq_one _ t1)).trans (Fintype.card_fin _), rfl, hq, fun y a => ?_⟩, t1,
    fun ω a => ?_, coordinate_growth_bound⟩
  · have := Top.U.linear_map_preserves_solution_set (L := D.L) (L' := D.L) (α := map_to_real_x t) (fun y => parabolic_automorphism_structure.special_mu_set (hq.bounded_of_le ℝ) ((rat_det_mul t t).symm.trans
      ((congrArg map_to_real_x t1).trans coe_matrix_one))) ((on_X_is_X R.mem.1).ge a)
    rwa [show map_to_real_x t *ᵥ J = J from coordinate_growth_bound, on_X_is_X R.mem.1] at this
  · obtain ⟨f, -, -, b⟩ := self_adjoint_element_realizes_action R a
    exact ext_iff_mulVec.2 fun v => map_q_matrix_injective (exists_ring_hom_R_to_H R fun σ => by
      simp only [← mulVec_mulVec, commutes_with_scalar_mult_polarization_weight_structure_2, S_commutes_with_scalar_mult, e', b, mul_smul_comm, smul_mul_assoc])
omit R l
theorem predicate_monotone_in_radius_v2 : dependence_transfer_lemma := fun D J E ι _ _ h ν 𝔪 ρ R => ⟨fun _ _ => order_preservation_under_map R, fun h_move_result U K K' l o tr s1 s2 cancellation_mod_three => by
  have R' := order_preservation_under_map R o
  obtain ⟨t, a1, a2'⟩ := mat_inv_preserves_representation R a2 (l 0)
  obtain ⟨t', bound_iterated, k_leq_R_bound⟩ := mat_inv_preserves_representation R' a2 (l 1)
  have a : local_data_structure_p_adic_valuation_galois_2 ρ (trace_sequence (U 0)) t := fun x => by rw [a1, mul_assoc, (l 0).first_coord_increases.inv.1, mul_one]
  have b : local_data_structure_p_adic_valuation_galois_2 (matrix_factorization_inductive.matrix_conjugate ρ K K') (trace_sequence (U 1)) t' := fun x => by rw [bound_iterated, mul_assoc, (l 1).first_coord_increases.inv.1, mul_one]
  refine ⟨![t, t'], ⟨⟨s1, s2, cancellation_mod_three, R.mem.1⟩, Fin.forall_fin_two.2 ⟨a2', k_leq_R_bound⟩, fun v c d => real_embed_injective (R.inj _ fun σ => ?_),
    Fin.forall_fin_two.2 ⟨minimal_ideal_projection_existence R a2 (l 0) a1, minimal_ideal_projection_existence R' a2 (l 1) bound_iterated⟩⟩, a, b⟩
  refine tr σ.symm (ρ (S σ (unit_conjugate v))) (R.ran _) (eigenvector_implies_condition R ((pp_membership_iff (X_mem_domain_of_L R.mem.1)).1 c) σ.symm) ?_ ?_
  · rw [← a, ← S_commutes_with_scalar_mult, ← map_mulVec_2, show integrality_conditions_main t v = -v from d 0, embedding_is_odd, map_neg, map_neg, neg_mul]
  · rw [← conjugation_map_apply, ← b, ← S_commutes_with_scalar_mult, ← map_mulVec_2, show integrality_conditions_main t' v = -v from d 1, embedding_is_odd, map_neg, map_neg, neg_mul]⟩

end almost_complex_lattice_automorphic.LT.A
