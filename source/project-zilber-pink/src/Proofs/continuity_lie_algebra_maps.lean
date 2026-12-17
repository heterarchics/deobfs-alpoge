import Proofs.projector_transform_id
import Proofs.cayley_transform_lie_algebra_2
import Proofs.adjoint_trace_form
import Proofs.posdef_matrix_determinant_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open Matrix Complex Filter Topology automorphic_forms_lie_algebra.B automorphic_forms_lie_algebra.compact_range_matrix_bounds
open almost_complex_lattice_automorphic.N (is_good_transform is_fixed_point_condition arc_relation_property structural_axioms)
open almost_complex_lattice_automorphic.Lie (main_structural_properties coefficient_integral_formula analytic_torsor_property m_def_14)
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ}

theorem ad_D_L_continuous : Continuous (ad D.L ℂ) := (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ).continuous_of_finiteDimensional
theorem e2_continuity : Continuous D.e2 := (continuous_const.add ad_D_L_continuous).add ((ad_D_L_continuous.pow 2).const_smul (2 : ℂ)⁻¹)
theorem eq_real_to_complex {n : ℕ} : Continuous (unit_conjugate (n := n)) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
theorem eigenvector_pm_and : Continuous D.filter_add_step :=
  ((((ad_D_L_continuous.comp eq_real_to_complex).const_smul I).add ((ad_D_L_continuous.comp eq_real_to_complex).pow 2)).const_smul (2 : ℂ)⁻¹).neg
theorem continuous_galois_analytic_approximation_3 : Continuous (digit_weighted_with_piecewise_gamma D) :=
  continuous_const.matrix_mul (continuous_id.matrix_conjTranspose.matrix_mul continuous_const)
theorem continuous_galois_analytic_approximation_4 (P : sq_matrix D.n ℂ) : Continuous (prod_X_sub_C P) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const

theorem size {ι : Type} {g : ι → sq_matrix D.n ℂ} {y : ι → vec_2 D.n ℝ} (c : has_relatively_compact_range g) (m : ∀ i, projector_pair_structure (D.filter_add_step x) (D.filter_add_step (y i)) (g i)) :
    ∃ C, ∀ i, ‖y i‖ * ‖(prod_X_sub_C (D.filter_add_step x) (digit_weighted_with_piecewise_gamma D (g i) * g i)).det‖ ≤ C := by
  have countable_polynomial := c.map (continuous_id'.matrix_mul (((continuous_galois_analytic_approximation_4 (D.filter_add_step x)).comp' (continuous_galois_analytic_approximation_3.matrix_mul
    continuous_id')).matrix_adjugate.matrix_mul (continuous_const.matrix_mul continuous_galois_analytic_approximation_3))) fun i => (m i).val_adjugate (m i).digit_weighted_with_piecewise_gamma
  have c1 := has_relatively_compact_range.relatively_compact_range_of_injective_linear_map (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => ad_trivial_kernel D.mem)
    (f := fun i => ‖(prod_X_sub_C (D.filter_add_step x) (digit_weighted_with_piecewise_gamma D (g i) * g i)).det‖ • y i) (has_relatively_compact_range.iInf_mem_x fun p => has_relatively_compact_range.iInf_mem_x fun q => by
      obtain ⟨C, e⟩ := (countable_polynomial.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine has_relatively_compact_range.norm_bound_via_submatrix_reindex fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm, poly_from_coeffs_expand (y i), ad_map_eq]
      exact mul_le_mul_of_nonneg_left (entrywise_bound_via _ p q) (norm_nonneg _))
  exact (c1.map continuous_norm fun i => by rw [norm_smul, norm_norm, mul_comm]).le

theorem bounded_cayley_transform (hc : main_structural_properties) (co : coefficient_integral_formula) : has_relatively_compact_range fun y : D.X => D.co D.y₀ y := by
  obtain ⟨b, -, o, -⟩ := hc _ D.L _ D.mem
  refine ⟨_, o.isCompact_closure.image (f := Lie.evaluated_family_in_kernel D.L D.y₀) (eq_real_to_complex.add ((eq_real_to_complex.comp
    (continuous_const.matrix_mulVec continuous_id)).const_smul I)), fun y => ?_⟩
  obtain ⟨v, h, e⟩ := b.surjOn y.2
  exact ⟨v, subset_closure h, ((co D _ zero_mem_V).2.2 v h).1.symm.trans (congrArg _ e)⟩

theorem param_matrix : ∃ B, matrix_factorization_of_submodule D.L D.y₀ D.y₀ B := by
  have p := D.mem
  have t := idempotent_real_matrix_trace_bound (e := -(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).rank = (ad D.L ℝ D.y₀).rank := le_antisymm
    (by rw [← mul_neg]; exact rank_mul_le_left _ _) (le_of_eq_of_le (by rw [mul_neg, ← pow_three, p.1, neg_neg])
      (rank_mul_le_right (ad D.L ℝ D.y₀) _))
  have u := congrArg re (idempotent_real_matrix_trace_bound (p_composition_eq_inter (zero_mem_V (D := D))))
  have top_level_sigma_equals_base : (D.filter_add_step D.y₀).trace.re = 2⁻¹ * (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).trace := by
    rw [poly_from_coeffs_expand, ad_map_eq, probability_x, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  rw [top_level_sigma_equals_base, t, r, natCast_re] at u
  have v : (ad D.L ℝ D.y₀).rank = 2 * (D.filter_add_step D.y₀).rank := by
    have : ((ad D.L ℝ D.y₀).rank : ℝ) = 2 * (D.filter_add_step D.y₀).rank := by linarith
    exact_mod_cast this
  let b := Module.finBasisOfFinrankEq ℂ (D.filter_add_step D.y₀).mulVecLin.range (n := good_dim D.L D.y₀)
    (show (D.filter_add_step D.y₀).rank = (ad D.L ℝ D.y₀).rank / 2 by omega)
  refine ⟨fun i j => (b j).1 i, zero_mem_V, Matrix.ext fun i j => ?_, ?_⟩
  · obtain ⟨w, e⟩ := (b j).2
    refine congrFun (?_ : map_ofReal_formula (ad D.L ℝ D.y₀) *ᵥ (b j).1 = I • (b j).1) i
    rw [← e, mulVecLin_apply, mulVec_mulVec, ← ad_map_eq, mul_eq_I_smul_galois_analytic_approximation_2 zero_mem_V, smul_mulVec]
  · rw [← rank_transpose]
    exact (LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _)

theorem det_conjugation_identity_galois_analytic_approximation {B : period_domain_seminorm_axiom_bundle D.L D.y₀} (h : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B) (M : sq_matrix D.n ℂ) :
    (prod_X_sub_C (D.filter_add_step D.y₀) M).det * ((of B)ᴴ * transpose_relation D.L ℂ * of B).det = ((of B)ᴴ * transpose_relation D.L ℂ * (M * of B)).det := by
  have s := equals_gram_projection h
  have a := applied_to_eigenvector (D := map_ofReal_formula _) h.2.1
  rw [← ad_map_eq, ← poly_from_coeffs_expand] at s a
  have e : prod_X_sub_C (D.filter_add_step D.y₀) M = 1 + of B * (((of B)ᴴ * transpose_relation D.L ℂ * of B)⁻¹ * ((of B)ᴴ * transpose_relation D.L ℂ) * ((M - 1) * D.filter_add_step D.y₀)) := by
    rw [← Matrix.mul_assoc (of B), ← s, prod_X_sub_C, sub_mul, mul_sub, one_mul, p_composition_eq_inter zero_mem_V, mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹,
    Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up h).isUnit, Matrix.mul_one,
    Matrix.mul_assoc _ (_ * D.filter_add_step _), Matrix.mul_assoc (M - 1), a,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, add_sub_cancel]

theorem pseudohyperbolic_distance_lt_one (hc : main_structural_properties) (co : coefficient_integral_formula) (fr : analytic_torsor_property) (fiber_norm_scaling : m_def_14) (hy : y ∈ D.X) (ne : y ≠ D.y₀) : inner_product_of_Z_up D y < 1 := by
  obtain ⟨b, h, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  obtain ⟨s, t, c, f, ht, -⟩ := fr _ D.L _ D.mem b h.1
  obtain ⟨B, hB⟩ := param_matrix (D := D)
  have e := fiber_norm_scaling _ D.L _ D.mem b h s t c f B hB
  have a := det_conjugation_identity_galois_analytic_approximation hB (digit_weighted_with_piecewise_gamma D (Lie.nat_mul_exp_sub_one_le D.L (Lie.evaluated_family_in_kernel D.L D.y₀ b)) * Lie.nat_mul_exp_sub_one_le D.L (Lie.evaluated_family_in_kernel D.L D.y₀ b))
  rw [Matrix.mul_assoc (digit_weighted_with_piecewise_gamma _ _), ← Matrix.mul_assoc _ (digit_weighted_with_piecewise_gamma _ _), Matrix.mul_assoc _ _ (digit_weighted_with_piecewise_gamma _ _),
    show ∀ M, transpose_relation D.L ℂ * digit_weighted_with_piecewise_gamma D M = Mᴴ * transpose_relation D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ metric_det_is_unit,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 h i) two_ne_zero)
  rw [iterated_sum_expansion, E, ((co D _ zero_mem_V).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up hB) a)).trans_lt ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (g := fun _ => 1) (fun i _ => Real.rpow_pos_of_pos (q i) _) (fun i _ =>
    Real.rpow_lt_one (q i).le (sub_lt_self _ (pow_pos (f.pos i).1 2)) ?_)
    (Finset.nonempty_iff_ne_empty.2 fun z => ne ?_)).trans_eq Finset.prod_const_one
  · have p := D.mem.2.dotProduct_mulVec_pos (f.pos i).2.1
    have k : (1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ c i = 0 := (f.pos i).2.2.1
    rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, two_smul, ← add_assoc, add_mulVec, k, zero_add,
      eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans k), one_mulVec, mulVec_neg, neg_neg] at p
  · rw [f.sum, z, Finset.sum_empty, Lie.epsilon_lift, ad_eq_linear_map, map_zero]
    simp

abbrev bool_flag_fin4 (hx : x ∈ D.X) : data_bundle_almost_complex_lattice_automorphic := ⟨D.n, D.L, x, scaled_y0 hx⟩
theorem localized_domain_carrier_is_X (hx : x ∈ D.X) : (bool_flag_fin4 hx).X = D.X := (connectedComponentIn_eq hx).symm
theorem equiv_extension_pointwise_iff (ch : arc_relation_property) (property_N : structural_axioms) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    inner_product_of_Z_up (bool_flag_fin4 hx) y * ‖D.twisted_determinant (proj_second_component D x) y‖ ^ 2 = inner_product_of_Z_up D x * inner_product_of_Z_up D y := by
  obtain ⟨a, t, p⟩ := p_adic_lift_bound (D := bool_flag_fin4 hx) ch property_N ((localized_domain_carrier_is_X hx).ge hy)
  have m : ∀ M, ‖D.twisted_determinant (digit_weighted_with_piecewise_gamma D (E D x) * M) x‖ = inner_product_of_Z_up D x * ‖(prod_X_sub_C (D.filter_add_step x) M).det‖ := fun M => by
    rw [shift_identity_analytic_inverse_branch, (E_relates_diag_y0_diag_y ch property_N hx).det (E_relates_diag_y0_diag_y ch property_N hx).digit_weighted_with_piecewise_gamma, norm_mul, iterated_sum_expansion]
  have e1 := m (E (bool_flag_fin4 hx) y)
  have e2 := m (digit_weighted_with_piecewise_gamma D (E (bool_flag_fin4 hx) y) * E (bool_flag_fin4 hx) y)
  rw [cocycle_multiplicativity ch property_N hx a ⟨hy, t.2⟩, projector_transform_identity ((congrArg (· * D.filter_add_step x) (show D.filter_add_step x * _ = D.filter_add_step x from p)).trans (p_composition_eq_inter hx)), det_one, norm_one, mul_one, norm_mul,
    conj_e2_equals_e2_neg_star] at e1
  rw [← mul_assoc, norm_differential_composition_bound ch property_N hx a ⟨hy, t.2⟩] at e2
  refine mul_left_cancel₀ (positive_galois_analytic_approximation ch property_N hx).ne' ?_
  rw [← mul_assoc, (congrArg _ (iterated_sum_expansion (D := bool_flag_fin4 hx) y)).trans e2.symm, ← e1, proj_second_component]
  ring

theorem bounded_inversion_map : has_relatively_compact_range fun y : vec_2 D.n ℝ => ((1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) :=
  have p : ∀ y : vec_2 D.n ℝ, 0 < 1 + ‖y‖ := fun y => by positivity
  (has_relatively_compact_range.norm_bound_via_submatrix_reindex fun y => (Real.norm_of_nonneg (inv_pos.2 (p y)).le).trans_le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg y)))).height_prod_le (has_relatively_compact_range.norm_bound_via_submatrix_reindex (C := 1) fun y => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (p y)).le]
      exact (inv_mul_le_one₀ (p y)).2 (le_add_of_nonneg_left zero_le_one))

theorem low (P : sq_matrix D.n ℂ) : ∃ C, ∀ y : vec_2 D.n ℝ, ‖(prod_X_sub_C P (D.filter_add_step y)).det‖ ≤ C * (1 + ‖y‖) ^ (2 * D.n) := by
  have action_preserves_C := (ad_D_L_continuous (D := D)).comp (eq_real_to_complex.comp (continuous_snd (X := ℝ)))
  have cr := continuous_ofReal.comp (continuous_fst (Y := vec_2 D.n ℝ))
  obtain ⟨C, h⟩ := (bounded_inversion_map.map (φ := fun p => ‖(P * -((2 : ℂ)⁻¹ • (((p.1 : ℂ) * I) • D.embed_right_real p.2 + D.embed_right_real p.2 ^ 2)) * P +
      (p.1 : ℂ) ^ 2 • (1 - P)).det‖) (((continuous_const.matrix_mul ((((cr.mul continuous_const).smul action_preserves_C).add
        (action_preserves_C.pow 2)).const_smul (2 : ℂ)⁻¹).neg).matrix_mul continuous_const).add
          ((cr.pow 2).smul continuous_const)).matrix_det.norm
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ (2 * D.n) * ‖(prod_X_sub_C P (D.filter_add_step y)).det‖) fun y => by
      dsimp only
      generalize (1 + ‖y‖)⁻¹ = s
      rw [show D.embed_right_real (s • y) = (s : ℂ) • D.embed_right_real y from (congrArg (ad D.L ℂ) (funext fun _ => ofReal_mul _ _)).trans
        (L.ad_smul_linear_bilinear_symplectic_bounds (s : ℂ) (unit_conjugate y)), pow_mul, ← sq_abs, ← Real.norm_eq_abs, ← norm_real, ← norm_pow, ← norm_pow, ← norm_mul]
      refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg _ ?_))
      simp only [prod_X_sub_C, data_bundle_almost_complex_lattice_automorphic.filter_add_step, smul_pow, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      module).le
  exact ⟨C, fun y => by rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]; exact h y⟩

theorem matrix_eq_entrywise {ι κ : Type} [Fintype κ] {A : ι → Matrix κ κ ℝ} (h : has_relatively_compact_range A) : ∃ C, ∀ i p q, |A i p q| ≤ C :=
  let ⟨C, e⟩ := (h.map (continuous_norm (E := κ → κ → ℝ)) fun _ => rfl).le
  ⟨C, fun i p q => ((norm_le_pi_norm (A i p) q).trans (norm_le_pi_norm (G := fun _ => κ → ℝ) (A i) p)).trans (e i)⟩

theorem inverse_transform_action {g : sq_matrix D.n ℝ} (a : is_good_transform D g) (y : vec_2 D.n ℝ) : D.real_quadratic_operator (g *ᵥ y) = g⁻¹ᵀ * (D.real_quadratic_operator y * g⁻¹) := by
  have e := mul_nonsing_inv g a.1
  have k := (L.parabolic_automorphism_structure.action_preserves_membership a.2 e).transpose_relation (nonsing_inv_mul g a.1)
  refine (congrArg (fun M => -(transpose_relation D.L ℝ * M)) (L.parabolic_automorphism_structure.left_mult_conjugation (y := y) a.2 e)).trans ?_
  rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mul, mul_neg, ← L.left_mult_conjugation]
  nth_rw 1 [← k]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ a.1]

theorem sequence_selector_def : ∃ C, ∀ g, is_good_transform D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) := by
  obtain ⟨C, h⟩ := matrix_eq_entrywise (bounded_inversion_map.map (φ := fun p => -(transpose_relation D.L ℝ * (p.1 ^ 2 • 1 + (2 : ℝ) • ad D.L ℝ p.2 ^ 2)))
    (continuous_const.matrix_mul (((continuous_fst.pow 2).smul continuous_const).add
      ((((ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).pow 2).const_smul (2 : ℝ)))).neg
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ 2 • D.real_quadratic_operator y) fun y => by
      simp only [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, mul_add, Matrix.mul_smul]
      module)
  have c1 : has_relatively_compact_range fun g : {g : sq_matrix D.n ℝ // is_good_transform D g} => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹ :=
    has_relatively_compact_range.iInf_mem_x fun p => has_relatively_compact_range.iInf_mem_x fun q => has_relatively_compact_range.norm_bound_via_submatrix_reindex fun g => by
      have := h (g.1 *ᵥ D.y₀) q q
      rw [inverse_transform_action g.2, sq, ← smul_mul_smul_comm, ← Matrix.mul_smul, ← transpose_smul] at this
      exact (automorphic_forms.integer_matrix_properties.coordinate_bound_by_quadratic_form_poincare_series_automorphic D.mem.2 (fun k => ((1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹) k q) p).trans
        (add_le_add le_rfl (le_of_abs_le this))
  obtain ⟨C₁, h₁⟩ := matrix_eq_entrywise c1
  obtain ⟨C₂, h₂⟩ := matrix_eq_entrywise (c1.map (φ := fun M => (transpose_relation D.L ℝ)⁻¹ * (Mᵀ * transpose_relation D.L ℝ)) (continuous_const.matrix_mul
    (continuous_id.matrix_transpose.matrix_mul continuous_const)) (f' := fun g => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1) fun g => by
      have k := congrArg (· * g.1) ((L.parabolic_automorphism_structure.action_preserves_membership g.2.2 (mul_nonsing_inv _ g.2.1)).transpose_relation (nonsing_inv_mul _ g.2.1))
      simp only [nonsing_inv_mul_cancel_right _ _ g.2.1] at k
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k,
        nonsing_inv_mul_cancel_left _ _ (M_nonsingular (R := ℝ) D.mem).isUnit])
  have u : ∀ s a : ℝ, 0 < s → |s⁻¹ * a| ≤ max C₂ C₁ → |a| ≤ max C₂ C₁ * s := fun s a p e => by
    rwa [abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀' p] at e
  exact ⟨_, fun g a i j => ⟨u _ _ (by positivity) (le_max_of_le_left (h₂ ⟨g, a⟩ i j)),
    u _ _ (by positivity) (le_max_of_le_right (h₁ ⟨g, a⟩ i j))⟩⟩

theorem inverse_preserves_condition_galois_analytic_approximation {g : sq_matrix D.n ℝ} (a : uniformly_expressible_family D g) : uniformly_expressible_family D g⁻¹ := by
  have i := L.parabolic_automorphism_structure.action_preserves_membership a.1.2 (mul_nonsing_inv g a.1.1)
  refine ⟨⟨isUnit_nonsing_inv_det _ a.1.1, i⟩, fun y hy => ?_⟩
  exact (isPreconnected_connectedComponentIn.image (g⁻¹ *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨_, a.2 _ zero_mem_V, by simp only [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
      (by rintro _ ⟨w, h, rfl⟩; exact i.special_mu_set (nonsing_inv_mul g a.1.1) (scaled_y0 h)) ⟨y, hy, rfl⟩

theorem exists_cone_decomposition (ch : arc_relation_property) (property_N : structural_axioms) (hc : main_structural_properties) (co : coefficient_integral_formula) (fr : analytic_torsor_property) (fiber_norm_scaling : m_def_14) : image_density_property := fun D => by
  refine ⟨fun g a x hx y t => ⟨fun z => ?_, cocycle_multiplicativity ch property_N hx a t, ?_⟩,
    fun g a => ⟨inverse_preserves_condition_galois_analytic_approximation a, fun y hy => ⟨a.2 y hy, by rw [L.mat_vec_mul_commutes_real_embedding, sub_self, mulVec_zero]⟩⟩,
    fun γ h => ⟨⟨isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1, ad_int_equivariance h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩,
    fun x hx y hy ne => ?_, ?_⟩
  · have := cocycle_multiplicativity ch property_N hx a t g⁻¹
    rw [z, mul_zero, nonsing_inv_mul _ a.1, shift_identity_analytic_inverse_branch, one_mul, projector_transform_identity (by rw [(p_adic_lift_bound ch property_N hx).2.2, p_composition_eq_inter zero_mem_V]), det_one] at this
    exact one_ne_zero this
  · have k := congrArg conjTranspose (congrArg transpose (congrArg transpose
      (L.parabolic_automorphism_structure.transpose_relation a.2 (mul_nonsing_inv g a.1))))
    rw [transpose_transpose, transpose_transpose, conjTranspose_mul, conjTranspose_mul, is_hermitian] at k
    rw [← norm_differential_composition_bound ch property_N hx a t, conj_e2_equals_e2_neg_star, proj_second_component, inv_eq_left_inv (B := digit_weighted_with_piecewise_gamma D g) (by
      rw [digit_weighted_with_piecewise_gamma, mul_assoc, mul_assoc]
      exact (congrArg _ k).trans (nonsing_inv_mul _ metric_det_is_unit))]
  · have k := equiv_extension_pointwise_iff ch property_N hx hy
    have p := mul_pos (positive_galois_analytic_approximation ch property_N hx) (positive_galois_analytic_approximation ch property_N hy)
    rw [← k] at p ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right p (norm_nonneg _))
      (pseudohyperbolic_distance_lt_one (D := bool_flag_fin4 hx) hc co fr fiber_norm_scaling ((localized_domain_carrier_is_X hx).ge hy) ne.symm)
  obtain ⟨C₁, h₁⟩ := size ((bounded_cayley_transform (D := D) hc co).map e2_continuity fun _ => rfl) fun y => E_relates_diag_y0_diag_y ch property_N y.2
  obtain ⟨C₂, h₂⟩ := low (D.filter_add_step D.y₀)
  obtain ⟨C₃, h₃⟩ := ((bounded_cayley_transform (D := D) hc co).map continuous_norm fun _ => rfl).le
  obtain ⟨C₄, h₄⟩ := sequence_selector_def (D := D)
  obtain ⟨C, b₁, b₂, b₃, b₄⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C := ⟨max (max C₁ C₂) (max C₃ C₄), by simp⟩
  refine ⟨C, 2 * D.n, fun y hy => ⟨positive_galois_analytic_approximation ch property_N hy, ?_, (iterated_sum_expansion y ▸ h₁ ⟨y, hy⟩ :).trans b₁, ?_, (h₃ ⟨y, hy⟩).trans b₃⟩,
    fun g a i j => (h₄ g a.1 i j).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩
  · rcases eq_or_ne y D.y₀ with rfl | ne
    · have := jacobian_determinant_norm_one (D := D) ch property_N zero_mem_V
      rw [projector_transform_identity (by rw [p_composition_eq_inter zero_mem_V, p_composition_eq_inter zero_mem_V]), det_one, norm_one, mul_one] at this
      exact this.le
    · exact (pseudohyperbolic_distance_lt_one hc co fr fiber_norm_scaling hy ne).le
  · refine ((jacobian_determinant_norm_one ch property_N hy).symm.trans (mul_comm _ _)).trans_le
      (mul_le_mul_of_nonneg_right ((h₂ y).trans (by gcongr)) (norm_nonneg _))

end almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
