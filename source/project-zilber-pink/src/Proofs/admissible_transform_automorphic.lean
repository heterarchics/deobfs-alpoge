import Proofs.complex_lie_induction

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.linear_map_determinant_properties
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S augmented_filter_structure
open matrix_quadratic_form_bounds (fin_g_coproduct matrix_over triplet_structure anti_commutes_with_J tau_matrix extract_row_from_torus)
open theta_series_lie_algebra (submodule_of_sub make_tuple is_product_function neighborhood_structure seminorm_axioms symplectic_embedding_axioms orbit_decomposition_axioms complex_conjugation_axioms g_inverse_lipschitz real_cast_bound_at_level)
variable {n g r k : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ x y s s' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)

section
variable (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D)
include property_N h₀
theorem existence_of_invertible_change_of_basis {F F' : period_domain_seminorm_axiom_bundle D μ₀} (f : matrix_factorization_of_submodule D μ₀ μ F) (f' : matrix_factorization_of_submodule D μ₀ μ F') :
    ∃ u : sq_matrix (good_dim D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u := by
  have k : ∀ {F F' : period_domain_seminorm_axiom_bundle D μ₀}, matrix_factorization_of_submodule D μ₀ μ F → matrix_factorization_of_submodule D μ₀ μ F' → ∃ (R : Matrix (Fin n) (Fin (good_dim D μ₀)) ℂ) (u : sq_matrix (good_dim D μ₀) ℂ),
      (of F)ᵀ * R = 1 ∧ of F' = of F * u := fun {F F'} f f' => by
    obtain ⟨R, a⟩ := height_inv_le (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)
    refine ⟨R, ((of F')ᵀ * R)ᵀ, a, transpose_injective (eigenvector_separation fun x => ?_)⟩
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, orthogonal_complement_image_characterization property_N h₀ f',
      ← orthogonal_complement_image_characterization property_N h₀ f, mulVec_sub, mulVec_mulVec ((of F)ᵀ *ᵥ x), a, one_mulVec, sub_self]
  obtain ⟨R, u, a, b⟩ := k f f'
  obtain ⟨-, u', -, b'⟩ := k f' f
  replace a := congrArg transpose a
  rw [transpose_mul, transpose_transpose, transpose_one] at a
  exact ⟨u, (isUnit_det_of_right_inverse (B := u') (by
    rw [← one_mul u, ← a, Matrix.mul_assoc Rᵀ, ← b, Matrix.mul_assoc, ← b'])).ne_zero, b⟩
theorem complex_solution_decomposition (h : μ ∈ affine_set D μ₀) : ∃ F, matrix_factorization_of_submodule D μ₀ μ F := by
  have : Module.finrank ℂ (LinearMap.ker (ad D.L ℂ μ + 1)ᵀ.mulVecLin) = good_dim D μ₀ := by
    have a := (ad D.L ℂ μ + 1)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have b := rank_in_subset property_N h₀ h
    rw [← rank_transpose] at b
    rw [Module.finrank_fin_fun] at a
    unfold rank at b
    omega
  let b := Module.finBasisOfFinrankEq ℂ _ this
  refine ⟨fun i j => (b j).1 i, h, Matrix.ext fun i j => eq_neg_of_add_eq_zero_left ?_, (rank_transpose _).symm.trans
    ((LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _))⟩
  have : ∀ z, (ad D.L ℂ μ + 1)ᵀ *ᵥ z = 0 → (ad D.L ℂ μ)ᵀ *ᵥ z + z = 0 := fun z a => by
    rwa [transpose_add, transpose_one, add_mulVec, one_mulVec] at a
  exact congrFun (this _ (b j).2) i
theorem existence_of_polynomial_matrix_with_adjoint_identity (valuation_integral_closure_convergence : complex_conjugation_axioms) (hc : Lie.main_structural_properties) (congruence_lift_step : good_tuple_structure_polynomial_representation_and_determinant_solvers.realization_and_frame_condition) (h : μ ∈ affine_set D μ₀) :
    ∃ L : Matrix (Fin n) (Fin (good_dim D μ₀)) (MvPolynomial (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n) ℂ),
      matrix_factorization_of_submodule D μ₀ μ (L.map (MvPolynomial.eval (to_lex_ordering (e.σ μ))) :) ∧ ∀ ν ∈ affine_set D μ₀,
        (ad D.L ℂ ν)ᵀ * L.map (MvPolynomial.eval (to_lex_ordering (e.σ ν))) = -L.map (MvPolynomial.eval (to_lex_ordering (e.σ ν))) := by
  obtain ⟨B₀, _, _, _, -, -, -, fr⟩ := congruence_lift_step B.D
  obtain ⟨F, f⟩ := complex_solution_decomposition property_N h₀ h
  let T := fun c : theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ => (of fun i j => c (.inl (i, j)) : triplet_structure (g + r))
  let N := fun c : theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ => fromRows ((B.D.e2 (c ∘ .inr) * of B₀)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α)
    (of fun (p : theta_series_lie_algebra.grid_pair (g + r)) a => Y e (T c) (Pi.single a 1) p.1 p.2)
  have ap : ∀ ν x, N (to_lex_ordering (e.σ ν)) *ᵥ x = Sum.elim (((good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ ν).2)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α) *ᵥ x)
      fun p => Y e (e.σ ν).1 x p.1 p.2 := fun ν x => (fromRows_mulVec _ _ _).trans (congrArg _ (funext fun p => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  have n0 : ∀ ν ∈ affine_set D μ₀, N (to_lex_ordering (e.σ ν)) * (ad D.L ℂ ν + 1) = 0 := fun ν m => eigenvector_separation fun z => by
    have : (good_tuple_structure_polynomial_representation_and_determinant_solvers.special_theta_set B.D B₀ (e.σ ν).2)ᵀ * transpose_relation B.D.L ℂ * map_int_poly_to_rat ℂ e.α * (ad D.L ℂ ν + 1) = 0 := composition_operator_annihilates_eigenspace e m (fr _ (sigma_mu_properties_linear_map_determinant_properties e m).2.1).1
    rw [← mulVec_mulVec, ap, mulVec_mulVec, this, Y_kills_image e valuation_integral_closure_convergence m]
    ext (i | i) <;> simp
  obtain ⟨k, hk⟩ := bounded_factorial_instance (toLin' (of F)ᵀ) (toLin' (N (to_lex_ordering (e.σ μ)))) fun x z => by
    obtain ⟨x', w, a, rfl⟩ := split e valuation_integral_closure_convergence h x
    rw [toLin'_apply, mulVec_add, mulVec_mulVec, n0 μ h, zero_mulVec, add_zero, ap] at z
    rw [B'_matvec_ker_trivial e (eigen_and_kernel_implies_zero e valuation_integral_closure_convergence h a (Matrix.ext fun i j => congrFun z (.inr (i, j))))
      (eigenvalue_zero_from_two_conditions e h (fr _ (sigma_mu_properties_linear_map_determinant_properties e h).2.1).1 hc a (funext fun i => congrFun z (.inl i))), zero_add]
    exact (orthogonal_complement_image_characterization property_N h₀ f).2 ⟨w, rfl⟩
  have pa : matrix_entrywise_polynomial_growth_bound fun c : theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ => ad B.D.L ℂ (c ∘ .inr) :=
    (matrix_entrywise_polynomial_growth_bound.linear_combination_of_evaluations (ad_linear_map_simultaneous_diagonalization_lie B.D.L ℂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)).congr fun c => (ad_eq_linear_map _).symm
  have perm_cond_apply : matrix_entrywise_polynomial_growth_bound fun c : theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n → ℂ => B.D.e2 (c ∘ .inr) :=
    (((matrix_entrywise_polynomial_growth_bound.k 1).add pa).add ((matrix_entrywise_polynomial_growth_bound.k ((2 : ℂ)⁻¹ • 1)).mul (pa.mul pa))).congr fun c => by rw [data_bundle_almost_complex_lattice_automorphic.e2, smul_one_mul, pow_two]
  have graph_subalgebra : matrix_entrywise_polynomial_growth_bound fun c => tau_matrix (T c) := .matrix_eq_entrywise (by
    rintro i (j | j)
    exacts [⟨.C ((1 : triplet_structure _) i j), fun _ => MvPolynomial.eval_C _⟩, ⟨-.X (.inl (i, j)), fun _ => by simp [tau_matrix, T]⟩])
  have growth_bound_extraction : matrix_entrywise_polynomial_growth_bound fun c => extract_row_from_torus (T c) := .matrix_eq_entrywise (by
    rintro (i | i) j
    exacts [⟨.X (.inl (i, j)), fun _ => MvPolynomial.eval_X _⟩, ⟨.C ((1 : triplet_structure _) i j), fun _ => MvPolynomial.eval_C _⟩])
  have transform_neg_I_smul_composition : matrix_entrywise_polynomial_growth_bound N := .matrix_eq_entrywise (by
    rintro (i | p) a
    exacts [(((perm_cond_apply.mul (.k (of B₀))).transpose_2.mul (.k (transpose_relation B.D.L ℂ))).mul (.k (map_int_poly_to_rat ℂ e.α))).matrix_polynomial_parametrized_entrywise i a,
      ((graph_subalgebra.mul (.k (complex_matrix_linear_combination e (Pi.single a 1)))).mul growth_bound_extraction).matrix_polynomial_parametrized_entrywise p.1 p.2])
  obtain ⟨L, hL⟩ := ((matrix_entrywise_polynomial_growth_bound.k (LinearMap.toMatrix' k)).mul transform_neg_I_smul_composition).transpose_2
  refine ⟨L, ?_, fun ν m => ?_⟩
  · have : (of F)ᵀ = LinearMap.toMatrix' k * N (to_lex_ordering (e.σ μ)) := eigenvector_separation fun x => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact hk x
    rw [hL]; beta_reduce; rw [← this]; exact f
  · have := n0 ν m
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_zero_iff_eq_neg] at this
    rw [hL, ← transpose_mul, Matrix.mul_assoc, this, Matrix.mul_neg, transpose_neg]
end
theorem property_C_monotone {a b E : Type} [Fintype a] [Fintype b] [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : Matrix a b ℂ →ₗ[ℂ] E) :
    ∃ K, 0 ≤ K ∧ ∀ m : Matrix a b ℝ, ‖Λ (real_cast_bound_at_level m)‖ ≤ K * ∑ i, ∑ j, |m i j| := by
  classical
  refine ⟨∑ p : a × b, ‖Λ (single p.1 p.2 1)‖, by positivity, fun m => ?_⟩
  rw [matrix_eq_sum_single (real_cast_bound_at_level m), map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← mul_one (real_cast_bound_at_level m i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun p : a × b => ‖Λ (single p.1 p.2 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (i, j))) (norm_real _).le (norm_nonneg _) (by positivity)
theorem real_imag_parts_preserve_G (h : s ∈ G D ℂ k) : re ∘ s ∈ G D ℝ k ∧ im ∘ s ∈ G D ℝ k := by
  rw [group_G_membership, ← map_matrix_W_compat ofRealHom] at h
  refine ⟨group_G_membership.2 (funext fun i => ?_), group_G_membership.2 (funext fun i => ?_)⟩
  · simpa [mulVec, dotProduct] using congrArg re (congrFun h i)
  · simpa [mulVec, dotProduct] using congrArg im (congrFun h i)
theorem fixes_extends_to_complex {a : sq_matrix n ℝ} (h : preserves_structure D μ₀ a) (m : s ∈ G D ℂ 2) : a.map ofReal *ᵥ s = s := by
  rw [complex_decomposition_graded_complex_eigenspace s, mulVec_add, mulVec_smul, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, h.2.2.1 _ (real_imag_parts_preserve_G m).1, h.2.2.1 _ (real_imag_parts_preserve_G m).2]
theorem map_ofReal_one_plus_ad_L (t : vec_2 n ℝ) : (1 + ad D.L ℝ t).map ofReal = 1 + ad D.L ℂ (unit_conjugate t) := by
  rw [Matrix.map_add _ ofReal_add, Matrix.map_one _ ofReal_zero ofReal_one, ad_complex_lifts_real]
theorem one_plus_ad_L_real (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D) {t : vec_2 n ℝ} (m : t ∈ G D ℝ 2) : preserves_structure D μ₀ (1 + ad D.L ℝ t) := by
  have c : unit_conjugate t ∈ G D ℂ 2 := G_map_ring_hom ofRealHom m
  refine ⟨(isUnit_det_of_right_inverse (one_plus_ad_is_invertible m).2).ne_zero, (one_plus_ad_is_invertible m).1, fun s q => by
    rw [add_mulVec, one_mulVec, ad_grade_two_times_grade_two_is_zero m q, add_zero], ?_⟩
  rw [map_ofReal_one_plus_ad_L]
  exact (Set.image_subset_iff.2 fun μ q => ((property_N n D μ₀ h₀).2.1 μ q).1 _ c).antisymm fun μ q =>
    ⟨_, ((property_N n D μ₀ h₀).2.1 μ q).1 _ (neg_mem c), (mulVec_mulVec _ _ _).trans (by rw [(one_plus_ad_is_invertible c).2, one_mulVec])⟩
theorem star_eq_self_x {m : ℕ} (t : vec_2 m ℝ) : star (unit_conjugate t) = unit_conjugate t := funext fun _ => conj_ofReal _
section
variable (good_point_struct : seminorm_axioms) (valuation_integral_closure_convergence : complex_conjugation_axioms) (l1 : matrix_quadratic_form_bounds.inverse_sq_list)
include good_point_struct valuation_integral_closure_convergence l1
theorem twist_unit (h : μ ∈ affine_set D μ₀) : complex_matrix_linear_combination e (ad D.L ℂ μ *ᵥ star μ) = submodule_of_sub 0 0 0 ((2 * I) • real_cast_bound_at_level ((theta_series_lie_algebra.at_5 (e.σ μ).1).map im)) ∧
    ad D.L ℂ μ *ᵥ star μ ∈ G D ℂ 2 := by
  have a : map_int_poly_to_rat ℂ e.α *ᵥ ad D.L ℂ μ *ᵥ star μ = 0 := by
    rw [alpha_star_conjugates_ad_dot, show map_int_poly_to_rat ℂ e.α *ᵥ star μ = star (map_int_poly_to_rat ℂ e.α *ᵥ μ) by ext; simp [map_int_poly_to_rat, mulVec, dotProduct], (sigma_mu_properties_linear_map_determinant_properties e h).2.2.1, star_smul,
      star_eq_self_x, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, ad_self_zero, smul_zero, smul_zero]
  refine (and_iff_left_of_imp fun b => inj e ((action_on_decomposition e good_point_struct zero_is_symplectic b).trans ?_) ?_).2 ?_
  · rw [map_smul, b, smul_compat_integral_fixed_point_symplectic _ _ _ _ good_point_struct]; simp
  · rw [W, alpha_star_conjugates_ad_dot, mulVec_smul, a, mulVec_zero, smul_zero]
  have c : -(2 * I) • complex_matrix_linear_combination e (star μ) = (theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1).map (starRingEnd ℂ) := by
    rw [(sigma_mu_properties_linear_map_determinant_properties e h).2.2.2]; ext; simp [complex_matrix_linear_combination, Fintype.linearCombination_apply, Matrix.sum_apply, theta_series_lie_algebra.toC, map_ofNat]
  refine smul_right_injective _ doubled_fin (smul_right_injective _ (neg_ne_zero.2 doubled_fin) ?_)
  have p := sigma_mu_first_component_property e l1 h
  have q := (valuation_integral_closure_convergence g r _ (sigma_mu_properties_linear_map_determinant_properties e h).1).2.2.1
  beta_reduce
  rw [← T_imaginary_real_commutator e h, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, c, smul_compat_integral_fixed_point_symplectic _ _ _ _ good_point_struct, smul_compat_integral_fixed_point_symplectic _ _ _ _ good_point_struct]
  generalize (e.σ μ).1 = T at *
  have q' : (theta_series_lie_algebra.to_onnf_abbrev T).map (starRingEnd ℂ) = submodule_of_sub (-I) (real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i T))) (-I • real_cast_bound_at_level (theta_series_lie_algebra.abs_ev T) - real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i T) * theta_series_lie_algebra.abs_ev T))
      (-(2 * I) • (theta_series_lie_algebra.at_5 T - (2 * I) • real_cast_bound_at_level ((theta_series_lie_algebra.at_5 T).map im)) - (2 : ℂ)⁻¹ • real_cast_bound_at_level (make_tuple (theta_series_lie_algebra.abs_ev T) (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i T) * theta_series_lie_algebra.abs_ev T))) := by
    rw [q, map_ring_hom_special_eigenspace_transform_2, conj_I]
    congr 1 <;> ext i j <;> simp [real_cast_bound_at_level, map_ofNat]
    linear_combination (norm := (push_cast; ring1)) -sub_conj (theta_series_lie_algebra.at_5 T i j)
  rw [q', q, ((good_point_struct g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p, show real_cast_bound_at_level (make_tuple _ _) = make_tuple (real_cast_bound_at_level _) (real_cast_bound_at_level _) from symplectic_pairing_map_ring_hom ofRealHom _ _,
    show real_cast_bound_at_level (matrix_quadratic_form_bounds.cast_to_complex (theta_series_lie_algebra.delta_i T) * theta_series_lie_algebra.abs_ev T) = real_cast_bound_at_level _ * real_cast_bound_at_level _ from matrix_map_ofReal_mul _ _]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
  · simp only [make_tuple, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]; module
theorem mu_linear_decomposition_bound (property_N : structural_axioms) (h₀ : μ₀ ∈ special_mu_set D) : ∃ (l : matrix_over (g + r) ℂ × vec_2 B.D.n ℂ →ₗ[ℂ] vec_2 n ℂ) (C : ℝ), ∀ μ ∈ affine_set D μ₀,
    μ = l (theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1, unit_conjugate (e.σ μ).2) ∧ ∃ a t, preserves_structure D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • unit_conjugate t ∧
      ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(theta_series_lie_algebra.at_5 (e.σ μ).1 i j).im|) ∧ ∀ F, matrix_factorization_of_submodule D μ₀ μ₀ F → matrix_factorization_of_submodule D μ₀ (a.map ofReal *ᵥ μ₀)
        ((a⁻¹.map ofReal)ᵀ * of F :) ∧ matrix_factorization_of_submodule D μ₀ μ ((1 + ad D.L ℂ (-(I • unit_conjugate t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :) := by
  obtain ⟨l, hl⟩ := (LinearMap.prod ((2 * I) • complex_matrix_linear_combination e) (I • (map_int_poly_to_rat ℂ e.α).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => B'_matvec_ker_trivial e ((smul_eq_zero.1 (congrArg Prod.fst z)).resolve_left doubled_fin)
      ((smul_eq_zero.1 (congrArg Prod.snd z)).resolve_left I_ne_zero))
  replace hl : ∀ x, l ((2 * I) • complex_matrix_linear_combination e x, I • map_int_poly_to_rat ℂ e.α *ᵥ x) = x := LinearMap.congr_fun hl
  let E : neighborhood_structure r ℂ →ₗ[ℂ] matrix_over (g + r) ℂ :=
    { toFun S := submodule_of_sub 0 0 0 ((2 * I) • S)
      map_add' _ _ := by simp [add_compat_linear_map_determinant_properties _ _ _ _ good_point_struct]
      map_smul' t _ := by simp [smul_compat_integral_fixed_point_symplectic _ _ _ _ good_point_struct, smul_comm t] }
  let Λ := l ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ E
  obtain ⟨K, K0, hK⟩ := property_C_monotone Λ
  have m₀ : μ₀ ∈ affine_set D μ₀ := mem_connectedComponentIn h₀
  have nu : ∀ ν ∈ affine_set D μ₀, ∀ s ∈ G D ℂ 2, (1 + ad D.L ℂ s) *ᵥ ν = ν + s := fun ν m s q => by
    rw [add_mulVec, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, bound_qa_le_j_negation_vector_bounds_3 e valuation_integral_closure_convergence m good_point_struct l1 q, neg_neg]
  refine ⟨l, K + ‖Λ (real_cast_bound_at_level ((theta_series_lie_algebra.at_5 (e.σ μ₀).1).map im))‖, fun μ h => ⟨?_, ?_⟩⟩
  · rw [(sigma_mu_properties_linear_map_determinant_properties e h).2.2.2, ((e.pt μ _).1 ⟨h, rfl⟩).2.1]; exact (hl μ).symm
  obtain ⟨a, t, p, q, o⟩ : ∃ a t, preserves_structure D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • unit_conjugate t := by
    obtain ⟨a, s, p, q, o⟩ := ((property_N n D μ₀ h₀).2.1 μ h).2.1
    refine ⟨_, _, ((property_N n D μ₀ h₀).1 _ _ (one_plus_ad_L_real property_N h₀ (real_imag_parts_preserve_G q).1) p).1, (real_imag_parts_preserve_G q).2, ?_⟩
    rw [matrix_map_ofReal_mul, map_ofReal_one_plus_ad_L, ← mulVec_mulVec, nu _ (p.2.2.2.subset ⟨_, m₀, rfl⟩) (unit_conjugate _) (G_map_ring_hom ofRealHom (real_imag_parts_preserve_G q).1), add_assoc, ← complex_decomposition_graded_complex_eigenspace, o,
      ← mulVec_mulVec, nu _ m₀ _ q, mulVec_add, fixes_extends_to_complex p q]
  have m : a.map ofReal *ᵥ μ₀ ∈ affine_set D μ₀ := p.2.2.2.subset ⟨_, m₀, rfl⟩
  have c : unit_conjugate t ∈ G D ℂ 2 := G_map_ring_hom ofRealHom q
  refine ⟨a, t, p, q, o, ?_, fun F f => ⟨transport_of_F_under_scaling (map_ofReal_invertible p) f m, ?_⟩⟩
  swap
  · rw [← nu _ m _ (Submodule.smul_mem _ I c)] at o
    subst o
    exact transport_of_F_under_scaling (one_plus_ad_is_invertible (Submodule.smul_mem _ I c)) (transport_of_F_under_scaling (map_ofReal_invertible p) f m) h
  have z : (2 * I) • unit_conjugate t = ad D.L ℂ μ *ᵥ star μ - ad D.L ℂ μ₀ *ᵥ star μ₀ := by
    have b := bound_qa_le_j_negation_vector_bounds_3 e valuation_integral_closure_convergence m good_point_struct l1 c
    rw [← fixes_extends_to_complex p (twist_unit e good_point_struct valuation_integral_closure_convergence l1 m₀).2, (map_ofReal_invertible p).1.commutator_x, show a.map ofReal *ᵥ star μ₀ = star (a.map ofReal *ᵥ μ₀) by
      ext; simp [mulVec, dotProduct], o]
    generalize a.map ofReal *ᵥ μ₀ = ν at b ⊢
    have b' : ad D.L ℂ (unit_conjugate t) *ᵥ star ν = unit_conjugate t := by
      rw [show ad D.L ℂ (unit_conjugate t) *ᵥ star ν = star (ad D.L ℂ (unit_conjugate t) *ᵥ ν) by rw [ad_complex_lifts_real]; ext; simp [mulVec, dotProduct], ad_antisymmetric_simultaneous_diagonalization_lie, b,
        neg_neg, star_eq_self_x]
    simp only [star_add, star_smul, star_eq_self_x, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, b, b', ad_self_zero,
      star_def, conj_I]
    module
  have w : unit_conjugate t = Λ (real_cast_bound_at_level ((theta_series_lie_algebra.at_5 (e.σ μ).1).map im)) - Λ (real_cast_bound_at_level ((theta_series_lie_algebra.at_5 (e.σ μ₀).1).map im)) := by
    rw [← hl (unit_conjugate t), kernel_membership_annihilated e c, smul_zero, ← map_smul, z, map_sub, (twist_unit e good_point_struct valuation_integral_closure_convergence l1 h).1, (twist_unit e good_point_struct valuation_integral_closure_convergence l1 m₀).1, ← map_sub]
    exact congrArg (fun X => l (X, 0)) (map_sub E _ _).symm
  have b : ‖t‖ ≤ ‖unit_conjugate t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_real _).ge.trans (norm_le_pi_norm (unit_conjugate t) i)
  have bound_iterated := hK ((theta_series_lie_algebra.at_5 (e.σ μ).1).map im)
  have k_leq_R_bound : 0 ≤ ∑ i, ∑ j, |(theta_series_lie_algebra.at_5 (e.σ μ).1 i j).im| := by positivity
  simp only [map_apply] at bound_iterated
  rw [w] at b
  nlinarith [b.trans (norm_sub_le _ _), mul_nonneg (norm_nonneg (Λ (real_cast_bound_at_level ((theta_series_lie_algebra.at_5 (e.σ μ₀).1).map im)))) k_leq_R_bound]
end
end automorphic_transfer_framework.linear_map_determinant_properties
