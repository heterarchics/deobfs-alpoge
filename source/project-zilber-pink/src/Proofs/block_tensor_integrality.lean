import Proofs.integrality_galois_fixed_point

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.ideal_saturation_main_theorems
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S Kronecker
open matrix_quadratic_form_bounds (fin_g_coproduct anti_commutes_with_J matrix_over cast_to_complex omega_is_good multiplicative_submultiplicative chain_threshold_structure)
open theta_series_lie_algebra (submodule_of_sub make_tuple fromBlocks_2 six_zero_instance g_inverse_lipschitz is_product_function neighborhood_structure delta_i real_cast_bound_at_level fixes_low_vectors stabilizes_low_vectors)
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)

theorem combined_analytic_property_from_nonempty {β δ} (h : ∀ x, ∃ y, e.ρ y * β = β * e.ρ x ∧ e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : ∃ γ, projection_pair_data e β δ γ := by
  choose y p q using h
  have c : ∀ k, (of fun i k => y (Pi.single k 1) i) *ᵥ Pi.single k 1 = y (Pi.single k 1) := fun k => mulVec_single_one _ k
  refine ⟨of fun i k => y (Pi.single k 1) i, toLin'.injective ((Pi.basisFun ℚ _).ext fun k => ?_), fun x =>
    LinearMap.congr_fun (f := LinearMap.mulRight ℚ β ∘ₗ e.ρ ∘ₗ mulVecLin _) (g := LinearMap.mulLeft ℚ β ∘ₗ e.ρ)
      ((Pi.basisFun ℚ _).ext fun k => ?_) x⟩
  · simp only [Pi.basisFun_apply, toLin'_apply, ← mulVec_mulVec, c, q]
  · simp only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, c]; exact p _
theorem valuation_implies : chain_threshold_structure fun M => ∀ β β' δ γ, projection_pair_data e β δ γ → β * β' = 1 → monotone_predicate_le M (β - 1) → monotone_predicate_le 2⁻¹ β' → monotone_predicate_le M (δ - 1) → monotone_predicate_le 1 γ := by
  obtain ⟨l, hl⟩ := (e.ρ.prod e.α.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun x y h => inj e (congrArg Prod.fst h) (congrArg Prod.snd h))
  obtain ⟨N, hN, h1⟩ := infinitely_many_nonempty (linear_map_preserves_rationality (f := fun X => of fun i (_ : Unit) => (l ∘ₗ .inl ℚ _ _) X i)
    ⟨fun _ _ => by rw [map_add]; rfl, fun _ _ => by rw [map_smul]; rfl⟩ one_pos)
  refine subset_of_null_is_null (and_of_null_sets (linear_map_preserves_rationality (f := fun X : sq_matrix B.D.n ℚ => LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * X * e.α)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos) (infinitely_many_finite_pi fun k => linear_map_preserves_rationality
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)))
    ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices monotone_predicate_le (1 : ℕ) (γ - 1) by simpa using this.one_2.add is_rational_identity
  intro j k
  have := LinearMap.congr_fun hl ((γ - 1) *ᵥ Pi.single k 1)
  change l (e.ρ _, e.α.mulVecLin _) = _ at this
  rw [← Prod.fst_add_snd (_, _), map_add] at this
  convert add_mem (h1 _ (((h3 k _ p).mul p').mono 1 (by simp)) j ()) (h2 _ q j k) using 1
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  have c2 : ∀ v, (LinearMap.toMatrix' (l ∘ₗ .inr ℚ _ _) * (δ - 1) * e.α) *ᵥ v = l (0, e.α *ᵥ (γ - 1) *ᵥ v) := fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix', sub_mulVec, sub_mulVec, mulVec_sub, h.property_z_monotone_in_R,
      one_mulVec, one_mulVec]; rfl
  exact .trans (by simp) ((congrFun this j).symm.trans (congrArg₂ (· + ·) (congrArg (fun X => l (X, 0) j) (c1 _))
    ((congrFun (c2 _) j).symm.trans (congrFun (mulVec_single_one _ k) j))))
def tree_edge : Matrix (fin_g_coproduct g × fin_g_coproduct g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ prime_in_base_ring e)
theorem matrix_vector_action_formula (x : vec_2 n ℚ) : tree_edge e *ᵥ x = vec (prime_in_base_ring e x * J (Fin g) ℚ) := by rw [← toLin'_apply, tree_edge, toLin'_toMatrix']; rfl
theorem realification_commutes_with_block_tensor {a b : Type} (X : Matrix a a ℚ) (Y : Matrix b b ℚ) :
    map_int_poly_to_rat ℝ (fromBlocks (X ⊗ₖ X) 0 0 Y) = fromBlocks (map_int_poly_to_rat ℝ X ⊗ₖ map_int_poly_to_rat ℝ X) 0 0 (map_int_poly_to_rat ℝ Y) := by
  ext (i | i) (j | j) <;> simp [map_int_poly_to_rat]
theorem integrality_of_block_tensor_minus_one {a b : Type} [DecidableEq a] [DecidableEq b] {q} {X : Matrix a a ℚ} {Y : Matrix b b ℚ} (p : monotone_predicate_le q (X - 1)) (p' : monotone_predicate_le 1 X)
    (h : monotone_predicate_le q (Y - 1)) : monotone_predicate_le q (fromBlocks (X ⊗ₖ X) 0 0 Y - 1) := by
  rw [← fromBlocks_one, ← one_kronecker_one]
  rintro (i | i) (j | j)
  · convert add_mem (zmultiples_of_dvd (q' := q) 1 (by simp) (rank_mul (p i.1 j.1) (p' i.2 j.2)))
      (zmultiples_of_dvd 1 (by simp) (rank_mul (is_rational_identity i.1 j.1) (p i.2 j.2))) using 1
    change X i.1 j.1 * X i.2 j.2 - (1 : Matrix a a ℚ) i.1 j.1 * (1 : Matrix a a ℚ) i.2 j.2 = _
    simp only [Matrix.sub_apply]; ring
  exacts [sub_mem (zero_mem _) (zero_mem _), sub_mem (zero_mem _) (zero_mem _), h i j]
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (h₀ : μ₀ ∈ special_mu_set D)
include a
section
variable {e} {F : Fin r → Matrix (Fin n) (fin_g_coproduct g) ℚ} (hF : matrix_inverse_pair e F)
include hF
theorem matrix_inverse_pair.ad_double_root_element {A : matrix_over g ℚ} : (∃ u : sq_matrix n ℚ, ∀ j, A * definable_x e j = definable_x e j * u) ↔ ∀ i j, A * (definable_x e i * F j) = definable_x e i * F j * A := by
  refine ⟨fun ⟨u, h⟩ i j => ?_, fun h => ?_⟩
  · rw [← mul_one (_ * A), ← hF.1, Finset.mul_sum, ← Matrix.mul_assoc, h, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)]
    all_goals rw [mul_assoc, ← Matrix.mul_assoc A, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (definable_x e i) (F j), hF.2.2]
    exacts [by rw [if_pos rfl, coordinate_projection_idempotent e a], by simp [o.symm]]
  · rcases isEmpty_or_nonempty (Fin r) with o | ⟨⟨k⟩⟩
    · exact ⟨0, o.elim⟩
    · refine ⟨F k * A * definable_x e k, fun j => ?_⟩
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, Matrix.mul_assoc, hF.2.2, if_pos rfl, coordinate_projection_idempotent e a]
include h₀
theorem matrix_inverse_pair.realification_commutation_with_basis (m : μ ∈ affine_set D μ₀) (i j) : map_int_poly_to_rat ℝ (definable_x e i * F j) * cast_to_complex (delta_i (e.σ μ).1) = cast_to_complex (delta_i (e.σ μ).1) * map_int_poly_to_rat ℝ (definable_x e i * F j) :=
  matrix_eq_of_map_linear_eq fun φ => by
    rw [map_mul_coe_commute, right_mul_map_phi_commutes, real_linear_map_moment_identity e a m]
    refine ((hF.ad_double_root_element a).1 ⟨(ad D.L ℚ (φ ∘ real_part_of_2i_mu μ) - iterated_power_tower_bounded_height_finiteness D ℚ (φ ∘ real_part_of_2i_mu μ) • 1) * poly_q D ℚ, fun j => eigenvector_separation fun v => ?_⟩ i j).symm
    conv_lhs => rw [← coordinate_projection_idempotent e a]
    simp only [← mulVec_mulVec, (separation_iff_pointwise e).1 (volume_bound_measure e a h₀ _ (e_operators_on_grade_one (identity_map_ofReal v)).1), sub_mulVec, smul_mulVec, one_mulVec]
end
theorem neg_j_times_operator_posdef (m : μ ∈ affine_set D μ₀) : (map_int_poly_to_rat ℝ (-J (Fin g) ℚ) * cast_to_complex (delta_i (e.σ μ).1)).PosDef := by
  rw [show map_int_poly_to_rat ℝ (-J (Fin g) ℚ) = -map_int_poly_to_rat ℝ (J (Fin g) ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, J_scalar_extension, neg_mul]
  exact ((a.G.f.complexification_tensor_lift g).1 _ (sigma_mu_in_BX e m).1.1.2).2.2.1
include h₀
theorem block_tensor_posdef_and_commutation (m : μ ∈ affine_set D μ₀) {θ} (h : θ = fromBlocks (cast_to_complex (delta_i (e.σ μ).1) ⊗ₖ cast_to_complex (delta_i (e.σ μ).1)) 0 0 (left_mult_conjugation B.D.L (e.σ μ).2)) :
    (map_int_poly_to_rat ℝ (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-transpose_relation B.D.L ℚ)) * θ).PosDef ∧
      θ * map_int_poly_to_rat ℝ (fromRows (tree_edge e) e.α) = map_int_poly_to_rat ℝ (fromRows (tree_edge e) e.α) * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (real_part_of_2i_mu μ) ^ 2) := by
  subst h
  have sq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℝ} {A : Matrix ι (Fin n) ℝ}, N * A = A * ad D.L ℝ (real_part_of_2i_mu μ) →
      (1 + (2 : ℝ)⁻¹ • N ^ 2) * A = A * (1 + (2 : ℝ)⁻¹ • ad D.L ℝ (real_part_of_2i_mu μ) ^ 2) := fun h => by
    simp only [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  constructor
  · simp only [realification_commutes_with_block_tensor, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul]
    refine block_diagonal_posdef_integral_fixed_point_symplectic ((neg_j_times_operator_posdef e a m).kronecker (neg_j_times_operator_posdef e a m)) ?_
    rw [show map_int_poly_to_rat ℝ (-transpose_relation B.D.L ℚ) = -map_int_poly_to_rat ℝ (transpose_relation B.D.L ℚ) from Matrix.ext fun _ _ => Rat.cast_neg _, S.dL_coe_commute, neg_mul]
    exact (connectedComponentIn_subset _ _ (sigma_mu_in_BX e m).1.2).2
  · rw [show map_int_poly_to_rat ℝ (fromRows (tree_edge e) e.α) = fromRows (map_int_poly_to_rat ℝ (tree_edge e)) (map_int_poly_to_rat ℝ e.α) by ext (i | i) j <;> rfl, fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← sq (N := 1 ⊗ₖ cast_to_complex (delta_i (e.σ μ).1) + cast_to_complex (delta_i (e.σ μ).1) ⊗ₖ 1) (matrix_eq_of_map_linear_eq fun φ => ?_)]
      · congr 1
        simp only [pow_two, add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one, ((a.G.f.complexification_tensor_lift g).1 _ (sigma_mu_in_BX e m).1.1.2).1, delta_i]
        rw [← neg_one_smul ℝ (1 : matrix_over g ℝ), kronecker_smul, smul_kronecker, one_kronecker_one]
        module
      · rw [map_mul_coe_commute, right_mul_map_phi_commutes, S.ad_map_linear_eq, show Matrix.map _ φ = 1 ⊗ₖ (cast_to_complex (delta_i (e.σ μ).1)).map φ + (cast_to_complex (delta_i (e.σ μ).1)).map φ ⊗ₖ 1 by
          ext; simp [one_apply, apply_ite φ], real_linear_map_moment_identity e a m]
        refine eigenvector_separation fun v => ?_
        simp only [← mulVec_mulVec, matrix_vector_action_formula, add_mulVec, kronecker_mulVec_vec, (ad_bracket_invariant_identities e a h₀ _ _).1, mul_assoc, J_antisymmetry (rho_decomposition_exists e a _).2.1, ← vec_add]
        congr 1
        simp [sub_mul, sub_eq_add_neg, add_mul, mul_assoc]
    · rw [← sq (N := ad B.D.L ℝ (map_int_poly_to_rat ℝ e.α *ᵥ real_part_of_2i_mu μ)) (matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, S.ad_map_linear_eq, S.ad_map_linear_eq, map_mulVec_rational_matrix, (e.commutator_x _).2.1]),
        gram_matrix_analysis_matrix_tools e m, ad_smul_linear_bilinear_symplectic_bounds, smul_pow, smul_smul, left_mult_conjugation]
      norm_num
theorem approximate_function : chain_threshold_structure fun M => ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, ∀ (γ : multiplicative_submultiplicative g) δ, almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ → matrix_quadratic_form_bounds.approx_mod_integer M γ.1 1 → congruent_mod_n M δ.1 1 →
    map_int_poly_to_rat ℝ (omega_is_good γ.1) * cast_to_complex (delta_i (e.σ μ).1) = cast_to_complex (delta_i (e.σ μ').1) * map_int_poly_to_rat ℝ (omega_is_good γ.1) → (e.σ μ').2 = multiplicative_action_instance δ (e.σ μ).2 → ∀ x,
      (∃ y, prime_in_base_ring e y = omega_is_good γ.1 * prime_in_base_ring e x * (omega_is_good γ.1)⁻¹ ∧ e.α *ᵥ y = int_vec_to_rat δ *ᵥ e.α *ᵥ x) ∧ omega_is_good γ.1 * predicate_from_base_condition e x ∈ LinearMap.range (predicate_from_base_condition e) := by
  obtain ⟨F, hF⟩ := mul_inv_cancel_2 e a
  refine subset_of_null_is_null (and_of_null_sets (commutant_intertwiner_existence (fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-transpose_relation B.D.L ℚ)) ?_ (fromRows (tree_edge e) e.α))
    (infinitely_many_finite_pi fun i => infinitely_many_finite_pi fun j => commutant_commutation (-J (Fin g) ℚ) (definable_x e i * F j))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, ad_trace_form_symmetric, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.gram_det_bounds g).2.1 γ).1
  have s' : (omega_is_good γ.1)ᵀ * -J (Fin g) ℚ * omega_is_good γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : monotone_predicate_le M (omega_is_good γ.1 - 1) := is_rational_divisible_int_matrix_minus_one p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (omega_is_good γ.1 ⊗ₖ omega_is_good γ.1) 0 0 (int_vec_to_rat δ)) (fromBlocks (omega_is_good γ⁻¹.1 ⊗ₖ omega_is_good γ⁻¹.1) 0 0 (int_vec_to_rat δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (diagonal_inv γ).1, (is_unit_inverse δ).1, -SymplecticGroup.coe_inv]) (integrality_of_block_tensor_minus_one p (is_rational_int_matrix_cast _) (is_rational_divisible_int_matrix_minus_one q))
      (.fromBlocks_2 (((is_rational_int_matrix_cast _).proj_second_component (is_rational_int_matrix_cast _)).mono 1 (by simp)) is_rational_zero_matrix is_rational_zero_matrix (is_rational_int_matrix_cast _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (integrality_from_condition d).transpose_relation (is_unit_inverse δ).1])
      (block_tensor_posdef_and_commutation e a h₀ m rfl).1 (block_tensor_posdef_and_commutation e a h₀ m' rfl).1 (block_tensor_posdef_and_commutation e a h₀ m rfl).2 (block_tensor_posdef_and_commutation e a h₀ m' rfl).2 (by
        simp only [realification_commutes_with_block_tensor, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, multiplicative_action_instance, ← ring_hom_maps_integer_cast, (integrality_iff_real_cast.1 (integrality_from_condition d)).left_mult_conjugation (g' := map_int_poly_to_rat ℝ (int_vec_to_rat δ⁻¹)) (by rw [← matrix_map_rat_cast_mul, (is_unit_inverse δ).1, matrix_map_rat_cast_one]), mul_assoc, ← matrix_map_rat_cast_mul,
          (is_unit_inverse δ).2, matrix_map_rat_cast_one, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, matrix_vector_action_formula, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + prime_in_base_ring e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.ad_double_root_element a).2 fun i j => h' i j _ _ _ _ (diagonal_inv γ).1 p (is_rational_int_matrix_cast _) s' (neg_j_times_operator_posdef e a m') (hF.realification_commutation_with_basis a h₀ m i j) (hF.realification_commutation_with_basis a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((separation_iff_pointwise e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem group_element_satisfies_relation {s} (h : s ∈ G D ℚ 2) : projection_pair_data e (six_zero_instance 1 0 (embed_to_r_vector e s)) 1 (1 + ad D.L ℚ s) := by
  refine ⟨by rw [Matrix.mul_add, (e.commutator_x s).2.1, alpha_vanishes_on_higher_filtration e h, ad_zero_simultaneous_diagonalization_lie]; simp, fun x => ?_⟩
  rw [add_mulVec, one_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, ad_x_mul_vec_G2_eigenvalue (element_D_stabilizes_good_submonoid h₀) x h, ← neg_smul, map_add, map_smul, four_point_cayley_matrix e a h₀ x, pair_with_shift e a h,
    ((a.l.seminorm_axioms_2 g r).1 ℚ _ _ _ _ _ _ _ _ _).1, matrix_conjugate a (one_mem _) _ _ _ _ _ (rho_decomposition_exists e a x).2.1]
  simp [make_tuple]
theorem hensel_lemma_style : chain_threshold_structure fun M => ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, ∀ (β : multiplicative_submultiplicative (g + r)) δ, fixes_low_vectors β → almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ →
    matrix_quadratic_form_bounds.approx_mod_integer M (theta_series_lie_algebra.submatrix_top_left_sum_type β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j))) → congruent_mod_n M δ.1 1 →
      e.σ μ' = (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ).1, multiplicative_action_instance δ (e.σ μ).2) → ∃ γ, monotone_predicate_le 1 γ ∧ projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) γ := by
  refine subset_of_null_is_null (and_of_null_sets (and_of_null_sets (approximate_function e a h₀) (valuation_implies e)) (Q := (2 ∣ ·)) ⟨2, two_pos, fun _ _ h => h⟩)
    ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 abs_le_one_cases w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.symplectic_embedding_axioms_2 g r).2.2.1 β p
  have s := ((a.G.f.gram_det_bounds g).2.1 γ).1
  have hb : monotone_predicate_le M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (matrix_submatrix_linear_map _ _) e2).trans (block_decomp_top_left ..)]
    exact is_rational_divisible_int_matrix (Z := β.1.submatrix _ _) c2
  have hc := is_rational_int_matrix_cast c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = submodule_of_sub t A v S) (i : anti_commutes_with_J A) => rho_decomposition_unique e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (diagonal_inv β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (membership_and_commutation_property a p (sigma_mu_in_BX e m).1.1).2
      simp only [map_mul_coe_commute, right_mul_map_phi_commutes, show matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (sigma_mu_in_BX e m).2.2, (sigma_mu_in_BX e m').2.2, extend_scalars_map_commutes] at this
      rwa [← e2, ← u]) (matrix_conjugate a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) abs_le_one_cases (matrix_eq_of_map_linear_eq fun φ => by
    rw [map_mul_coe_commute, right_mul_map_phi_commutes, real_linear_map_moment_identity e a m, real_linear_map_moment_identity e a m', show prime_in_base_ring e (φ ∘ real_part_of_2i_mu μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (four_point_cayley_matrix e a h₀ _)
      (rho_decomposition_exists e a _).2.1).1, inv_eq_right_inv (diagonal_inv γ).1, mul_assoc, (diagonal_inv γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (predicate_from_base_condition e), prime_in_base_ring e x * v ∈ LinearMap.range (predicate_from_base_condition e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← volume_bound_measure e a h₀ x (e_operators_on_grade_one (identity_map_ofReal y)).1, (restrict_first_coords e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (predicate_from_base_condition e), ∀ v' ∈ LinearMap.range (predicate_from_base_condition e), make_tuple v v' ∈ LinearMap.range (embed_to_r_vector e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← eval_theta e a h₀ (e_operators_on_grade_one (identity_map_ofReal x)).1 (e_operators_on_grade_one (identity_map_ofReal y)).1, (restrict_first_coords e a y).2.1, (restrict_first_coords e a x).2.1]⟩
  obtain ⟨φ, q⟩ := reduction_type_nonempty e a
  obtain ⟨-, matrix_right_inverse, matrix_left_inverse⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [anti_commutes_with_J])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (commutator_zero_right _).2.1, smul_zero, mul_one, smul_smul] at matrix_right_inverse matrix_left_inverse
  have graded_alg_hom_iterated : b ∈ LinearMap.range (predicate_from_base_condition e) := by
    rw [← sub_eq_iff_eq_add'.2 matrix_right_inverse]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (embed_to_r_vector e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at matrix_left_inverse
    rw [← sub_eq_iff_eq_add'.2 matrix_left_inverse]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ graded_alg_hom_iterated _ (h _).2)))
  rw [← (restrict_first_coords e a z).2.2] at hz
  have double_poly_map := double_poly_map (D := D) z
  generalize lie_adjoint_and_bilinear_forms D ℚ *ᵥ z = z at hz double_poly_map
  obtain ⟨u, hu⟩ := combined_analytic_property_from_nonempty e (β := six_zero_instance (omega_is_good γ.1) b 0) (δ := int_vec_to_rat δ) fun x => by
    obtain ⟨⟨y, one_le_y_x, y2⟩, h_zero_set_cover⟩ := h x
    obtain ⟨v, boolean_component_weight⟩ := add_mem (sub_mem h_zero_set_cover (r1 y _ graded_alg_hom_iterated)) (Submodule.smul_mem _ (-iterated_power_tower_bounded_height_finiteness D ℚ x) graded_alg_hom_iterated)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ graded_alg_hom_iterated _ h_zero_set_cover)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ graded_alg_hom_iterated _ (r1 y _ graded_alg_hom_iterated)))
    obtain ⟨u, u1, double_submodule_via_product⟩ := mk e a (-iterated_power_tower_bounded_height_finiteness D ℚ x) y v t
    exact ⟨u, by rw [four_point_cayley_matrix e a h₀ x, matrix_conjugate a s _ _ _ _ _ (rho_decomposition_exists e a x).2.1, u1, boolean_component_weight, ht, one_le_y_x, smul_zero, add_zero], double_submodule_via_product.trans y2⟩
  have g_inverse_lipschitz : six_zero_instance 1 0 (embed_to_r_vector e z) * six_zero_instance (omega_is_good γ.1) b 0 = omega_is_good β.1 := by
    rw [(((a.l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [make_tuple]
  have i_two_ge_one : monotone_predicate_le 2⁻¹ (six_zero_instance 1 (0 : is_product_function g r ℚ) (embed_to_r_vector e z) - 1) :=
    q_divisibility_of_construction (by simpa using is_rational_zero_matrix) is_rational_zero_matrix (by simpa using is_rational_zero_matrix) (by simpa [hz] using hc.submatrix_2 2⁻¹)
  have int_seq_to_bounded_denom : monotone_predicate_le 1 (ad D.L ℚ z) := by
    have := e.energy_vector z double_poly_map fun i j => by
      obtain ⟨k, hk⟩ := i_two_ge_one i j
      rw [pair_with_shift e a double_poly_map, show submodule_of_sub 0 0 0 (embed_to_r_vector e z) i j = (six_zero_instance 1 (0 : is_product_function g r ℚ) (embed_to_r_vector e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective i
        obtain ⟨j, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [six_zero_instance, submodule_of_sub, fromBlocks_2, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (is_rational_identity.add int_seq_to_bounded_denom).over_morphism_component_properties (h' _ (omega_is_good β⁻¹.1 * six_zero_instance 1 0 (embed_to_r_vector e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, g_inverse_lipschitz, (diagonal_inv β).2]))
    (q_divisibility_of_construction (is_rational_divisible_int_matrix_minus_one (e1 ▸ c1)) hb ((hb.transpose_2.over_morphism_component_properties J_is_unimodular).over_morphism_component_properties (is_rational_int_matrix_cast _)) (is_rational_zero_matrix.sub_2 ((((hb.transpose_2.over_morphism_component_properties J_is_unimodular).mul hb).submatrix_2 _).mono k ?_)))
    ((is_rational_int_matrix_cast _).weight_div_mul_left ?_) (is_rational_divisible_int_matrix_minus_one abs_le_one_cases)), by simpa [g_inverse_lipschitz] using (group_element_satisfies_relation e a h₀ double_poly_map).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using i_two_ge_one.add (is_rational_identity.mono 2 (by simp))
end automorphic_transfer_framework.ideal_saturation_main_theorems
