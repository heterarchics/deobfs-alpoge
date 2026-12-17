import Proofs.block_diag_matrix_ops
import Proofs.bounded_integer_lifts_2
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework Ext)
open theta_series_lie_algebra.pade_approximation_main (bounded_rational_matrix_lie_algebra_height_and_submodule conditional_vector_map matrix_linear_equiv_pi bound_composed int_to_complex_vec bezout_coprime_data derivation_frame_existence)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem intEmbed_symplectic_form : omega_is_good (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [omega_is_good, J, Matrix.one_apply]
theorem base_case_zero_power : bounded_rational_matrix_lie_algebra_height_and_submodule 1 (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp, intEmbed_symplectic_form⟩
theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem symplectic_inverse_bound {A : matrix_over g ℚ} (h : A ∈ symplecticGroup (Fin g) ℚ) : A⁻¹ = -(J (Fin g) ℚ * Aᵀ * J (Fin g) ℚ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv A h, neg_mul, neg_mul]
section
variable {k m n : Type} {X Y D : ℕ} {A B : Matrix m n ℚ}
def shift_le_out (X : ℕ) (A : Matrix m n ℚ) : Prop := ∀ i j, |A i j| ≤ X
theorem shift_le_out.mul [Fintype m] {A : Matrix k m ℚ} (h : shift_le_out X A) (h' : shift_le_out Y B) : shift_le_out (Fintype.card m * (X * Y)) (A * B) :=
  fun i j => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℚ) * Y) fun l _ => by
    rw [abs_mul]; exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp))
theorem scaled_entrywise_bounded (h0 : 0 < D) (h : bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • A)) : shift_le_out X A := fun i j => by
  obtain ⟨z, h1, h2⟩ := pade_approximation_main.bounded_integer_lift_iff_entrywise.1 h i j
  have h3 : |(z : ℚ)| ≤ X := by exact_mod_cast h1
  rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h0)).trans h3
theorem scaled_entrywise_bounded_product (h : bounded_rational_matrix_lie_algebra_height_and_submodule X ((D : ℚ) • A)) (h' : shift_le_out Y A) : bounded_rational_matrix_lie_algebra_height_and_submodule (D * Y) ((D : ℚ) • A) := pade_approximation_main.bounded_integer_lift_iff_entrywise.2 fun i j => by
  obtain ⟨z, -, h2⟩ := pade_approximation_main.bounded_integer_lift_iff_entrywise.1 h i j
  refine ⟨z, ?_, h2⟩
  have : |(z : ℚ)| ≤ D * Y := by
    rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h' i j) (Nat.cast_nonneg _)
  exact_mod_cast this
end
theorem norm_mul_product {D : ℕ} {α : matrix_over g ℚ} (h : is_clearable_by_scaling D α) (A B : matrix_over g ℤ) : is_clearable_by_scaling D (omega_is_good A * α * omega_is_good B) :=
  let ⟨h0, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := h
  ⟨h0, A * Z * B, (int_to_rat_mul _ _).trans (by rw [int_to_rat_mul, show omega_is_good Z = _ from one_point_weighted_sum_probabilistic_independence_bounds, mul_smul_comm, smul_mul_assoc])⟩
theorem ring_hom_one_matrix_quadratic_form_bounds_2 : omega_is_good (1 : matrix_over g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem symplectic_denominator_bound_polynomial (fr : gaussian_sum_period_domain.Frame) (g : ℕ) : ∃ f, pade_approximation_main.Poly f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, is_clearable_by_scaling D α →
    ∃ γ : multiplicative_submultiplicative g, shift_le_out (f D) (omega_is_good γ.1 * α) := by
  obtain ⟨c₀, c0, red⟩ := fr.torus_shift_covering g
  obtain ⟨c, hc, existence_bound_nat_param⟩ := fr.alg_dep_matroid_closure g c₀ c0
  refine ⟨_, (pade_approximation_main.Poly.const (Fintype.card (fin_g_coproduct g))).mul (((pade_approximation_main.Poly.const (Fintype.card (fin_g_coproduct g))).mul ((pade_approximation_main.Poly.const 1).mul
    (pade_approximation_main.Poly.identity_is_polynomial_growth.mul (pade_approximation_main.Poly.const ⌈c⁻¹⌉₊)))).mul (.const 1)), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : triplet_structure g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : triplet_structure g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : triplet_structure g) ∈ symm_implies g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := norm_mul_product hD γ.1 1
  rw [ring_hom_one_matrix_quadratic_form_bounds_2, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize omega_is_good γ.1 * α = A at *
  obtain ⟨zero_pos_def, W, hW⟩ := norm_mul_product s2 (J _ ℤ) (J _ ℤ)
  rw [intEmbed_symplectic_form] at hW
  have tm : ∀ A B : matrix_over g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have g_inverse_lipschitz : neg_j_times_tau (mobius_transform_matrix_quadratic_form_bounds A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [neg_j_times_tau, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show cast_to_complex (I • 1 : triplet_structure g) = J _ ℝ by simp [cast_to_complex, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact height_bounds_and_theta_series_approximation.G.map_one_matrix_lie_subalgebra_constructions_and_rational_maps), symplectic_inverse_bound s1,
      ← show toR (J _ ℚ) = J _ ℝ from height_bounds_and_theta_series_approximation.G.map_all_ones_matrix g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, w_of_EE_identity, w_of_WEx_identity, -⟩, -⟩ := existence_bound_nat_param _ hγ
  have W_cubed_zero := fun x => ((fr.complexification_tensor_lift_2 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [g_inverse_lipschitz] at w_of_WEx_identity W_cubed_zero
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have symplectic_block_from_XZ := scaled_entrywise_bounded (D := 1) one_pos (by simpa using base_case_zero_power (g := g))
  refine (symplectic_block_from_XZ.mul fun x y => ?_).mul symplectic_block_from_XZ
  have D1 : (0 : ℝ) < D := by exact_mod_cast zero_pos_def
  have eventually_property_c_at_top : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have bound_iterated : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have bounded_height_and_index_main_implication : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [eventually_property_c_at_top, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (W_cubed_zero x)
    rw [bounded_height_and_index_main_implication] at this ⊢
    exact_mod_cast this
  have k_leq_R_bound := fun x => (le_mul_of_one_le_right hc.le (bound_iterated x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w_of_WEx_identity x x)) (sq_nonneg _)))
  have card_le_two_pow_T : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w_of_WEx_identity x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (w_of_EE_identity (.inr i))).2 (k_leq_R_bound (.inr i))
    · exact (le_mul_inv_iff₀ (w_of_EE_identity (.inr i))).1 (k_leq_R_bound (.inl i))
  have block_matrix_assembly := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← eventually_property_c_at_top] at block_matrix_assembly
  have le_two_pow_T : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left block_matrix_assembly (sq_nonneg c)]) D1.le).2
  have poly_struct_invariance : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 le_two_pow_T).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast poly_struct_invariance

theorem rational_shift_bound {x x' y : ℚ} {K : ℕ} (h : |(x : ℝ) + x'| ≤ 1 / 2) (h' : |y| ≤ K) : |x' + x - 2⁻¹ * y| ≤ (1 + K : ℕ) := by
  rw [← Rat.cast_add, ← Rat.cast_abs, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by simp, Rat.cast_le, abs_le] at h
  rw [abs_le] at h' ⊢
  push_cast
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem ext_implies_approximation_existence_instance : ext_implies_approximation_existence := by
  rintro ⟨fr, -, -, ⟨m1, double_poly_map, -⟩, -⟩ g r
  obtain ⟨f, hf, H⟩ := symplectic_denominator_bound_polynomial fr g
  obtain ⟨e, he⟩ := pade_approximation_main.Poly.identity_is_polynomial_growth.mul ((hf.add (.const 1)).add (((pade_approximation_main.Poly.const (Fintype.card (fin_g_coproduct g))).mul
    ((pade_approximation_main.Poly.const (Fintype.card (fin_g_coproduct g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (fin_g_coproduct g) * (Fintype.card (fin_g_coproduct g) * (1 * 1) * 1)))))
  refine ⟨e, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((double_poly_map g r).1 ℚ).1 α).1 hα
  obtain ⟨zero_pos_def, X, x1, c0_prime_bound⟩ := bounded_denominator_characterization.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (bounded_denominator_characterization.2 ⟨zero_pos_def, X, x1, ((scaled_boundedness_componentwise x1).1 c0_prime_bound).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : theta_series_lie_algebra.is_product_function g r ℤ, shift_le_out 1 (b'.map Int.cast + omega_is_good γ₀.1 * b) :=
    ⟨of fun i j => -round ((omega_is_good γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (double_poly_map g r).2.2.2 γ₀ b' _ ((hc.add ((pade_approximation_main.bracket_is_symmetric (m1 := m1) (v := b'.map Int.cast)
    (v' := omega_is_good γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, y0_in_domain_X, y⟩ := bounded_denominator_characterization.1 (norm_mul_product hD γ.1 1)
  rw [ring_hom_one_matrix_quadratic_form_bounds_2, mul_one] at y
  rw [h3, (((double_poly_map g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := (scaled_boundedness_componentwise y0_in_domain_X).1 y
  have symplectic_block_from_XZ := shift_le_out.mul (A := _ᵀ) (fun i j => h2 j i) (scaled_entrywise_bounded (D := 1) one_pos (by simpa using base_case_zero_power (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine iff_exists_scaled.2 ⟨D, zero_pos_def, d1, (scaled_boundedness_componentwise d1).2 ⟨(scaled_entrywise_bounded_product one_le_y_x h1).mono (le _ (by omega)), (scaled_entrywise_bounded_product y2 h2).mono (le _ (by omega)),
    (scaled_entrywise_bounded_product h_zero_set_cover fun i j => (abs_neg _).trans_le (symplectic_block_from_XZ.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (scaled_entrywise_bounded_product def_delta_weighted_term fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact rational_shift_bound (h4 i j) (symplectic_block_from_XZ.mul h2 i j)

theorem inj_on (galois_division_valuation : complex_conjugation_axioms) {T T' : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) (h' : T' ∈ extended_siegel_domain g r) (e : to_onnf_abbrev T = to_onnf_abbrev T') : T = T' := by
  have om : ∀ T T' : triplet_structure (g + r), tau_matrix T * extract_row_from_torus T' = T' - T := fun T T' => by
    rw [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
  have e1 : tau_matrix T * lifted_char_poly_eval T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) = -I • (tau_matrix T * lifted_char_poly_eval T) := by
    rw [lifted_char_poly_eval, mul_fromCols, om, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  have e2 : tau_matrix T * to_onnf_abbrev T = -I • tau_matrix T := by
    rw [to_onnf_abbrev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ (galois_division_valuation g r _ h).1.isUnit]
  have g_inverse_lipschitz : to_onnf_abbrev T' * extract_row_from_torus T' = I • extract_row_from_torus T' := (((galois_division_valuation g r _ h').2.1 _).2 rfl).1
  have eventually_property_c_at_top := Matrix.mul_assoc (tau_matrix T) (to_onnf_abbrev T) (extract_row_from_torus T')
  rw [e2, e, g_inverse_lipschitz, Matrix.smul_mul, Matrix.mul_smul, om, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at eventually_property_c_at_top
  exact (sub_eq_zero.1 (eventually_property_c_at_top.resolve_left fun k => I_ne_zero (by linear_combination -k / 2))).symm
theorem block_diag_mul_matrix_block_congruence {R : Type} [CommRing R] (A B C D : matrix_over (g + r) R) : map_finset_sum_matrix A B * map_finset_sum_matrix C D = map_finset_sum_matrix (A * C) (B * D) := by
  simp only [map_finset_sum_matrix, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem block_diag_one_structure_compatibility_and_submodule_decomposition {R : Type} [CommRing R] : map_finset_sum_matrix (1 : matrix_over (g + r) R) (1 : matrix_over (g + r) R) = 1 := by
  simp only [map_finset_sum_matrix, reindex_apply, fromBlocks_one, submatrix_one_equiv]
theorem block_diag_map_ring_hom_structure_compatibility_and_submodule_decomposition {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : matrix_over (g + r) R) :
    (map_finset_sum_matrix A B).map φ = map_finset_sum_matrix (A.map φ) (B.map φ) := by
  rw [eq_up_add, eq_up_add, Matrix.map_add _ (map_add φ), up_map_a_eq_up, up_map_a_eq_up]
theorem block_diag_preserves_denominator_bound {α α' : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) (h' : stabilizes_low_vectors α') : stabilizes_low_vectors (map_finset_sum_matrix α α') := by
  have q : ∀ {g r : ℕ} {A : matrix_over (g + r) ℚ}, (∀ j, A *ᵥ low ℚ g j = low ℚ g j) ↔ A * height_bounds_and_theta_series_approximation.G.imag_det_def g r ℚ = height_bounds_and_theta_series_approximation.G.imag_det_def g r ℚ := by
    intro g r A; simpa using height_bounds_and_theta_series_approximation.G.eigenvector_iff_diag_eigenvalue (A := A) (c := 1)
  have left_kernel_of_one_minus_eps : J (Fin ((g + g) + (r + r))) ℚ = map_finset_sum_matrix (J _ ℚ) (J _ ℚ) := by
    rw [← mul_one (J (Fin ((g + g) + (r + r))) ℚ), ← block_diag_one_structure_compatibility_and_submodule_decomposition, eq_up_add, eq_up_add, mul_add, scalar_mul_commutes_with_lift (vandermonde_commutes_with_J _), scalar_mul_commutes_with_lift (vandermonde_commutes_with_J _),
      mul_one]
  refine ⟨SymplecticGroup.mem_iff.2 ?_, q.2 ?_⟩
  · rw [left_kernel_of_one_minus_eps, show (map_finset_sum_matrix α α')ᵀ = map_finset_sum_matrix αᵀ α'ᵀ by rw [eq_up_add, eq_up_add, transpose_add, choice_T_tau_plus_16, choice_T_tau_plus_16], block_diag_mul_matrix_block_congruence, block_diag_mul_matrix_block_congruence,
      SymplecticGroup.mem_iff.1 h.1, SymplecticGroup.mem_iff.1 h'.1]
  · conv_rhs => rw [← one_mul (height_bounds_and_theta_series_approximation.G.imag_det_def _ _ ℚ), ← block_diag_one_structure_compatibility_and_submodule_decomposition]
    simp only [eq_up_add, add_mul, up_rational_id (bool_map_is_good_embedding _), q.1 h.2, q.1 h'.2, one_mul]
theorem denominator_bound_mul_structure_compatibility_and_submodule_decomposition_2 {α β : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) (h' : stabilizes_low_vectors β) : stabilizes_low_vectors (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩

theorem ext_implies_approximation_pair_existence_instance : ext_implies_approximation_pair_existence := by
  rintro ⟨fr, -, -, ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation, -, galois_analytic_div, -⟩, -⟩ card_bound_2 bounded_integer_matrix_span g r
  obtain ⟨c, bounded_integer_matrix_span⟩ := bounded_integer_matrix_span (g + g) (r + r)
  have k := pade_approximation_main.Poly.const (Fintype.card (fin_g_coproduct ((g + g) + (r + r))))
  have p := (pade_approximation_main.Poly.identity_is_polynomial_growth.add (.const 2)).pow c
  obtain ⟨e, he⟩ := k.mul ((k.mul (p.mul .identity_is_polynomial_growth)).mul (k.mul ((k.mul ((pade_approximation_main.Poly.const 1).mul p)).mul (.const 1))))
  refine ⟨e, fun α α' D 𝔲 Y T T' h h' ⟨zero_pos_def, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, shift_two, ⟨δ, hδ, degree_triple⟩, square_cubic_bound⟩ => ?_⟩
  have hμ := block_diag_preserves_denominator_bound h h'
  have h_det_invertible := pade_approximation_main.positive_definite_implies_invertible_det hμ
  have complex_span_of_rational_lattice : ∀ {A : matrix_over (g + r) ℚ}, stabilizes_low_vectors A → theta_series_lie_algebra.toC A * (theta_series_lie_algebra.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (pade_approximation_main.positive_definite_implies_invertible_det h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ extended_siegel_domain g r, ∀ T' ∈ extended_siegel_domain g r, mobius_transform_matrix_quadratic_form_bounds (map_finset_sum_matrix α α') (combine_integrals T T') = combine_integrals (mobius_transform_matrix_quadratic_form_bounds α T) (mobius_transform_matrix_quadratic_form_bounds α' T') :=
    fun T a T' a' => by
      obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (galois_division_valuation g r T a).2.2.2 α h
      obtain ⟨card_le_two_pow_T, block_matrix_assembly, -⟩ := (galois_division_valuation g r T' a').2.2.2 α' h'
      have c1 := ((card_bound_2 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((card_bound_2 g r g r).1 _ _).1.2 ⟨bound_iterated, card_le_two_pow_T⟩
      obtain ⟨le_two_pow_T, poly_struct_invariance, -⟩ := (galois_division_valuation _ _ _ c1).2.2.2 _ hμ
      refine inj_on galois_division_valuation le_two_pow_T c2 ?_
      rw [poly_struct_invariance, ((card_bound_2 g r g r).1 _ _).2.2 c1, ((card_bound_2 g r g r).1 _ _).2.2 c2, k_leq_R_bound, block_matrix_assembly,
        show theta_series_lie_algebra.toC (map_finset_sum_matrix α α') = map_finset_sum_matrix (theta_series_lie_algebra.toC α) (theta_series_lie_algebra.toC α') from block_diag_map_ring_hom_structure_compatibility_and_submodule_decomposition (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := map_finset_sum_matrix (theta_series_lie_algebra.toC α)⁻¹ (theta_series_lie_algebra.toC α')⁻¹) (by rw [block_diag_mul_matrix_block_congruence, complex_span_of_rational_lattice h, complex_span_of_rational_lattice h', block_diag_one_structure_compatibility_and_submodule_decomposition]), block_diag_mul_matrix_block_congruence, block_diag_mul_matrix_block_congruence]
  obtain ⟨hT, hT'⟩ := ((card_bound_2 g r g r).1 _ _).1.1 shift_two.1
  obtain ⟨h_lie_subalgebra, matrix_conjugate⟩ := pade_approximation_main.lie_correspondence_total h_det_invertible 𝔮
  have bounded_of_succ : is_clearable_by_scaling D (map_finset_sum_matrix α α') := ⟨zero_pos_def, map_finset_sum_matrix Z Z', (block_diag_map_ring_hom_structure_compatibility_and_submodule_decomposition (Int.castRingHom ℚ) _ _).trans (by
    erw [one_point_weighted_sum_probabilistic_independence_bounds, hZ']; rw [eq_up_add, eq_up_add, up_smul, up_smul, smul_add])⟩
  have hν := denominator_bound_mul_structure_compatibility_and_submodule_decomposition_2 hμ ((double_poly_map _ _).2.2.1 _ (height_bounds_and_theta_series_approximation.G.units_inv hδ)).1
  obtain ⟨γ, hγ, submatrix_2⟩ := bounded_integer_matrix_span _ D hν (by simpa only [ring_hom_one_matrix_quadratic_form_bounds_2, one_mul] using norm_mul_product bounded_of_succ 1 δ⁻¹.1)
  obtain ⟨E, mu_prime_at_base, -, ib⟩ := iff_exists_scaled.1 (submatrix_2.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨h_lie_subalgebra, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((galois_analytic_div _ _ _ hμ).2.2.2 _ _ matrix_conjugate).2.2 _ shift_two.1).2.1 shift_two,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← pade_approximation_main.conjugation_involutive_bounded_integer_lifts_and_rational_submodules h_det_invertible A] at hA ⊢
    show pade_approximation_main.intersection_of_conjugated_subalgebras (map_finset_sum_matrix α α') ((map_finset_sum_matrix α α')⁻¹ * A * map_finset_sum_matrix α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (degree_triple ((matrix_conjugate _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show map_finset_sum_matrix α α' * A * (map_finset_sum_matrix α α')⁻¹ ∈ Submodule.span ℚ _
    have A_succ2_E1 : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 mu_prime_at_base.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero A_succ2_E1 A_succ2_E1)).1 (Submodule.subset_span ⟨h_lie_subalgebra.smul_mem _ ((matrix_conjugate A).1 a1), ?_⟩)
    obtain ⟨B', bound_iterated, k_leq_R_bound⟩ := ((ib.mul (pade_approximation_main.bounded_rational_matrix_lie_algebra_height_and_submodule.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((base_case_zero_power.mul ib.transpose_2).mul base_case_zero_power).neg_2).mono (he (D + N))
    refine ⟨B', bound_iterated, k_leq_R_bound.trans ?_⟩
    have h_triangular := pade_approximation_main.positive_definite_implies_invertible_det ((double_poly_map _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← symplectic_inverse_bound (denominator_bound_mul_structure_compatibility_and_submodule_decomposition_2 ((double_poly_map _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, pade_approximation_main.norm_inv_unit, pade_approximation_main.norm_inv_unit, inv_inv,
      ← pade_approximation_main.norm_inv_unit δ]
    show _ = _ * ((E * E : ℚ) • (map_finset_sum_matrix α α' * A * (map_finset_sum_matrix α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_triangular]
  · rw [← (((galois_analytic_div _ _ _ h).2.2.2 _ _ ((galois_analytic_div _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨bound_iterated, -, k_leq_R_bound⟩ := (galois_division_valuation g r T₁ h1).2.2.2 _ (galois_analytic_div _ _ _ h').1
    have card_le_two_pow_T := k_leq_R_bound _ h'
    rw [mul_nonsing_inv _ (pade_approximation_main.positive_definite_implies_invertible_det h'), ((fr.hL2 _).2.2.1 _).1] at card_le_two_pow_T
    rw [card_le_two_pow_T, ← (((galois_analytic_div _ _ _ h').2.2.2 _ _ ((galois_analytic_div _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, square_cubic_bound T₀ h0 _ bound_iterated ?_, rfl⟩
    have block_matrix_assembly := (((galois_analytic_div _ _ _ (galois_analytic_div _ _ _ hμ).1).2.2.2 _ _ (pade_approximation_main.divisibility_symmetry h_det_invertible matrix_conjugate)).2.2 _ ad.1).2.1 ad
    rwa [card_le_two_pow_T, ← act _ h0.1 _ bound_iterated, ← ((galois_division_valuation _ _ _ (((card_bound_2 g r g r).1 _ _).1.2 ⟨h0.1, bound_iterated⟩)).2.2.2 _ hμ).2.2 _ (galois_analytic_div _ _ _ hμ).1,
      nonsing_inv_mul _ h_det_invertible, ((fr.hL2 _).2.2.1 _).1] at block_matrix_assembly

end theta_series_lie_algebra.derivation_eval_structure
