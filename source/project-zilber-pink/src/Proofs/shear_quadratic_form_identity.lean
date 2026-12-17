import Proofs.theta_series_quadratic_forms_2

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.B
open Matrix Complex matrix_quadratic_form_bounds

variable {g r : ℕ}

theorem antisymmetry_of_J_dot_product (x y : fin_g_coproduct g → ℝ) : x ⬝ᵥ J (Fin g) ℝ *ᵥ y = -(y ⬝ᵥ J (Fin g) ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem transpose_dot_product_swap (B : is_product_function g r ℝ) (m : Fin r → ℝ) (w : fin_g_coproduct g → ℝ) : m ⬝ᵥ Bᵀ *ᵥ w = B *ᵥ m ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem quadratic_form_with_J_identity (B V : is_product_function g r ℝ) (m : Fin r → ℝ) :
    m ⬝ᵥ make_tuple B V *ᵥ m = -2 * (B *ᵥ m ⬝ᵥ J (Fin g) ℝ *ᵥ V *ᵥ m) := by
  rw [make_tuple, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, transpose_dot_product_swap, transpose_dot_product_swap,
    antisymmetry_of_J_dot_product (V *ᵥ m)]
  ring

theorem shear_transform_decomposition (b : is_product_function g r ℚ) (c : neighborhood_structure r ℚ) (y : fin_g_coproduct (g + r) → ℚ) :
    off_diag_param (six_zero_instance 1 b c *ᵥ y) = off_diag_param y - b *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y ∧ factorial_power_bound_inductive_growth_and_conjugacy_bounds (six_zero_instance 1 b c *ᵥ y) = factorial_power_bound_inductive_growth_and_conjugacy_bounds y ∧ sign_form (six_zero_instance 1 b c *ᵥ y) =
      sign_form y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ off_diag_param y - c *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y := by
  have e0 : y ∘ g_inverse_lipschitz g r = Sum.elim (off_diag_param y) (Sum.elim (sign_form y) (-factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) := by
    funext k
    rcases k with i | j | j
    exacts [rfl, rfl, (neg_neg _).symm]
  have e : (six_zero_instance 1 b c *ᵥ y) ∘ g_inverse_lipschitz g r = Sum.elim (off_diag_param y - b *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y) (Sum.elim (sign_form y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ off_diag_param y -
      c *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y) (-factorial_power_bound_inductive_growth_and_conjugacy_bounds y)) := by
    rw [six_zero_instance, fromBlocks_2, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e0, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      fromCols_mulVec_sumElim, fromRows_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.mul_one, one_mulVec, zero_mulVec, zero_add, mulVec_neg, neg_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec]
    funext k
    rcases k with i | j | j
    · simp [sub_eq_add_neg]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    · simp
  exact ⟨funext fun i => congrFun e (.inl i), funext fun j => neg_eq_iff_eq_neg.2 (congrFun e (.inr (.inr j))),
    funext fun j => congrFun e (.inr (.inl j))⟩

theorem toR_preserves_one_theta_series_quadratic_forms : toR (1 : matrix_over g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem shear_invariance_of_quadratic_form (h2 : symplectic_action_axiom) (h3 : orbit_decomposition_axioms) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (y : fin_g_coproduct (g + r) → ℚ) (b : is_product_function g r ℚ)
    (c : neighborhood_structure r ℚ) (hc : c.IsSymm) (hb : ∀ p q : is_product_function g r ℝ, (make_tuple p q).IsSymm) :
    filtration_matroid (mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c) T) (six_zero_instance 1 b c *ᵥ y) = filtration_matroid T y := by
  obtain ⟨a1, a2, -⟩ := (h3 g r).1 T hT
  have a3 := ((h3 g r).2.1 (delta_i T) hT.2 (abs_ev T) _ a2).2.2.2.2 1 (one_mem _) b c hc
  rw [a1, ((h2 g).2.2.1 _).1, toR_preserves_one_theta_series_quadratic_forms, Matrix.one_mul] at a3
  have swap_flag : ∀ a b c : ℂ, ex a * b * ex c = ex (a + c) * b := fun a b c => by rw [exp_addition_formula, mul_right_comm]
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := (h3 g r).2.1 (delta_i T) hT.2 (abs_ev T + map_to_real_x b)
    (at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (abs_ev T)))
    (a2.add (IsSymm.map (A := map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (abs_ev T)) ((hc.map _).add ((hb _ _).smul _)) ofReal))
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := shear_transform_decomposition b c y
  have left_kernel_of_one_minus_eps : map_to_real_x (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [map_to_real_x, J, one_apply, apply_ite]
  have q_bracket_bound : option_elim_nat (off_diag_param y - b *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y) = option_elim_nat (off_diag_param y) - map_to_real_x b *ᵥ option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y) := by
    rw [← matrix_vec_mul_coe_rational_complex]; funext i; simp [option_elim_nat]
  have ev_negation_identity : option_elim_nat (sign_form y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ off_diag_param y - c *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ factorial_power_bound_inductive_growth_and_conjugacy_bounds y) =
      option_elim_nat (sign_form y) - (map_to_real_x b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ option_elim_nat (off_diag_param y) - map_to_real_x c *ᵥ option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y) +
        (2 : ℝ)⁻¹ • (map_to_real_x b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ map_to_real_x b *ᵥ option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y) := by
    rw [← left_kernel_of_one_minus_eps, show (map_to_real_x b)ᵀ = map_to_real_x bᵀ from rfl]
    simp only [← matrix_vec_mul_coe_rational_complex]
    funext i; simp only [option_elim_nat, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [a3, theta_transformation_formula bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, theta_transformation_formula hT, g1, g2, eta2_over_eta3_cubed, q_bracket_bound, ev_negation_identity, lower_tail_sup, lower_tail_sup, add_mulVec, sub_add_add_cancel, swap_flag, swap_flag]
  generalize option_elim_nat (off_diag_param y) = x
  generalize option_elim_nat (factorial_power_bound_inductive_growth_and_conjugacy_bounds y) = m
  generalize option_elim_nat (sign_form y) = β
  refine congrArg (ex · * _) ?_
  have k : -((x - map_to_real_x b *ᵥ m) ⬝ᵥ J (Fin g) ℝ *ᵥ (abs_ev T *ᵥ m + map_to_real_x b *ᵥ m)) +
      (m ⬝ᵥ (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (abs_ev T)) *ᵥ m + m ⬝ᵥ (β - (map_to_real_x b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ x - map_to_real_x c *ᵥ m +
        (2 : ℝ)⁻¹ • (map_to_real_x b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ map_to_real_x b *ᵥ m)) = -(x ⬝ᵥ J (Fin g) ℝ *ᵥ abs_ev T *ᵥ m) + m ⬝ᵥ β := by
    simp only [add_mulVec, smul_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      quadratic_form_with_J_identity, transpose_dot_product_swap, smul_eq_mul]
    linarith [antisymmetry_of_J_dot_product (map_to_real_x b *ᵥ m) x, antisymmetry_of_J_dot_product (map_to_real_x b *ᵥ m) (map_to_real_x b *ᵥ m)]
  have k' := congrArg ofReal k
  rw [ofReal_add, ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, dot_product_coe_complex_theta_series_quadratic_forms m, dot_product_coe_complex_theta_series_quadratic_forms m, dot_product_coe_complex_theta_series_quadratic_forms m, matrix_vec_mul_coe_complex] at k'
  rw [add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination (1 / 2 : ℂ) * k'

def construct_vector_from_key {M : ℕ} (k : coefficient_sum_type g r M) : fin_g_coproduct (g + r) → ℚ := Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j => -fin_enum_to_poly_ring k.1 j)

theorem co_equals_quadratic_form_of_embedding {M : ℕ} (T : triplet_structure (g + r)) (k : coefficient_sum_type g r M) : co M T k = filtration_matroid T (construct_vector_from_key k) := by
  rw [co, construct_vector_from_key]
  congr 3
  funext j
  refine Fin.addCases (fun i => by simp) (fun i => ?_) j
  rcases k with ⟨_ | p, c⟩
  · simp [fin_enum_to_poly_ring]
  · simp only [Fin.addCases_right, fin_enum_to_poly_ring, Option.elim]; split_ifs <;> simp

theorem embedding_projection_properties {M : ℕ} (k : coefficient_sum_type g r M) : option_elim_nat (off_diag_param (construct_vector_from_key k)) = (fun i => ((k.2 i : ℕ) : ℝ) / M) ∧ factorial_power_bound_inductive_growth_and_conjugacy_bounds (construct_vector_from_key k) = fin_enum_to_poly_ring k.1 ∧
    construct_H_from_e (option_elim_nat (sign_form (construct_vector_from_key k))) = 0 := by
  refine ⟨funext ?_, funext fun j => by simp [factorial_power_bound_inductive_growth_and_conjugacy_bounds, construct_vector_from_key], funext fun j => by simp [construct_H_from_e, option_elim_nat, sign_form, construct_vector_from_key]⟩
  rintro (i | i)
  · show ((construct_vector_from_key k (.inl (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [construct_vector_from_key]
  · show ((construct_vector_from_key k (.inr (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [construct_vector_from_key]

theorem co_gaussian_formula {M : ℕ} {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) (k : coefficient_sum_type g r M) : co M T k =
    box_sum_over_finite_set M (delta_i T) (abs_ev T *ᵥ option_elim_nat (fin_enum_to_poly_ring k.1)) k.2 * ex (construct_H_from_e (option_elim_nat (fin_enum_to_poly_ring k.1)) ⬝ᵥ at_5 T *ᵥ construct_H_from_e (option_elim_nat (fin_enum_to_poly_ring k.1)) / 2) := by
  rw [co_equals_quadratic_form_of_embedding, theta_transformation_formula hT, (embedding_projection_properties k).1, (embedding_projection_properties k).2.1, (embedding_projection_properties k).2.2, add_zero]; rfl

theorem co_formula_symmetric_exponential {M : ℕ} {T : triplet_structure (g + r)} (hT : T.IsSymm) (k : coefficient_sum_type g r M) : co M T k =
    witt_vector_iterated_verschiebung (delta_i T) (fun i => ((k.2 i : ℕ) : ℝ) / M) (twist_unit T *ᵥ construct_H_from_e (option_elim_nat (fin_enum_to_poly_ring k.1))) *
      ex (construct_H_from_e (option_elim_nat (fin_enum_to_poly_ring k.1)) ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ construct_H_from_e (option_elim_nat (fin_enum_to_poly_ring k.1)) / 2) := by
  rw [co_equals_quadratic_form_of_embedding, theta_series_sum_decomposition_theta_series_quadratic_forms, tsum_congr (theta_term_factorization_theta_series_quadratic_forms hT _), tsum_mul_right, (embedding_projection_properties k).1, (embedding_projection_properties k).2.1,
    (embedding_projection_properties k).2.2, add_zero]; rfl

theorem as_real_quadratic_form {M : ℕ} (τ : triplet_structure g) (c : separating_model_data g M) : rational_theta_series M τ c = theta_series_sum_theta_series_lie_algebra τ fun i => ((c i : ℕ) : ℝ) / M := by
  rw [rational_theta_series, torus_fourier_theta_series.eval_monomial_eq_theta, complex_lift_theta_series_quadratic_forms]
  congr 1
  funext i; simp

theorem zero_vectors_hom_zero {M : ℕ} (τ : triplet_structure g) : box_sum_over_finite_set M τ 0 = rational_theta_series M τ := funext fun c => by
  rw [box_sum_over_finite_set, lower_tail_sup, as_real_quadratic_form, add_zero]; simp [complex_exponential_at_zero_equals_one]

theorem co_none_eq {M : ℕ} {T : triplet_structure (g + r)} (hT : T.IsSymm) (c : separating_model_data g M) : co M T (none, c) = rational_theta_series M (delta_i T) c := by
  have : construct_H_from_e (option_elim_nat (fin_enum_to_poly_ring (none : optional_ordered_pair r))) = 0 := funext fun j => by simp [construct_H_from_e, option_elim_nat, fin_enum_to_poly_ring]
  rw [co_formula_symmetric_exponential hT, this, mulVec_zero, zero_dotProduct, zero_div, complex_exponential_at_zero_equals_one, mul_one, as_real_quadratic_form, eq_complex_dot]

section Prod
variable {g₁ r₁ : ℕ}

theorem l_function_multiplicativity {s : triplet_structure (g₁ + r₁)} {T : triplet_structure (g + r)} (hs : s ∈ extended_siegel_domain g₁ r₁) (hT : T ∈ extended_siegel_domain g r)
    (y : fin_g_coproduct ((g₁ + g) + (r₁ + r)) → ℚ) : filtration_matroid (combine_integrals s T) y =
      filtration_matroid s (y ∘ Sum.map (box_add_rearrangement g₁ r₁ g r ∘ .inl) (box_add_rearrangement g₁ r₁ g r ∘ .inl)) *
        filtration_matroid T (y ∘ Sum.map (box_add_rearrangement g₁ r₁ g r ∘ .inr) (box_add_rearrangement g₁ r₁ g r ∘ .inr)) := by
  rw [theta_series_sum_decomposition_theta_series_quadratic_forms, theta_series_sum_decomposition_theta_series_quadratic_forms, theta_series_sum_decomposition_theta_series_quadratic_forms, tsum_mul_tsum_of_summable_norm (theta_series_summable_theta_series_quadratic_forms hs _) (theta_series_summable_theta_series_quadratic_forms hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have d : ∀ {R : Type} [CommRing R] (u v : Fin ((g₁ + g) + (r₁ + r)) → R), u ⬝ᵥ v =
      (u ∘ box_add_rearrangement g₁ r₁ g r ∘ .inl) ⬝ᵥ (v ∘ box_add_rearrangement g₁ r₁ g r ∘ .inl) +
        (u ∘ box_add_rearrangement g₁ r₁ g r ∘ .inr) ⬝ᵥ (v ∘ box_add_rearrangement g₁ r₁ g r ∘ .inr) := fun u v =>
    ((box_add_rearrangement g₁ r₁ g r).sum_comp fun k => u k * v k).symm.trans (Fintype.sum_sum_type _)
  have u1 : psi_alpha y (Fin.appendEquiv g₁ g n) ∘ box_add_rearrangement g₁ r₁ g r ∘ .inl =
      psi_alpha (y ∘ Sum.map (box_add_rearrangement g₁ r₁ g r ∘ .inl) (box_add_rearrangement g₁ r₁ g r ∘ .inl)) n.1 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [box_add_rearrangement]
  have double_submodule_via_product : psi_alpha y (Fin.appendEquiv g₁ g n) ∘ box_add_rearrangement g₁ r₁ g r ∘ .inr =
      psi_alpha (y ∘ Sum.map (box_add_rearrangement g₁ r₁ g r ∘ .inr) (box_add_rearrangement g₁ r₁ g r ∘ .inr)) n.2 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [box_add_rearrangement]
  have m : ∀ u : Fin ((g₁ + g) + (r₁ + r)) → ℂ, (combine_integrals s T *ᵥ u) ∘ box_add_rearrangement g₁ r₁ g r =
      Sum.elim (s *ᵥ (u ∘ box_add_rearrangement g₁ r₁ g r ∘ .inl)) (T *ᵥ (u ∘ box_add_rearrangement g₁ r₁ g r ∘ .inr)) := fun u => by
    rw [combine_integrals, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  rw [theta_series_term_theta_series_quadratic_forms, theta_series_term_theta_series_quadratic_forms, theta_series_term_theta_series_quadratic_forms, ← exp_addition_formula, d, d (psi_alpha _ _), d (option_elim_nat _), ← Function.comp_assoc (combine_integrals s T *ᵥ _),
    ← Function.comp_assoc (combine_integrals s T *ᵥ _), m, Sum.elim_comp_inl, Sum.elim_comp_inr, ← u1, ← double_submodule_via_product]
  congr 1
  simp only [ofReal_add, ofReal_div, ofReal_ofNat]
  have k : ∀ a b c d e f : ℂ, (a + b) / 2 + (c + d + (e + f) / 2) = a / 2 + (c + e / 2) + (b / 2 + (d + f / 2)) :=
    fun a b c d e f => by ring
  exact k _ _ _ _ _ _

theorem injective_rational_index_map : Function.Injective (fin_enum_to_poly_ring : optional_ordered_pair r → Fin r → ℚ) := by
  have k : ∀ p q : {p : Fin r × Fin r // p.1 ≤ p.2}, fin_enum_to_poly_ring (some p) = fin_enum_to_poly_ring (some q) → ∀ j,
      j = p.1.1 ∨ j = p.1.2 → j = q.1.1 ∨ j = q.1.2 := fun p q h j hj => by
    by_contra hc
    simpa only [fin_enum_to_poly_ring, Option.elim, if_pos hj, if_neg hc, one_ne_zero] using congrFun h j
  rintro (_ | p) (_ | q) h
  · rfl
  · simpa [fin_enum_to_poly_ring] using congrFun h q.1.1
  · simpa [fin_enum_to_poly_ring] using congrFun h p.1.1
  · have h1 := k p q h _ (.inl rfl)
    have h2 := k p q h _ (.inr rfl)
    have h3 := k q p h.symm _ (.inl rfl)
    have h4 := k q p h.symm _ (.inr rfl)
    have h5 := p.2
    have reduction_coordinate_height_dichotomy := q.2
    simp only [Fin.ext_iff, Fin.le_def] at h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem restrict_to_castAdd_range {R : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) (o : optional_ordered_pair R) : ∃ o' : optional_ordered_pair r, fin_enum_to_poly_ring o' = fin_enum_to_poly_ring o ∘ f := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl⟩
  have hi := fun j k => hf.injective.eq_iff (a := j) (b := k)
  by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(a, b), hf.le_iff_le.1 h⟩, funext fun j => by simp [fin_enum_to_poly_ring, hi]⟩
  · obtain ⟨a, rfl⟩ := ha
    exact ⟨some ⟨(a, a), le_rfl⟩, funext fun j => by simp [fin_enum_to_poly_ring, hi, not_exists.1 hb j]⟩
  · obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(b, b), le_rfl⟩, funext fun j => by simp [fin_enum_to_poly_ring, hi, not_exists.1 ha j]⟩
  · exact ⟨none, funext fun j => by simp [fin_enum_to_poly_ring, not_exists.1 ha j, not_exists.1 hb j]⟩

theorem evaluation_map_disjoint_extension {R r' : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) {f' : Fin r' → Fin R} (hd : ∀ j i, f' j ≠ f i)
    (o' : optional_ordered_pair r) : ∃ o : optional_ordered_pair R, fin_enum_to_poly_ring o ∘ f = fin_enum_to_poly_ring o' ∧ fin_enum_to_poly_ring o ∘ f' = fin_enum_to_poly_ring none := by
  rcases o' with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some ⟨(f a, f b), hf.monotone h⟩, funext fun j => by simp [fin_enum_to_poly_ring, hf.injective.eq_iff],
      funext fun j => by simp [fin_enum_to_poly_ring, hd]⟩

end Prod

theorem bounded_power_submodule_result (h2 : symplectic_action_axiom) (hA : good_uniformization_hypotheses.analytic_sum_exp_series) (h1 : seminorm_axioms) (h3 : orbit_decomposition_axioms) : germ_valuation_axioms := by
  have hc : ∀ {κ : Type} (m : κ → ℚ), construct_H_from_e (option_elim_nat m) = fun j => (m j : ℂ) := fun m => funext fun j => by simp [construct_H_from_e, option_elim_nat]
  refine fun g r => ⟨fun T hT => ⟨fun x b m => ?_, fun y b c hc => shear_invariance_of_quadratic_form h2 h3 hT y b c hc fun p q =>
    ((h1 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1, theta_series_analytic_theta_series_quadratic_forms hA hT, fun M k => ⟨?_, co_none_eq hT.1 _⟩⟩, fun g₁ r₁ M => ?_⟩
  · have e : ∀ k, (Sum.elim x (Sum.elim b (-m)) ∘ (g_inverse_lipschitz g r).symm) (g_inverse_lipschitz g r k) = Sum.elim x (Sum.elim b (-m)) k :=
      fun k => by simp
    generalize Sum.elim x (Sum.elim b (-m)) ∘ (g_inverse_lipschitz g r).symm = Y at e ⊢
    rw [theta_transformation_formula hT, show off_diag_param Y = x from funext fun i => e (.inl i), show sign_form Y = b from funext fun j => e (.inr (.inl j)),
      show factorial_power_bound_inductive_growth_and_conjugacy_bounds Y = m from funext fun j => neg_eq_iff_eq_neg.2 (e (.inr (.inr j))), hc, hc]
    rfl
  · rw [co_gaussian_formula hT, hc]; rfl
  · have s1 : StrictMono (Fin.castAdd r : Fin r₁ → _) := Fin.strictMono_castAdd r
    have s2 : StrictMono (Fin.natAdd r₁ : Fin r → _) := Fin.strictMono_natAdd r₁
    have hd : ∀ (j : Fin r) (i : Fin r₁), Fin.natAdd r₁ j ≠ Fin.castAdd r i := fun j i h => by
      have := congrArg Fin.val h
      have := i.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    choose ρ₁ h_psi_prop_4 using restrict_to_castAdd_range s1
    choose ρ₂ rho_two_exists using restrict_to_castAdd_range s2
    refine ⟨fun k => (ρ₁ k.1, k.2 ∘ Sum.map (Fin.castAdd g) (Fin.castAdd g)),
      fun k => (ρ₂ k.1, k.2 ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)), fun s hs T hT k => ?_, fun k₁ k₂ h => ?_⟩
    · rw [co_equals_quadratic_form_of_embedding, co_equals_quadratic_form_of_embedding, co_equals_quadratic_form_of_embedding, l_function_multiplicativity hs hT]
      congr 2 <;> funext j <;> rcases j with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [construct_vector_from_key, box_add_rearrangement, h_psi_prop_4, rho_two_exists]
    · obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ : ∃ o : optional_ordered_pair (r₁ + r), fin_enum_to_poly_ring o ∘ Fin.castAdd r = fin_enum_to_poly_ring k₁.1 ∧ fin_enum_to_poly_ring o ∘ Fin.natAdd r₁ = fin_enum_to_poly_ring k₂.1 := by
        rcases h with h | h <;> rw [h]
        exacts [(evaluation_map_disjoint_extension s2 (fun j i => (hd i j).symm) _).imp fun _ => And.symm, evaluation_map_disjoint_extension s1 hd _]
      refine ⟨(o, Sum.elim (Fin.append (k₁.2 ∘ .inl) (k₂.2 ∘ .inl)) (Fin.append (k₁.2 ∘ .inr) (k₂.2 ∘ .inr))),
        Prod.ext (injective_rational_index_map ((h_psi_prop_4 o).trans one_le_I_one)) (funext ?_), Prod.ext (injective_rational_index_map ((rho_two_exists o).trans one_le_two_pow_nat)) (funext ?_)⟩ <;>
        rintro (i | i) <;> simp

end theta_series_lie_algebra.B
