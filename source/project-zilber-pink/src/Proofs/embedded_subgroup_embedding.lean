import Proofs.siegel_parabolic_covering
import Proofs.siegel_parabolic_block_matrix

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem truncation_preserves_one : submatrix_top_left_sum_type (1 : matrix_over (g + r) ℤ) = 1 :=
  Matrix.submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
def hat (H : derivation_basis_structure) (Γ : Subgroup (multiplicative_submultiplicative g)) (r : ℕ) : Subgroup (multiplicative_submultiplicative (g + r)) where
  carrier := {γ | fixes_low_vectors γ ∧ ∃ γ₀ ∈ Γ, γ₀.1 = submatrix_top_left_sum_type γ.1}
  one_mem' := ⟨fixes_low_vectors.one_2, 1, Γ.one_mem, truncation_preserves_one.symm⟩
  mul_mem' := by
    rintro γ δ ⟨a, γ₀, x, e⟩ ⟨b, δ₀, y, e'⟩
    exact ⟨fixes_low_vectors.mul a b, _, Γ.mul_mem x y, by rw [H.block_mul_decomposition b a, ← e, ← e']; rfl⟩
  inv_mem' := by
    rintro γ ⟨a, γ₀, x, e⟩
    obtain ⟨δ₀, b, c, d⟩ := H.c_vertex_element (fixes_low_vectors.action_preserves_membership a)
    have : δ₀ * γ₀ = 1 := Subtype.ext (by
      rw [show (δ₀ * γ₀).1 = δ₀.1 * γ₀.1 from rfl, e, ← H.top_left_block_equals_original d, ← H.block_mul_decomposition a (fixes_low_vectors.action_preserves_membership a), inv_mul_cancel]
      exact truncation_preserves_one)
    exact ⟨fixes_low_vectors.action_preserves_membership a, δ₀, by rw [eq_inv_of_mul_eq_one_left this]; exact Γ.inv_mem x, (H.top_left_block_equals_original d).symm⟩
theorem hat_membership_via_embedding (H : derivation_basis_structure) {Γ : Subgroup (multiplicative_submultiplicative g)} {N : ℕ} (hN : ∀ γ : multiplicative_submultiplicative g, approx_mod_integer N γ.1 1 → γ ∈ Γ) {γ : multiplicative_submultiplicative (g + r)}
    (p : fixes_low_vectors γ) (h : approx_mod_integer N (submatrix_top_left_sum_type γ.1) 1) : γ ∈ hat H Γ r := by
  obtain ⟨γ₀, b, c, d⟩ := H.c_vertex_element p
  exact ⟨p, γ₀, hN _ (by rwa [← H.top_left_block_equals_original d]), (H.top_left_block_equals_original d).symm⟩
theorem hat_is_subgroup (H : derivation_basis_structure) {Γ : Subgroup (multiplicative_submultiplicative g)} {N : ℕ} (triangular_action_conditions : 0 < N) (hN : ∀ γ : multiplicative_submultiplicative g, approx_mod_integer N γ.1 1 → γ ∈ Γ) :
    is_arithmetically_defined (hat H Γ r) :=
  ⟨fun _ h => h.1, N, triangular_action_conditions, fun γ p h => hat_membership_via_embedding H hN p fun i j => by rw [← truncation_preserves_one (r := r)]; exact h _ _⟩
theorem hat_contains_level_set (H : derivation_basis_structure) (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g (n + 1) M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} {N : ℕ}
    (hN : ∀ γ : multiplicative_submultiplicative g, approx_mod_integer N γ.1 1 → γ ∈ Γ) (dvd_map : N ∣ M) : star_preserves_lie_bracket g (n + 1) M ≤ hat H Γ (n + 1) := fun δ h =>
  hat_membership_via_embedding H hN ((graded_alg_hom_iterated.mem δ).1 h).1 (poly_q.rel_dvd_of_dvd (dvd_map.mul_left 2)
    ((graded_alg_hom_iterated.gamma_component_divisibility δ h).1.resolve_right fun a => n.succ_ne_zero a.1))

def ev_z_eval_one (T : triplet_structure (g + (n + 1))) : Fin g → ℂ := fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)
theorem first_row_of_construction (τ : triplet_structure g) (V : is_product_function g (n + 1) ℝ) (s : triplet_structure (n + 1)) : ev_z_eval_one (scaled_y0 τ V s) = affine_transform τ fun i => V i 0 := by
  funext i
  simp only [ev_z_eval_one, scaled_y0, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
  rfl
theorem diagonal_entry_formula (τ : triplet_structure g) (V : is_product_function g (n + 1) ℝ) (s : triplet_structure (n + 1)) :
    scaled_y0 τ V s (Fin.natAdd g 0) (Fin.natAdd g 0) = s 0 0 - bounded_mem τ fun i => V i 0 := by
  have a : ((real_cast_bound_at_level V.toRows₂)ᵀ * (tau_matrix τ * real_cast_bound_at_level V)) 0 0 = bounded_mem τ fun i => V i 0 := rfl
  have b : ((tau_matrix τ * real_cast_bound_at_level V)ᵀ * real_cast_bound_at_level V.toRows₂) 0 0 = bounded_mem τ fun i => V i 0 := dotProduct_comm _ _
  simp only [scaled_y0, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, a, b, smul_eq_mul]
  ring
theorem add_mul_single_index_vector_analyticity (a b : ℂ) : exp_decay_factor (a + b) = exp_decay_factor a * exp_decay_factor b := poly_q.exp_addition_formula a b
def amf_construction (m : ℕ) (f : triplet_structure g → (Fin g → ℂ) → ℂ) (T : triplet_structure (g + (n + 1))) : ℂ :=
  f (delta_i T) (ev_z_eval_one T) * exp_decay_factor (m * T (Fin.natAdd g 0) (Fin.natAdd g 0))
theorem extended_test_function_evaluation (H : derivation_basis_structure) (f : triplet_structure g → (Fin g → ℂ) → ℂ) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (V : is_product_function g (n + 1) ℝ)
    {s : triplet_structure (n + 1)} (hs : s.IsSymm) : amf_construction m f (scaled_y0 τ V s) = alg_hom_rename m f τ (fun i => V i 0) * exp_decay_factor (m * s 0 0) := by
  rw [amf_construction, H.proj_left_inverse hτ V hs, first_row_of_construction, diagonal_entry_formula, alg_hom_rename, mul_assoc, ← add_mul_single_index_vector_analyticity]
  congr 2; ring
theorem trace_of_scaled_single (m : ℕ) (S : triplet_structure (n + 1)) : weighted_trace ((m : ℚ) • single 0 0 1) S = exp_decay_factor (m * S 0 0) := by
  have : ((m : ℚ) • single 0 0 1 : neighborhood_structure (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = single 0 0 (m : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [weighted_trace, this, trace_single_mul, smul_eq_mul]
theorem block_matrix_product_first_entry {R : Type} [Field R] (p q : is_product_function g (n + 1) R) :
    (qᵀ * J (Fin g) R * p) 0 0 = (fun i => q i 0) ⬝ᵥ J (Fin g) R *ᵥ fun i => p i 0 := by
  rw [Matrix.mul_assoc]; rfl
theorem equivariance_of_extended_test_function (H : derivation_basis_structure) {Γ : Subgroup (multiplicative_submultiplicative g)} {f : triplet_structure g → (Fin g → ℂ) → ℂ} (h : automorphic_transformation_property Γ k m (alg_hom_rename m f))
    {γ : multiplicative_submultiplicative (g + (n + 1))} {γ₀ b κ} (d : structure_block_decomposition γ γ₀ b κ) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (V : is_product_function g (n + 1) ℝ)
    {s : triplet_structure (n + 1)} (hs : s.IsSymm) : amf_construction m f (multiplicative_action_instance γ.1 (scaled_y0 τ V s)) =
      alg_hom_rename m f (multiplicative_action_instance γ₀.1 τ) (toR (omega_is_good γ₀.1) *ᵥ fun i => V i 0) * exp_decay_factor (m * s 0 0) := by
  have a := poly_q.group_action_preserves_subset H.choice_q_H_pi_bound γ₀ hτ
  have prime_bound : (fun i => map_to_real_x (nat_matrix_to_int b) i 0) = fun i => ((b i 0 : ℤ) : ℝ) := by funext i; simp [map_to_real_x, nat_matrix_to_int]
  have e1 : (fun i => (toR (omega_is_good γ₀.1) * V + map_to_real_x (nat_matrix_to_int b)) i 0) =
      (toR (omega_is_good γ₀.1) *ᵥ fun i => V i 0) + fun i => ((b i 0 : ℤ) : ℝ) := by rw [← prime_bound]; rfl
  obtain ⟨x, hx⟩ : ∃ x : ℤ, κ 0 0 = x := by
    have := d.adjoin_matrix 0 0
    have z : ∀ y : fin_g_coproduct g → ℚ, y ⬝ᵥ J (Fin g) ℚ *ᵥ y = 0 := fun y => by
      simp [J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, mul_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, block_matrix_product_first_entry, z, smul_zero, sub_zero] at this
    exact ⟨_, this⟩
  have e2 : coprimality_of_Z_up (omega_is_good γ₀.1) (nat_matrix_to_int b) κ V 0 0 =
      x - alternating_bilinear_form_siegel_parabolic_covering (fun i => ((b i 0 : ℤ) : ℝ)) (toR (omega_is_good γ₀.1) *ᵥ fun i => V i 0) := by
    rw [coprimality_of_Z_up, make_tuple, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, block_matrix_product_first_entry, block_matrix_product_first_entry, prime_bound]
    change ((κ 0 0 : ℚ) : ℝ) + (2 : ℝ)⁻¹ * (alternating_bilinear_form_siegel_parabolic_covering (toR (omega_is_good γ₀.1) *ᵥ fun i => V i 0) _ -
      alternating_bilinear_form_siegel_parabolic_covering _ (toR (omega_is_good γ₀.1) *ᵥ fun i => V i 0)) = _
    rw [hx, alternating_bilinear_form_antisymmetry (fun i => ((b i 0 : ℤ) : ℝ)), Rat.cast_intCast]; ring
  rw [H.action_preserves_structure hτ V hs d, extended_test_function_evaluation H f a _ (hs.add (preserves_symmetry_siegel_parabolic_covering (H.quadratic_form_symmetry_parabolic_decomposition _ _ d.witt_trunc_lift V))), e1, h.2.1 _ a _ fun i => b i 0,
    Matrix.add_apply, real_cast_bound_at_level, Matrix.map_apply, e2, mul_comm (exp_decay_factor _), mul_assoc, ← add_mul_single_index_vector_analyticity, ← mul_one (exp_decay_factor (m * s 0 0)),
    ← show exp_decay_factor ((m * x : ℤ) : ℂ) = 1 from poly_q.exp_int_one _, ← add_mul_single_index_vector_analyticity, alternating_bilinear_form_siegel_parabolic_covering]
  congr 2; push_cast; ring
theorem hat_inherits_invariant_functional (H : derivation_basis_structure) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) {Γ : Subgroup (multiplicative_submultiplicative g)} {f : triplet_structure g → (Fin g → ℂ) → ℂ} (h : jacobi_form_conditions Γ k m f) :
    scalar_jacobi_form_conditions (hat H Γ (n + 1)) k ((m : ℚ) • single 0 0 1) (amf_construction m f) := by
  have j := (((decomposition_preserved_under_polynomial_op g).2 Γ k m f).1 h).2
  refine ⟨(h.holo.comp (f := fun T : Fin (g + (n + 1)) → Fin (g + (n + 1)) → ℂ =>
    (fun i j => T (Fin.castAdd _ i) (Fin.castAdd _ j), fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)))
    (by fun_prop) fun T t => t.2).mul (by simp only [exp_decay_factor, Matrix.of_apply]; fun_prop), ?_, fun T t S s => ?_,
    fun γ p c c0 => ?_⟩
  · rintro γ ⟨p, γ₁, x, e⟩ T t
    obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element p
    obtain rfl : γ₁ = γ₀ := Subtype.ext (e.trans (H.top_left_block_equals_original d))
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [equivariance_of_extended_test_function H j d hτ V hs, j.1 _ x τ hτ, H.denominator_determinant_invariant d, H.proj_left_inverse hτ V hs, extended_test_function_evaluation H f hτ V hs, mul_assoc]
  · obtain ⟨τ, hτ, V, s', hs, rfl⟩ := H.rep t
    change _ = weighted_trace _ S * _
    rw [← H.additive_in_weights hτ V hs, extended_test_function_evaluation H f hτ V hs, extended_test_function_evaluation H f hτ V (hs.add s), trace_of_scaled_single, Matrix.add_apply, mul_add, add_mul_single_index_vector_analyticity]
    ring
  · obtain ⟨γ₀, b, κ, d⟩ := H.c_vertex_element p
    obtain ⟨C, hC⟩ := j.2.2 γ₀ c c0
    refine ⟨C, fun T t embed_to_r_vector => ?_⟩
    have p1 : ((delta_i T).map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      convert embed_to_r_vector.submatrix (Fin.castAdd (n + 1)) using 1
      ext i j; simp [delta_i, Matrix.one_apply]
    have p2 := ((H.ad_J_is_idempotent_cubed g _).1 T t).2.2.1.1 ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef embed_to_r_vector⟩
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [H.proj_left_inverse hτ V hs] at p1
    rw [H.representative_s_projection hτ V hs] at p2
    have two_pow_le_ack_three : 0 < (s 0 0).im := p2.diag_pos (i := 0)
    have pow_four_le_two_pow : ‖exp_decay_factor (m * s 0 0)‖ ≤ 1 := by
      have : (2 * Real.pi * I * (m * s 0 0)).re = -(2 * Real.pi * (m * (s 0 0).im)) := by simp
      rw [exp_decay_factor, Complex.norm_exp, this, Real.exp_le_one_iff, neg_nonpos]
      positivity
    rw [equivariance_of_extended_test_function H j d hτ V hs, H.denominator_determinant_invariant d, H.proj_left_inverse hτ V hs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) pow_four_le_two_pow).trans (hC τ hτ p1 _)

def embed_index_succ (j : Fin n) : optional_ordered_pair (n + 1) := some ⟨(j.succ, j.succ), le_rfl⟩
theorem embed_index_is_single {K : Type} [DivisionRing K] (j : Fin n) : (fun i => (fin_enum_to_poly_ring (embed_index_succ j) i : K)) = Pi.single j.succ 1 := by
  funext i
  simp only [fin_enum_to_poly_ring, embed_index_succ, Option.elim, or_self, Pi.single_apply]
  split_ifs <;> simp
theorem eval_embed_index_succ_computation (j : Fin n) (S : triplet_structure (n + 1)) : weighted_trace (filter_mul_step (embed_index_succ j)) S = ex (S j.succ j.succ / 2) := by
  rw [gram_matrix_quadratic_form_siegel_parabolic_covering, embed_index_is_single]; simp
theorem eval_none_yields_one (S : triplet_structure r) : weighted_trace (filter_mul_step none) S = 1 := by
  rw [show filter_mul_step none = (0 : neighborhood_structure r ℚ) by ext i j; simp [filter_mul_step, fin_enum_to_poly_ring], theta_zero_char]
theorem scalar_single_is_symm_siegel_parabolic_covering_2 (t : ℂ) : (t • single 0 0 1 : triplet_structure (n + 1)).IsSymm :=
  Matrix.IsSymm.smul (by rw [Matrix.IsSymm, transpose_single]) t
theorem exists_decomposition_with_symmetry (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) {p : parameter_triple g n} (h : p ∈ convex_set_univ g n) : ∃ v, p.2.1 = affine_transform p.1 v ∧
    reindexed_product_function p = scaled_y0 p.1 (matrix_map_subtype n v) (theta_log_map p.2.2 + bounded_mem p.1 v • single 0 0 1) ∧ (theta_log_map p.2.2 + bounded_mem p.1 v • single 0 0 1).IsSymm := by
  obtain ⟨τ, z, y⟩ := p
  obtain ⟨v, rfl⟩ := ((decomposition_preserved_under_polynomial_op g).1 τ h.1).1 z
  exact ⟨v, rfl, theta_shift_identity_siegel_parabolic_covering τ v y, (isSymm_diagonal _).add (scalar_single_is_symm_siegel_parabolic_covering_2 _)⟩
theorem pi_single_rational_in_subring (H : derivation_basis_structure) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) {p : parameter_triple g n} (h : p ∈ convex_set_univ g n) : reindexed_product_function p ∈ extended_siegel_domain g (n + 1) ∧ delta_i (reindexed_product_function p) = p.1 := by
  obtain ⟨v, -, e, s⟩ := exists_decomposition_with_symmetry decomposition_preserved_under_polynomial_op h
  rw [e]; exact ⟨H.lift_zero_mem h.1 _ s, H.proj_left_inverse h.1 _ s⟩
theorem co_eval_formula (H : derivation_basis_structure) (bound_iterated : germ_valuation_axioms) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) {p : parameter_triple g n} (h : p ∈ convex_set_univ g n) (x : separating_model_data g M) (j : Fin n) :
    co M (reindexed_product_function p) (embed_index_succ j, x) = rational_theta_series M p.1 x * p.2.2 j := by
  obtain ⟨v, -, e, s⟩ := exists_decomposition_with_symmetry decomposition_preserved_under_polynomial_op h
  have t0 := H.lift_zero_mem h.1 (0 : is_product_function g (n + 1) ℝ) isSymm_zero
  have f_i_nonzero := (co_gaussian_formula (M := M) bound_iterated t0 (none, x)).symm.trans (co_none_eq bound_iterated t0 x)
  rw [eval_none_yields_one, mul_one, H.representative_v_projection h.1 _ isSymm_zero, H.proj_left_inverse h.1 _ isSymm_zero, Matrix.zero_mulVec] at f_i_nonzero
  have z : matrix_map_subtype n v *ᵥ Pi.single j.succ 1 = 0 := by funext i; simp [matrix_map_subtype]
  have w : (theta_log_map p.2.2 + bounded_mem p.1 v • single 0 0 1 : triplet_structure (n + 1)) j.succ j.succ = log (p.2.2 j) / (Real.pi * I) := by
    simp [theta_log_map, (Fin.succ_ne_zero j).symm]
  rw [e, co_gaussian_formula bound_iterated (H.lift_zero_mem h.1 _ s), H.proj_left_inverse h.1 _ s, H.representative_v_projection h.1 _ s, H.representative_s_projection h.1 _ s, embed_index_is_single, z, eval_embed_index_succ_computation, w, f_i_nonzero]
  congr 1
  rw [ex]
  refine Eq.trans (congrArg exp ?_) (exp_log (h.2 j))
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
theorem lift_preserves_integral_siegel_parabolic_covering (H : derivation_basis_structure) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) (f : triplet_structure g → (Fin g → ℂ) → ℂ) {p : parameter_triple g n} (h : p ∈ convex_set_univ g n) :
    amf_construction m f (reindexed_product_function p) = f p.1 p.2.1 := by
  obtain ⟨v, a, e, s⟩ := exists_decomposition_with_symmetry decomposition_preserved_under_polynomial_op h
  have w : (theta_log_map p.2.2 + bounded_mem p.1 v • single 0 0 1 : triplet_structure (n + 1)) 0 0 = bounded_mem p.1 v := by simp [theta_log_map]
  rw [e, extended_test_function_evaluation H f h.1 _ s, w, a]
  change alg_hom_rename m f p.1 v * _ = _
  rw [alg_hom_rename, mul_assoc, ← add_mul_single_index_vector_analyticity, neg_add_cancel]; simp [exp_decay_factor]
theorem symmetric_single_is_scalar_multiple {S : triplet_structure (n + 1)} (h : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (sub_zero_one n)) : ∃ t : ℂ, S = t • single 0 0 1 := by
  refine (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := Submodule.span ℂ {single 0 0 1})).2 ?_ h)).imp
    fun _ => Eq.symm
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hA
  refine Submodule.mem_span_singleton.2 ⟨q, Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem vanishing_measure_bound (H : derivation_basis_structure) (st : power_existence_for_subgroups) (transfer_integral_closure : orbit_stabilizer_axioms) (bound_iterated : germ_valuation_axioms) (main_bounded_result : main_conjecture_unfolded) (weighted_matrix_sum : transcendence_rank_stratification_properties) (decomposition_preserved_under_polynomial_op : automorphic_form_characterization) (G : good_function_structure_probabilistic_independence_bounds g M c 𝒯)
    (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g (n + 1) M 𝒯) (D : cell_lifting_data g (n + 1) M (sub_zero_one n)) {Γ : Subgroup (multiplicative_submultiplicative g)} {N : ℕ} (triangular_action_conditions : 0 < N)
    (hN : ∀ γ : multiplicative_submultiplicative g, approx_mod_integer N γ.1 1 → γ ∈ Γ) (dvd_map : N ∣ M) {Φ : parameter_triple g n → ℂ} (h : Φ ∈ jacobi_forms_set Γ n) :
    F.ring_like_structure_on_relation (convex_set_univ g n) (F.theta_specialization fun p => D.θ (reindexed_product_function p)) {p ∈ convex_set_univ g n | Φ p = 0} := by
  obtain ⟨k, m, s, f, hf, rfl⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, ∀ α ∈ s, ∀ j, α j ≤ A := ⟨∑ α ∈ s, ∑ j, α j, fun α a j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun α : Fin n → ℕ => ∑ j, α j) (fun _ _ => Nat.zero_le _) a)⟩
  obtain ⟨e, e0, holds_quadratic_form_packing_bounds⟩ := wt H st G.compatible_structure_canonical_family (θ := co (r := n + 1) M) fun T t x => co_none_eq bound_iterated t x
  refine separation_sufficient_condition (fun _ h => h.1) fun p hp p_is_nonunit => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 G.compatible_structure_canonical_family).2.2.2.1 p.1 hp.1)
  obtain ⟨Ψ, approximation_bound_3, w⟩ : ∃ Ψ : triplet_structure (g + (n + 1)) → ℂ, (∀ T, Ψ T = ∑ α ∈ s, amf_construction m (f α) T *
      ∏ j, co M T (embed_index_succ j, x) ^ α j * co M T (none, x) ^ (A - α j)) ∧ Ψ ∈ exists_bounded_solution_with_divisibility g M (2 * k + n * A) Set.univ := by
    refine ⟨∑ α ∈ s, amf_construction m (f α) * ∏ j, (fun T => co M T (embed_index_succ j, x)) ^ α j * (fun T => co M T (none, x)) ^ (A - α j),
      fun T => by simp, Submodule.sum_mem _ fun α a => ?_⟩
    have := (subgroup_property_doubling H G (hat_is_subgroup H triangular_action_conditions hN) (hat_inherits_invariant_functional H decomposition_preserved_under_polynomial_op (hf α a))).mul (growth_condition_siegel_parabolic_covering.height_prod_le Finset.univ fun j =>
      ((co_is_approximation H bound_iterated G graded_alg_hom_iterated (embed_index_succ j, x)).pow (α j)).mul ((co_is_approximation H bound_iterated G graded_alg_hom_iterated (none, x)).pow (A - α j)))
    rw [show ∑ j, (α j * 1 + (A - α j) * 1) = n * A by simp [hA α a]] at this
    exact this.shifted_set trivial
  have sc : ∀ (t : ℂ) (α : Fin n → ℕ), α ∈ s → ∀ (y : Fin n → ℂ) (u : ℂ),
      ∏ j, (t * y j) ^ α j * (t * u) ^ (A - α j) = t ^ (n * A) * ∏ j, y j ^ α j * u ^ (A - α j) := fun t α a y u => by
    rw [mul_comm n, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (hA α a j)]
  have c1 := zero_locus_finite_siegel_parabolic_covering bound_iterated main_bounded_result G graded_alg_hom_iterated (pow_preserves_growth_class full_space_dense (d := 0) w e) fun T t T' t' u hu => by
    obtain ⟨y, hy⟩ := (graded_alg_hom_iterated.off T' t').2 none
    obtain ⟨δ, a, rfl⟩ := graded_alg_hom_iterated.sep T t T' t' ⟨u, fun z => hy (by rw [hu, z, zero_smul]; rfl), hu⟩
    have matrix_right_inverse : Ψ (multiplicative_action_instance δ.1 T) = (den δ.1 T).det ^ k * u ^ (n * A) * Ψ T := by
      rw [approximation_bound_3, approximation_bound_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α b => ?_
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      rw [sc u α b, (hat_inherits_invariant_functional H decomposition_preserved_under_polynomial_op (hf α b)).inv δ (hat_contains_level_set H graded_alg_hom_iterated hN dvd_map a) T t]; ring
    rw [Pi.pow_apply, Pi.pow_apply, matrix_right_inverse, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
      ← holds_quadratic_form_packing_bounds δ ((graded_alg_hom_iterated.mem δ).1 a).1 ((graded_alg_hom_iterated.mem δ).1 a).2 T t u hu]
    ring
  have q := ((weighted_matrix_sum g _ M c 𝒯 G _ D).2.1 ⊤).2.1 {T ∈ extended_siegel_domain g (n + 1) | (Ψ ^ e) T = 0}
  rw [Subfield.coe_top] at q
  have c2 := teichmuller_downward (σ := reindexed_product_function) (fun p h => (pi_single_rational_in_subring H decomposition_preserved_under_polynomial_op h).1) (q.2 ⟨c1, fun T t => by
    rw [(((transfer_integral_closure g _).2.2 T t.1).2.2.2.2.2 _ D.symm).2.2.2]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨u, rfl⟩ := symmetric_single_is_scalar_multiple hS
    have matrix_right_inverse : Ψ (T + corner_pair g (u • single 0 0 1)) =
        weighted_trace (r := n + 1) ((m : ℚ) • single 0 0 1) (u • single 0 0 1) * Ψ T := by
      have a : ∀ j, co M (T + corner_pair g (u • single 0 0 1)) (embed_index_succ j, x) = co M T (embed_index_succ j, x) := fun j => by
        rw [(co_is_approximation H bound_iterated G graded_alg_hom_iterated (embed_index_succ j, x)).idx T t.1 _ (scalar_single_is_symm_siegel_parabolic_covering_2 u), eval_embed_index_succ_computation]
        simp [ex, (Fin.succ_ne_zero j).symm]
      have b : co M (T + corner_pair g (u • single 0 0 1)) (none, x) = co M T (none, x) := by
        rw [(co_is_approximation H bound_iterated G graded_alg_hom_iterated (none, x)).idx T t.1 _ (scalar_single_is_symm_siegel_parabolic_covering_2 u), eval_none_yields_one, one_mul]
      rw [approximation_bound_3, approximation_bound_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α y => ?_
      simp only [a, b]
      rw [(hat_inherits_invariant_functional H decomposition_preserved_under_polynomial_op (hf α y)).index T t.1 _ (scalar_single_is_symm_siegel_parabolic_covering_2 u), mul_assoc]; rfl
    refine ⟨(H.matrix_block_embedding t.1 (scalar_single_is_symm_siegel_parabolic_covering_2 u)).1, ?_⟩
    rw [Pi.pow_apply, matrix_right_inverse, mul_pow]
    exact mul_eq_zero_of_right _ t.2⟩)
  have ev : ∀ p ∈ convex_set_univ g n, Ψ (reindexed_product_function p) = rational_theta_series M p.1 x ^ (n * A) * ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j :=
    fun p h => by
      rw [approximation_bound_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α a => ?_
      have := sc (rational_theta_series M p.1 x) α a p.2.2 1
      simp only [mul_one, one_pow] at this
      simp only [co_eval_formula H bound_iterated decomposition_preserved_under_polynomial_op h, co_none_eq bound_iterated (pi_single_rational_in_subring H decomposition_preserved_under_polynomial_op h).1, (pi_single_rational_in_subring H decomposition_preserved_under_polynomial_op h).2]
      rw [this, lift_preserves_integral_siegel_parabolic_covering H decomposition_preserved_under_polynomial_op _ h]; ring
  obtain ⟨φ, a, b, d⟩ := separation_elimination c2 hp fun z => p_is_nonunit ⟨hp, by
    have := z.2.2
    rw [Pi.pow_apply, ev p hp] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff e0.ne' |>.1 this)).resolve_left (pow_ne_zero _ hx)⟩
  refine ⟨φ, a, fun t ht => b t ⟨ht.1, (pi_single_rational_in_subring H decomposition_preserved_under_polynomial_op ht.1).1, ?_⟩, d⟩
  have z : ∑ α ∈ s, f α t.1 t.2.1 * ∏ j, t.2.2 j ^ α j = 0 := ht.2
  rw [Pi.pow_apply, ev t ht.1, z, mul_zero, zero_pow e0.ne']

end theta_series_lie_algebra.siegel_parabolic_covering
