import Proofs.diophantine_approximation_3
import Proofs.seminorm_product_inequality
import Proofs.matrix_spectrum_eigenspace
import Proofs.continuity_lie_algebra_maps
import Proofs.arc_relation_property
import Proofs.pp_radical_adjoint_eigenvalues
import Proofs.lie_commutator_heights

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure
open Matrix Complex Finset almost_complex_lattice_automorphic.L
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference t_pow_r_eq domain_regular_axiom ackermann_growth_bounds_3)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (proj_second_component)
open NormedSpace (exp)

section
variable {n : ℕ} {L : structure_alt_jac n} {y b : vec_2 n ℝ} {N : Seminorm ℝ (vec_2 n ℝ)}
variable (L) in
structure seminorm_structure (y : vec_2 n ℝ) (N : Seminorm ℝ (vec_2 n ℝ)) : Prop where
  sq : ∀ v, N v ^ 2 = v ⬝ᵥ neg_j_times_tau L y *ᵥ v
  cs : ∀ u v, |u ⬝ᵥ neg_j_times_tau L y *ᵥ v| ≤ N u * N v
  z : ∀ v, N v ≤ 0 → v = 0
  commutator_x : ∀ v w, N (ad L ℝ v *ᵥ w) ≤ N v * N w
  kl : ∀ u v, |u ⬝ᵥ transpose_relation L ℝ *ᵥ v| ≤ N u * N v
  J : ∀ w, N (ad L ℝ y *ᵥ w) ≤ N w
  pp : ∀ v, eigenvector_equation L y v → N (ad L ℝ v *ᵥ y) = N v ∧ N v ^ 2 = v ⬝ᵥ transpose_relation L ℝ *ᵥ v
  top : ∀ v, (∀ w, N (ad L ℝ v *ᵥ w) ≤ N w) → N v ^ 2 ≤ n
  unit_factor_two : ∀ v w, eigenvector_equation L y v → eigenvector_equation L y w → 2 * N (ad L ℝ v *ᵥ w) ^ 2 ≤ N v ^ 2 * N w ^ 2
theorem twisted_bilinear_form_eval (u v : vec_2 n ℝ) : u ⬝ᵥ neg_j_times_tau L y *ᵥ v = -(u ⬝ᵥ transpose_relation L ℝ *ᵥ left_mult_conjugation L y *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, neg_j_times_tau]
theorem sq_le_implies_le_seminorm_approximation_decomposition {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (z : 0 ≤ b := by positivity) : a ≤ b := (abs_le_of_sq_le_sq' h z).2
theorem adjoint_matrix_identity (h : y ∈ special_mu_set L) (v : vec_2 n ℝ) : (ad L ℝ v)ᵀ * neg_j_times_tau L y = neg_j_times_tau L y * ad L ℝ (-(left_mult_conjugation L y *ᵥ v)) := by
  rw [neg_j_times_tau, mul_neg, ← mul_assoc, ad_transpose_anti_commute, ad_negation_simultaneous_diagonalization_lie, neg_mul, neg_neg, neg_mul_neg, mul_assoc, mul_assoc, left_mult_matrix_is_invertible h.1, trace_norm_weight h]
theorem seminorm_existence (h : y ∈ special_mu_set L) : ∃ N, seminorm_structure L y N := by
  obtain ⟨N, n1, shift_two, degree_triple⟩ := seminorm_from_posdef_form (posDef_simultaneous_diagonalization_lie h)
  have kl : ∀ u v, |u ⬝ᵥ transpose_relation L ℝ *ᵥ v| ≤ N u * N v := fun u v => by
    have := shift_two u (left_mult_conjugation L y *ᵥ v)
    rwa [twisted_bilinear_form_eval, trace_norm_weight h, abs_neg, (pow_left_inj₀ (apply_nonneg N (left_mult_conjugation L y *ᵥ v)) (apply_nonneg N v) two_ne_zero).1 (by
      rw [n1, n1, twisted_bilinear_form_eval, twisted_bilinear_form_eval, trace_norm_weight h, dot_product_symmetry])] at this
  have j : ∀ w, N (ad L ℝ y *ᵥ w) ^ 2 = -(w ⬝ᵥ neg_j_times_tau L y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ w) := fun w => by
    rw [n1, val_adjugate (adjoint_matrix_identity h y), left_inverse_on_vector, ad_negation_simultaneous_diagonalization_lie, neg_mulVec, mulVec_neg, dotProduct_neg]
  have conditional_select : ∀ v, eigenvector_equation L y v → N v ^ 2 = v ⬝ᵥ transpose_relation L ℝ *ᵥ v := fun v p => by rw [n1, twisted_bilinear_form_eval, p, mulVec_neg, dotProduct_neg, neg_neg]
  refine ⟨N, n1, shift_two, fun v l => by_contra fun o => ?_, fun v w => sq_le_implies_le_seminorm_approximation_decomposition ?_, kl, fun w => sq_le_implies_le_seminorm_approximation_decomposition ?_, fun v p => ⟨?_, conditional_select v p⟩,
    fun v l => ?_, fun v w p q => ?_⟩
  · have : 0 < v ⬝ᵥ _ := (posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos o
    rw [← n1, le_antisymm l (apply_nonneg N v)] at this
    simp at this
  · have := (degree_triple _ _ (adjoint_matrix_identity h (-(left_mult_conjugation L y *ᵥ v)))).1 w
    rwa [mulVec_neg, trace_norm_weight h, neg_neg, ← ad_trace_bilinear_form, mulVec_neg, dotProduct_neg, ← twisted_bilinear_form_eval, ← n1, ← mul_pow] at this
  · have a := twisted_bilinear_form_eval (L := L) (y := y) w (left_mult_conjugation L y *ᵥ w)
    rw [trace_norm_weight h, left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← n1] at a
    linarith [j w, (abs_le.1 (kl w w)).2]
  · refine (pow_left_inj₀ (apply_nonneg N _) (apply_nonneg N v) two_ne_zero).1 ?_
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, map_neg_eq_map, j, anti_commutation_iff.1 p, mulVec_neg, dotProduct_neg, neg_neg, n1]
  · have := (degree_triple _ _ (adjoint_matrix_identity h v)).2 l
    rwa [← ad_trace_bilinear_form, dot_product_symmetry, mulVec_neg, dotProduct_neg, ← twisted_bilinear_form_eval, ← n1] at this
  · have a := p.mono_order h
    have t := left_mult_involution h.1
    have := (degree_triple ((1 - left_mult_conjugation L y) * ad L ℝ v) (ad L ℝ v * (1 - left_mult_conjugation L y)) (by
      rw [transpose_mul, ← mul_assoc (neg_j_times_tau L y), ← p.sym h, transpose_sub, transpose_one, neg_j_times_tau]
      linear_combination (norm := noncomm_ring) (ad L ℝ v)ᵀ * commutes_simultaneous_diagonalization_lie h * left_mult_conjugation L y)).1 w
    rw [show ad L ℝ v * (1 - left_mult_conjugation L y) * ((1 - left_mult_conjugation L y) * ad L ℝ v) = ad L ℝ v * ad L ℝ v + ad L ℝ v * ad L ℝ v +
      (ad L ℝ v * (ad L ℝ v * left_mult_conjugation L y) - ad L ℝ v * left_mult_conjugation L y * ad L ℝ v) by
        linear_combination (norm := noncomm_ring) ad L ℝ v * t * ad L ℝ v - ad L ℝ v * a, trace_add, trace_add, trace_sub,
      trace_mul_comm _ (_ * left_mult_conjugation L y), ← ad_trace_bilinear_form, ← conditional_select v p, ← mulVec_mulVec, sub_mulVec, one_mulVec, q, sub_neg_eq_add, ← two_smul ℝ,
      mulVec_smul, map_smul_eq_mul, Real.norm_two] at this
    linarith
theorem seminorm_structure.swap_sum_components (m : seminorm_structure L y N) (x v : vec_2 n ℝ) : v ⬝ᵥ neg_j_times_tau L x *ᵥ v ≤ (1 + N (x - y)) ^ 4 * N v ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by simp⟩
  have e : left_mult_conjugation L (y + d) *ᵥ v = left_mult_conjugation L y *ᵥ v + (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ d *ᵥ v + ad L ℝ d *ᵥ ad L ℝ y *ᵥ v +
      ad L ℝ d *ᵥ ad L ℝ d *ᵥ v) := by
    simp only [left_mult_conjugation, ad_additive_adjoint_structure_constants, pow_two, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]; module
  have d0 := apply_nonneg N d
  have v0 := apply_nonneg N v
  have a := (neg_le_abs _).trans ((m.kl v _).trans (mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (m.commutator_x d v)) ((m.commutator_x d _).trans (mul_le_mul_of_nonneg_left (m.J v) d0))))
    ((m.commutator_x d _).trans (mul_le_mul_of_nonneg_left (m.commutator_x d v) d0)))) v0))
  rw [add_sub_cancel_left, twisted_bilinear_form_eval, e, mulVec_add, dotProduct_add, neg_add, ← twisted_bilinear_form_eval, ← m.sq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (N v * N d)) (show 0 ≤ 4 + 4 * N d + N d ^ 2 by positivity)]
theorem exponential_map_identity (k : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) : real_to_complex L y b - y - ad L ℝ b *ᵥ (real_to_complex L y b - y) = (2 : ℝ) • ad L ℝ b *ᵥ y := by
  have := (cayley_transform_equation (z := y) k).1 rfl
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
  rw [mulVec_sub]; linear_combination (norm := module) this
theorem seminorm_structure.evaluated_family_in_kernel (m : seminorm_structure L y N) (h : y ∈ special_mu_set L) (p : eigenvector_equation L y b) :
    ‖star (Lie.evaluated_family_in_kernel L y b) ⬝ᵥ (neg_j_times_tau L y).map ofReal *ᵥ Lie.evaluated_family_in_kernel L y b‖ = 2 * N b ^ 2 := by
  have e : ∀ u v, star (unit_conjugate u) ⬝ᵥ (neg_j_times_tau L y).map ofReal *ᵥ unit_conjugate v = (u ⬝ᵥ neg_j_times_tau L y *ᵥ v : ℝ) := fun u v => by
    rw [← mat_vec_mul_commutes_real_embedding]; simp [unit_conjugate, dotProduct]
  have s : ∀ u v, u ⬝ᵥ neg_j_times_tau L y *ᵥ v = v ⬝ᵥ neg_j_times_tau L y *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show (neg_j_times_tau L y)ᵀ = _ from (posDef_simultaneous_diagonalization_lie h).1]
  have j : N (ad L ℝ y *ᵥ b) = N b := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, map_neg_eq_map, (m.pp b p).1]
  refine (congrArg norm ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp only [Lie.evaluated_family_in_kernel, Lie.commutator_x, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, e, s b (_ *ᵥ b), ← m.sq, j, smul_eq_mul, star_def, conj_I]
  push_cast
  linear_combination -(N b : ℂ) ^ 2 * I_mul_I
theorem seminorm_structure.apply_group_element_at_index (m : seminorm_structure L y N) (h : y ∈ special_mu_set L) (k : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.symplectic_change_of_basis L y b t c)
    (l : ∀ a, 1 - t a ^ 2 ≠ 0) : (∀ a, 2 ≤ N (c a) ^ 2) ∧ ∑ a, N (c a) ^ 2 ≤ n ∧ N (real_to_complex L y b - y) ^ 2 =
      ∑ a, 4 * (t a ^ 2 / (1 - t a ^ 2)) * (1 + 2 * (t a ^ 2 / (1 - t a ^ 2))) * N (c a) ^ 2 ∧
      (real_to_complex L y b - y) ⬝ᵥ neg_j_times_tau L y *ᵥ y = ∑ a, 2 * (t a ^ 2 / (1 - t a ^ 2)) * N (c a) ^ 2 := by
  have p : ∀ a, eigenvector_equation L y (c a) := fun a => pp_radical_membership_iff_commuting_power_condition.1 (f.pos a).2.2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin s → vec_2 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ y = u a := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin s → vec_2 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ u a = w a := ⟨_, fun _ => rfl⟩
  have h3 : ∀ a, ad L ℝ (c a) *ᵥ w a = u a := fun a => by
    rw [← hw, ← hu, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f.pos a).2.2.2]
  have o : ∀ a a', a' ≠ a → ad L ℝ (c a') *ᵥ u a = 0 ∧ ad L ℝ (c a') *ᵥ w a = 0 := fun a a' d => by
    have : ad L ℝ (c a') *ᵥ u a = 0 := hu a ▸ (f.weight_equiv_negation _ _ d).2
    exact ⟨this, by rw [← hw, twisted_discriminant, this, show ad L ℝ (c a') *ᵥ c a = 0 from (f.weight_equiv_negation _ _ d).1]; simp [ad_zero_simultaneous_diagonalization_lie]⟩
  have A : ∀ v, ad L ℝ b *ᵥ v = ∑ a, t a • ad L ℝ (c a) *ᵥ v := fun v => by
    simp only [f.sum, ad_finset_sum, sum_mulVec, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]
  have fixed_weight_structure : ∀ a, ad L ℝ b *ᵥ u a = t a • w a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).1, smul_zero]) (by simp), hw]
  have submodule_from_lattice : ∀ a, ad L ℝ b *ᵥ w a = t a • u a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).2, smul_zero]) (by simp), h3]
  have nu : ∀ a, u a ⬝ᵥ neg_j_times_tau L y *ᵥ u a = N (c a) ^ 2 := fun a => by rw [← m.sq, ← hu, (m.pp _ (p a)).1]
  have index_map_apply : ∀ a v, w a ⬝ᵥ neg_j_times_tau L y *ᵥ v = u a ⬝ᵥ neg_j_times_tau L y *ᵥ ad L ℝ (c a) *ᵥ v := fun a v => by rw [← hw, val_adjugate ((p a).sym h)]
  have uy : ∀ a, u a ⬝ᵥ neg_j_times_tau L y *ᵥ y = 0 := fun a => by
    have := ad_skew_orthogonality (L := L) (c a) y y
    rw [hu, dot_product_symmetry y] at this
    rw [twisted_bilinear_form_eval, left_inverse_on_vector]; linarith
  have rotated_exponential : ∀ a, w a ⬝ᵥ neg_j_times_tau L y *ᵥ y = N (c a) ^ 2 := fun a => by rw [index_map_apply, hu, nu]
  have d : real_to_complex L y b - y = ∑ a, (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) := sub_eq_of_eq_add' ((cayley_transform_equation k).2 (by
    have : ∀ a, (1 - ad L ℝ b) *ᵥ (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) = (2 : ℝ) • t a • u a := fun a => by
      have := l a
      rw [mulVec_smul, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, fixed_weight_structure, submodule_from_lattice]
      match_scalars <;> field_simp <;> ring
    simp only [mulVec_add (1 - _) y, mulVec_sum, this, ← smul_sum]
    simp only [← hu, ← A, sub_mulVec, add_mulVec]; module)).symm
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have := m.unit_factor_two _ (u a) (p a) (by rw [← hu, ad_antisymmetric_simultaneous_diagonalization_lie, ← mulVec_neg]; exact ad_y_in_range h _)
    rw [hw, m.sq (w a), index_map_apply, h3, m.sq (u a), nu] at this
    exact le_of_mul_le_mul_right this (pow_pos (lt_of_not_ge fun z => (f.pos a).2.1 (m.z _ z)) 2)
  · have e : N (∑ a, w a) ^ 2 = ∑ a, N (c a) ^ 2 := by
      rw [m.sq, sum_dotProduct]
      exact sum_congr rfl fun a _ => by rw [index_map_apply, mulVec_sum (ad _ _ _), sum_eq_single a (fun a' _ d => (o _ _ d.symm).2) (by simp), h3, nu]
    have := (le_abs_self _).trans (m.cs (∑ a, w a) y)
    simp only [sum_dotProduct, rotated_exponential] at this
    nlinarith [m.top y m.J, sq_nonneg (N (∑ a, w a) - N y)]
  · rw [m.sq]
    nth_rw 1 [d]
    rw [sum_dotProduct]
    refine sum_congr rfl fun a _ => ?_
    have e := congrArg (((1 + t a ^ 2) • u a + (2 * t a) • w a) ⬝ᵥ neg_j_times_tau L y *ᵥ ·) (exponential_map_identity k)
    generalize real_to_complex L y b - y = d at e ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← val_adjugate (k.1.sym h), mulVec_add, fixed_weight_structure, submodule_from_lattice, add_dotProduct,
      smul_dotProduct, uy, rotated_exponential, smul_eq_mul] at e ⊢
    have := l a
    field_simp
    linear_combination 2 * t a * e
  · simp only [d, sum_dotProduct, smul_dotProduct, add_dotProduct, uy, rotated_exponential, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
end

variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ}
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P in
theorem product_at_index_definition {b : vec_2 D.n ℝ} (h : b ∈ Lie.ramsey_countable_set_all D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.symplectic_change_of_basis D.L D.y₀ b t c)
    (q : ∀ i, 0 < 1 - t i ^ 2) : matrix_entrywise_analytic_complex_structure_analytic_matrices.inner_product_of_Z_up D (real_to_complex D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ transpose_relation D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := param_matrix (D := D)
  have e := lie_tower_existence_property _ D.L _ D.mem b h s t c f B hB
  have a := det_conjugation_identity_galois_analytic_approximation hB (digit_weighted_with_piecewise_gamma D (Lie.nat_mul_exp_sub_one_le D.L (Lie.evaluated_family_in_kernel D.L D.y₀ b)) * Lie.nat_mul_exp_sub_one_le D.L (Lie.evaluated_family_in_kernel D.L D.y₀ b))
  rw [Matrix.mul_assoc (digit_weighted_with_piecewise_gamma _ _), ← Matrix.mul_assoc _ (digit_weighted_with_piecewise_gamma _ _), Matrix.mul_assoc _ _ (digit_weighted_with_piecewise_gamma _ _),
    show ∀ M, transpose_relation D.L ℂ * digit_weighted_with_piecewise_gamma D M = Mᴴ * transpose_relation D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ metric_det_is_unit,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [iterated_sum_expansion, E, co_equals_lie D.mem ((lie_eq_x D.mem).le h)]
  refine (congrArg norm (mul_right_cancel₀ (automorphic_forms_lie_algebra.compact_range_matrix_bounds.inner_product_of_Z_up hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem surjectivity_onto_X (hx : x ∈ D.X) (hy : y ∈ D.X) : ∃ b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D.L y, real_to_complex D.L y b = x := (complexify_cone_eq_image (X_mem_domain_of_L hy)).1.le ((on_X_is_X hy).ge hx)
theorem theta_ratio_finset (hx : x ∈ D.X) (hy : y ∈ D.X) {c : ℕ} (hc : 8 * D.n < c) : (0 < t_pow_r_eq D x y ∧ t_pow_r_eq D x y * (1 + coercion_difference D y x / c) ≤ 1 ∧
    1 ≤ t_pow_r_eq D x y * (1 + coercion_difference D y x) ^ c) ∧ coercion_difference D y x ≤ 2 * ((x - y) ⬝ᵥ neg_j_times_tau D.L y *ᵥ y) + ((x - y) ⬝ᵥ neg_j_times_tau D.L y *ᵥ y) ^ 2 ∧
      0 ≤ (x - y) ⬝ᵥ neg_j_times_tau D.L y *ᵥ y := by
  obtain ⟨b, k, rfl⟩ := surjectivity_onto_X hx hy
  have h := X_mem_domain_of_L hy
  have k' := (lie_eq_x h).ge k
  obtain ⟨N, m⟩ := seminorm_existence h
  obtain ⟨s, t, e, f, ht, -⟩ := homogeneous_polynomial_extension_holds _ D.L _ h b k'.1
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 k' i) two_ne_zero)
  obtain ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := m.apply_group_element_at_index h k f fun a => (q a).ne'
  have r : t_pow_r_eq D (real_to_complex D.L y b) y = ∏ a, (1 - t a ^ 2) ^ N (e a) ^ 2 := by
    have a := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.equiv_extension_pointwise_iff arc_relation_property_instance eventual_algebraicity_holds hy hx
    rw [t_pow_r_eq, mul_comm, ← a, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (a.trans_ne (mul_pos (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.positive_galois_analytic_approximation arc_relation_property_instance eventual_algebraicity_holds hy)
      (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.positive_galois_analytic_approximation arc_relation_property_instance eventual_algebraicity_holds hx)).ne'))]
    exact (product_at_index_definition (D := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.bool_flag_fin4 hy) k' f q).trans (prod_congr rfl fun a _ => by rw [(m.pp _ (pp_radical_membership_iff_commuting_power_condition.1 (f.pos a).2.2.1)).2])
  have := fin_n_vector (c := c) (fun a => ⟨q a, div_nonneg (sq_nonneg _) (q a).le, by have := (q a).ne'; field_simp; ring, f1 a⟩)
    (by have : (8 * D.n : ℝ) < c := by exact_mod_cast hc
        linarith) ((m.sq _).symm.trans l_fixes_vector_c)
  rw [r, bracket_mul_vec_commute_phi]
  exact ⟨this.1, this.2, sum_nonneg fun a _ => by have := q a; positivity⟩

theorem seminorm_structure.extract_witness_from_existential_bounded_field_degree_framework {N} (m : seminorm_structure D.L y N) (h : y ∈ special_mu_set D.L) {b} (k : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D.L y) : N b ^ 2 ≤ D.n ∧ N b ≤ N (real_to_complex D.L y b - y) := by
  have A : ∀ w, N (ad D.L ℝ b *ᵥ w) ≤ N w := fun w => sq_le_implies_le_seminorm_approximation_decomposition (by
    have : 0 ≤ w ⬝ᵥ (neg_j_times_tau D.L y * (1 - ad D.L ℝ b ^ 2)) *ᵥ w := ((lie_eq_x h).ge k).2.posSemidef.dotProduct_mulVec_nonneg w
    rwa [← mulVec_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, ← val_adjugate (k.1.sym h), ← m.sq,
      ← m.sq, sub_nonneg] at this)
  have B := (map_sub_le_add N (real_to_complex D.L y b - y) _).trans (add_le_add le_rfl (A (real_to_complex D.L y b - y)))
  rw [exponential_map_identity k, map_smul_eq_mul, Real.norm_two, (m.pp b k.1).1] at B
  exact ⟨m.top b A, by linarith⟩

theorem rational_num_bound (trace_norm_lt_one_implies_x_small : domain_regular_axiom) : ackermann_growth_bounds_3 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := theta_ratio_finset hx hy (c := 8 * n + 4) (by omega)
  have h := X_mem_domain_of_L hy
  obtain ⟨N, m⟩ := seminorm_existence h
  obtain ⟨N', m'⟩ := seminorm_existence (X_mem_domain_of_L hx)
  have e : ∀ v, evaluation_norm_bound D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, evaluation_norm_bound D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.swap_sum_components x v).trans ?_, fun T p spec_condition_a => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [coercion_difference, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((trace_norm_lt_one_implies_x_small D y hy).2.2.1 x hx).2.2.1, coercion_difference, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t spec_condition_a, mul_nonneg n0 spec_condition_a]
  · obtain ⟨b, k, rfl⟩ := surjectivity_onto_X hx hy
    obtain ⟨A, B⟩ := m.extract_witness_from_existential_bounded_field_degree_framework h k
    rw [co_equals_lie h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), coercion_difference, e]
    refine (m.evaluated_family_in_kernel h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.commutator_x v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩

theorem weight_ker_subgroup : matrix_determinant_diophantine_approximation.approximate_eigenvector_condition := fun _ => ⟨400, by norm_num, fun D _ x hx v boolean_component_weight => by
  have h := X_mem_domain_of_L hx
  obtain ⟨N, m⟩ := seminorm_existence h
  have e : ∀ v, coercion_difference D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have eta_pos := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := sq_le_implies_le_seminorm_approximation_decomposition (by rw [e] at boolean_component_weight; push_cast at boolean_component_weight; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := theta_ratio_finset hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ neg_j_times_tau D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [twisted_bilinear_form_eval, left_inverse_on_vector, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, one_le_y_x⟩, basis_product⟩ := (annihilator_is_zero (posDef_simultaneous_diagonalization_lie h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)})
    ((complexify_cone_eq_image D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := X_mem_domain_of_L hy
  have y2 := H y hy one_le_y_x
  have h_zero_set_cover : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (M_nonsingular h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ transpose_relation D.L ℝ *ᵥ v) = 0 := problem_valid.fixed_point_iff_commute_lift (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ transpose_relation D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← ad_smul_linear_bilinear_symplectic_bounds]
      refine (congrArg (fun z => -(z ⬝ᵥ transpose_relation D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => basis_product ⟨exp_ad_preserves_set _ hy, o⟩) one_le_y_x.trans
    rwa [mul_one, mul_zero, add_zero, ad_antisymmetric_simultaneous_diagonalization_lie, neg_dotProduct, neg_neg, ad_skew_orthogonality, neg_eq_zero, dotProduct_comm] at this)
  have def_delta_weighted_term : ad D.L ℝ v *ᵥ y = 0 := by rw [ad_antisymmetric_simultaneous_diagonalization_lie, h_zero_set_cover, neg_zero]
  obtain ⟨N', m'⟩ := seminorm_existence h'
  have h_self_of_nhds_2 : N' (y - v) ≤ 1 / 2 := sq_le_implies_le_seminorm_approximation_decomposition (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.swap_sum_components y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have h_pred : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.commutator_x (y - v) (ad D.L ℝ y *ᵥ w)
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, twisted_discriminant v, def_delta_weighted_term, z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero, sub_zero, ad_antisymmetric_simultaneous_diagonalization_lie, map_neg_eq_map,
      (m'.pp _ (ad_y_in_range h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ def_delta_weighted_term⟩, h_pred⟩
  obtain ⟨b, k, rfl⟩ := surjectivity_onto_X hz hy
  have t : left_mult_conjugation D.L y *ᵥ (real_to_complex D.L y b - y) = real_to_complex D.L y b - y := by
    rw [mulVec_sub, left_inverse_on_vector, left_mult_conjugation, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h_pred _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (left_mult_conjugation D.L y *ᵥ ·) (exponential_map_identity k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (left_mult_matrix_is_invertible h'.1).commutator_x, t, show left_mult_conjugation D.L y *ᵥ b = -b from k.1, left_inverse_on_vector, ad_negation_simultaneous_diagonalization_lie,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • exponential_map_identity k⟩
end almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure
