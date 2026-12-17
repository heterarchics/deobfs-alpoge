import Proofs.integral_extension_automorphism_2
import Proofs.galois_fixed_field_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
open Matrix data_bundle_almost_complex_lattice_automorphic K
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound multiplicative_submultiplicative has_good_index refined_local_solution_data)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p M M' d d' : ℕ} {y y' y'' z z' : vec_2 D.n ℝ} {α β : sq_matrix D.n ℚ} {γ γ' : gl_int D.n}
  {a a' a'' b k k' η : sq_matrix D.n (contraction_like_map p)}
def algebraic_integrality_condition : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ d α, multiplier_structure D D d α → semiconj_map p α ∈ unit_approximation_set D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.is_pull_family x y E →
  ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E * le_pow_base_bound α = g * E
theorem congruent_mod_N_refl : p_adic_approximation_p_adic_valuation_galois_2 M a a := equiv_iff_valuation.2 fun _ => integral_zero_diff (norm_nonneg _)
theorem relation_M_symmetric (h : p_adic_approximation_p_adic_valuation_galois_2 M a b) : p_adic_approximation_p_adic_valuation_galois_2 M b a := equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 h q).symm
theorem relation_M_transitive (h : p_adic_approximation_p_adic_valuation_galois_2 M a b) (h' : p_adic_approximation_p_adic_valuation_galois_2 M b k) : p_adic_approximation_p_adic_valuation_galois_2 M a k := equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 h q).trans (equiv_iff_valuation.1 h' q)
theorem rel_divisor_down (l : M ∣ M') (h : p_adic_approximation_p_adic_valuation_galois_2 M' a b) : p_adic_approximation_p_adic_valuation_galois_2 M a b := equiv_iff_valuation.2 fun q => (equiv_iff_valuation.1 h q).mono (norm_monotone_divisibility q l)
theorem rel_mul_left (i : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 k) (h : p_adic_approximation_p_adic_valuation_galois_2 M a b) : p_adic_approximation_p_adic_valuation_galois_2 M (k * a) (k * b) := equiv_iff_valuation.2 fun q => by
  rw [← mul_sub]; exact ((i q).mul (equiv_iff_valuation.1 h q) zero_le_one (norm_nonneg _)).mono (one_mul _).le
theorem rel_mul_right (i : ∀ q, norm_bounded_by_p_adic_valuation_galois_2 q 1 k) (h : p_adic_approximation_p_adic_valuation_galois_2 M a b) : p_adic_approximation_p_adic_valuation_galois_2 M (a * k) (b * k) := equiv_iff_valuation.2 fun q => by
  rw [← sub_mul]; exact ((equiv_iff_valuation.1 h q).mul (i q) (norm_nonneg _) zero_le_one).mono (mul_one _).le
theorem rel_scaled_mul (d0 : 0 < d) (d1 : 0 < d') (i : ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q ‖(d : ℚ_[q.1.1])‖⁻¹ k) (j : ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q ‖(d' : ℚ_[q.1.1])‖⁻¹ η)
    (h : p_adic_approximation_p_adic_valuation_galois_2 (M * (d * d')) a b) : p_adic_approximation_p_adic_valuation_galois_2 M (k * (a * η)) (k * (b * η)) := equiv_iff_valuation.2 fun q => by
  have := (norm_self_positive q d0).ne'
  have := (norm_self_positive q d1).ne'
  rw [← mul_sub, ← sub_mul]
  exact ((i q).mul ((equiv_iff_valuation.1 h q).mul (j q) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).mono
    (le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; field_simp))
theorem action_composition_group_action_height_bounds_2 (γ γ' : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance (γ * γ') y = multiplicative_action_instance γ (multiplicative_action_instance γ' y) := by
  rw [← hom_group_action_equiv, ← hom_group_action_equiv, ← hom_group_action_equiv, character_mul_homomorphism, hom_composition_action]
theorem gamma_map_mul_inverse : int_vec_to_rat (1 : gl_int D.n) = 1 := L.gl_int_to_matrix_R_one
theorem gl_rep_one (y : vec_2 D.n ℝ) : multiplicative_action_instance (1 : gl_int D.n) y = y := by rw [← hom_group_action_equiv, gamma_map_mul_inverse, hom_identity_action]
theorem action_inv_right (γ : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by rw [← action_composition_group_action_height_bounds_2, inv_mul_cancel, gl_rep_one]
theorem scalar_inverse_mul_cancel (γ : gl_int D.n) (a : sq_matrix D.n (contraction_like_map p)) : semiconj_map p (int_vec_to_rat γ⁻¹) * (semiconj_map p (int_vec_to_rat γ) * a) = a := by
  rw [← mul_assoc, ← map_preserves_multiplication_p_adic_valuation_galois_2, ← character_mul_homomorphism, inv_mul_cancel, gamma_map_mul_inverse, map_preserves_one_p_adic_valuation_galois_2, one_mul]
theorem unit_mul_inv_eq_one_sieve_and_relation_foundation (h : multiplier_structure D D d α) : le_pow_base_bound α * le_pow_base_bound α⁻¹ = 1 := by rw [← mul_integral_extension_automorphism_4, right_inv_2 h, one_integral_extension_automorphism]
theorem norm_of_unit_mul_inv_eq_one (h : multiplier_structure D D d α) : le_pow_base_bound α⁻¹ * le_pow_base_bound α = 1 := by rw [← mul_integral_extension_automorphism_4, left_inv_2 h, one_integral_extension_automorphism]
def good_homomorphism_data (y : vec_2 D.n ℝ) (a : sq_matrix D.n (contraction_like_map p)) (y' : vec_2 D.n ℝ) (a' : sq_matrix D.n (contraction_like_map p)) : Prop :=
  ∃ d α, Nat.Coprime d p ∧ multiplier_structure D D d α ∧ y' = transpose_2 α y ∧ a' = semiconj_map p α * a
theorem good_homomorphism_data.identity_2 : good_homomorphism_data y a y a := ⟨1, 1, Nat.coprime_one_left p, positive_d, (hom_identity_action y).symm, by rw [map_preserves_one_p_adic_valuation_galois_2, one_mul]⟩
theorem good_homomorphism_data.symm (h : good_homomorphism_data y a y' a') : good_homomorphism_data y' a' y a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  exact ⟨d, α⁻¹, c, inv_integral_extension_automorphism h, by rw [← hom_composition_action, left_inv_2 h, hom_identity_action], by rw [← mul_assoc, inv_det_mul_det_eq_one h, one_mul]⟩
theorem good_homomorphism_data.trans (h : good_homomorphism_data y a y' a') (h' : good_homomorphism_data y' a' y'' a'') : good_homomorphism_data y a y'' a'' := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨d', β, c', h', rfl, rfl⟩ := h'
  exact ⟨_, _, c'.mul_left c, mul_integral_extension_automorphism_3 h' h, (hom_composition_action _ _ _).symm, by rw [map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc]⟩
theorem good_homomorphism_data.mul_preservation (h : good_homomorphism_data y a y' a') (η) : good_homomorphism_data y (a * η) y' (a' * η) :=
  let ⟨d, α, c, h, u, w⟩ := h; ⟨d, α, c, h, u, by rw [w, mul_assoc]⟩
section
variable {v : matrix_degree_bounded.transcendental_witness p}
theorem approximation_from_convergence (h : has_good_index v C y) : multiplicative_submultiplicative v C M 0 y y :=
  let ⟨i, h⟩ := h; ⟨i, h, h, fun _ _ _ => by rw [sub_self, map_zero]; exact zero_lt_one⟩
theorem approximation_symm (h : multiplicative_submultiplicative v C M 0 y y') : multiplicative_submultiplicative v C M 0 y' y :=
  let ⟨i, a, b, h⟩ := h; ⟨i, b, a, fun f u w => by rw [Valuation.map_sub_swap]; exact h f u w⟩
theorem approximation_implies_convergence (h : multiplicative_submultiplicative v C M 0 y y') : has_good_index v C y := let ⟨i, a, _⟩ := h; ⟨i, a⟩
theorem convergence_implies_membership_idempotent_eigenvalue_bounds (h : has_good_index v C y) : y ∈ D.X := let ⟨_, a⟩ := h; a.1
theorem approximation_level_monotone (h3 : 3 ∣ M) (l : M ∣ M') (m : 0 < M') (h : multiplicative_submultiplicative v C M' 0 y y') : multiplicative_submultiplicative v C M 0 y y' := by
  obtain ⟨i, a, b, h⟩ := h
  refine ⟨i, a, b, fun f u w => h f ?_ fun γ g => w γ ⟨set_antitone_in_M l g.1, g.2⟩⟩
  rw [pow_zero, mul_one] at u ⊢
  obtain ⟨k, -, hk⟩ := (C.base M (Nat.pos_of_dvd_of_pos l m) h3).1.full
  obtain ⟨k', matrix_right_inverse, hk'⟩ := (C.base M' m (h3.trans l)).1.full
  have t : ∀ j (P : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous (j * k') → ∃ P' : MvPolynomial (Fin (C.r M')) ℂ,
      P'.IsHomogeneous (k * j) ∧ ∀ y ∈ D.X, MvPolynomial.eval (C.θ M y) P = MvPolynomial.eval (C.θ M' y) P' := fun j P hP => by
    have := (hk _ fun y => MvPolynomial.eval (C.θ M y) P).2 ⟨P, hP, fun _ _ => rfl⟩
    refine (hk' _ _).1 ⟨this.1, fun γ g y hy => (this.2 γ (set_antitone_in_M l g) y hy).trans ?_⟩
    rw [show k * (j * k') = k' * (k * j) by ring]
  refine ⟨u.1, fun y₀ h₀ n₀ => ?_⟩
  obtain ⟨j, P, Q, hP, hQ, nz, e⟩ := u.2 y₀ h₀ n₀
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero matrix_right_inverse.ne'
  obtain ⟨P', p1, p2⟩ := t j (Q ^ k'' * P) (by rw [mul_add, mul_one]; exact (hQ.pow k'').mul hP)
  obtain ⟨Q', q_bracket_bound, pm_identity⟩ := t j (Q ^ (k'' + 1)) (hQ.pow _)
  exact ⟨_, P', Q', p1, q_bracket_bound, by rw [← pm_identity _ h₀, map_pow]; exact pow_ne_zero _ nz, fun y hy n => by
    rw [← pm_identity y hy, ← p2 y hy, map_mul, map_pow, map_pow, ← e y hy n]; ring⟩
def bounded_integer_matrix_independent_structure {R : Type} [CommRing R] (x x' : R →+* v.V) : Prop := ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
variable {R : Type} [CommRing R] {x x' x'' : R →+* v.V} in
theorem bounded_integer_matrix_independent_structure.close_rings_symm (h : bounded_integer_matrix_independent_structure x x') (h' : bounded_integer_matrix_independent_structure x x'') : bounded_integer_matrix_independent_structure x' x'' := fun f => by
  rw [← sub_sub_sub_cancel_left _ _ (x f : ℂ)]; exact Valuation.map_sub_lt _ (h' f) (h f)
variable {R : Type} [CommRing R] {x : R →+* v.V} in
theorem bounded_integer_matrix_independent_structure.identity_2 : bounded_integer_matrix_independent_structure x x := fun _ => by rw [sub_self, map_zero]; exact zero_lt_one
variable [Fact p.Prime] {s : matrix_degree_bounded.CoefficientData} {c : refined_local_solution_data v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem convergence_from (h : c.is_pull_family x y E) : has_good_index v C y := (c.fr _ _ _ h).1
theorem good_theta_instance (h : c.is_pull_family x y E) (h' : c.is_pull_family x' y' E') (n : bounded_integer_matrix_independent_structure x x') : multiplicative_submultiplicative v C M 0 y y' :=
  (c.p_adic_norm_bound x y E h y').2 ⟨x', ⟨⟨E', h'⟩, n⟩, fun _ u =>
    ((c.p_adic_norm_bound x' y' E' h' y').1 (approximation_from_convergence (convergence_from h'))).unique ⟨u.1, n.close_rings_symm u.2⟩ ⟨⟨E', h'⟩, bounded_integer_matrix_independent_structure.identity_2⟩⟩
theorem existence_of_close_ring_hom (h : c.is_pull_family x y E) (n : multiplicative_submultiplicative v C M 0 y y') : ∃ x' E', c.is_pull_family x' y' E' ∧ bounded_integer_matrix_independent_structure x x' :=
  let ⟨x', ⟨⟨E', a⟩, b⟩, _⟩ := (c.p_adic_norm_bound x y E h y').1 n; ⟨x', E', a, b⟩
theorem congruence_group_action_mul (g : γ ∈ D.tag_of M) (h : c.is_pull_family x (multiplicative_action_instance γ y) E) : c.is_pull_family x y (E * le_pow_base_bound (int_vec_to_rat γ)) :=
  ((c.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, (action_inv_right γ y).symm, by
    rw [← eq_int_cast_map, ← is_unit_inverse, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation (unit_for g), Matrix.mul_one]⟩
theorem congruence_inverse_group_action_mul (g : γ ∈ D.tag_of M) (h : c.is_pull_family x y E) : c.is_pull_family x (multiplicative_action_instance γ y) (E * le_pow_base_bound (int_vec_to_rat γ⁻¹)) :=
  congruence_group_action_mul (inv_mem g) ((action_inv_right γ y).symm ▸ h)
theorem matrix_congruence_left_cancellation (h : c.is_pull_family x y E) {g g' : sq_matrix s.N ℂ} (u : g * E = g' * E) : g = g' := mulVec_injective (funext fun z => by
  obtain ⟨z', rfl⟩ : z ∈ LinearMap.range E.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ h).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, u])
variable (v) in
def projection_pair_data (E E' : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := ∃ k : sq_matrix s.N v.V, IsUnit k ∧ matrix_degree_bounded.strict_weight_vanishing k ∧ E' = k.map v.V.subtype * E
omit [Fact p.Prime] in
theorem projection_pair_data.close_rings_symm {E''} (h : projection_pair_data v E E') (h' : projection_pair_data v E E'') : projection_pair_data v E' E'' := by
  obtain ⟨k, u, f, rfl⟩ := h
  obtain ⟨k', u', f', rfl⟩ := h'
  have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
  letI := u.invertible
  exact ⟨k' * k⁻¹, u'.mul (.of_mul_eq_one _ i), fun i j l => BlockTriangular.mul (b := fun i => OrderDual.toDual (s.w i))
    (fun i j l => f' i j l) (blockTriangular_inv_of_blockTriangular fun i j l => f i j l) l, by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc, i, mul_one]⟩
omit [Fact p.Prime] in
theorem projection_pair_data.symm (h : projection_pair_data v E E') : projection_pair_data v E' E := h.close_rings_symm ⟨1, isUnit_one, fun i j l => one_apply_ne fun u => l.ne (u ▸ rfl), by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]⟩
end
variable [Fact p.Prime] (e : p_adic_data_structure D C p)
theorem matrix_weight_support_transitivity (c : M.Coprime p) (h : multiplicative_submultiplicative e.w C (3 * M) 0 y y') (h' : multiplicative_submultiplicative e.w C (3 * M) 0 y' y'') : multiplicative_submultiplicative e.w C (3 * M) 0 y y'' := by
  obtain ⟨a, -, x, E, o⟩ := e.full_system_cond.cover M y' c (approximation_implies_convergence h')
  obtain ⟨_, _, one_le_I_one, n1⟩ := existence_of_close_ring_hom o (approximation_symm h)
  obtain ⟨_, _, one_le_two_pow_nat, shift_two⟩ := existence_of_close_ring_hom o h'
  exact good_theta_instance one_le_I_one one_le_two_pow_nat (n1.close_rings_symm shift_two)
theorem level3_preserves_B_predicate (c : M.Coprime p) (g : γ ∈ D.tag_of 3) (h : multiplicative_submultiplicative e.w C (3 * M) 0 y y') : multiplicative_submultiplicative e.w C (3 * M) 0 (multiplicative_action_instance γ y) (multiplicative_action_instance γ y') := by
  rw [← hom_group_action_equiv, ← hom_group_action_equiv]
  exact (e.M_of.sub_fin_succ M 0 c).2.2 1 (Nat.coprime_one_left p) _ y y' (unit_for g) (by rwa [one_pow, mul_one])
theorem to_witness (c : M.Coprime p) (g : γ ∈ D.tag_of 3) (g' : γ' ∈ D.tag_of 3) (h : multiplicative_submultiplicative e.w C (3 * M) 0 (multiplicative_action_instance γ y) (multiplicative_action_instance γ' y)) :
    p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (int_vec_to_rat γ)) (semiconj_map p (int_vec_to_rat γ')) := by
  have := level3_preserves_B_predicate e c (inv_mem g') h
  rw [action_inv_right, ← action_composition_group_action_height_bounds_2] at this
  have := rel_mul_left (fun _ => base_element_satisfies_condition γ') (embed_det_is_unit (((e.M_of.sub_fin_succ M 0 c).1 y y (approximation_from_convergence (approximation_implies_convergence (approximation_symm this)))).2 _
    (mul_mem (inv_mem g') g) this).1 (hasDerivAt_product_scaled (p := p)))
  rwa [← map_preserves_multiplication_p_adic_valuation_galois_2, ← character_mul_homomorphism, mul_inv_cancel_left, mul_one] at this
def pair_relation_def (y : vec_2 D.n ℝ) (a : sq_matrix D.n (contraction_like_map p)) (y' : vec_2 D.n ℝ) (a' : sq_matrix D.n (contraction_like_map p)) : Prop := ∀ M, 0 < M → M.Coprime p →
  ∃ γ ∈ D.tag_of 3, multiplicative_submultiplicative e.w C (3 * M) 0 (multiplicative_action_instance γ y) y' ∧ p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (int_vec_to_rat γ) * a) a'
variable {e}
theorem pair_relation_def.identity_2 (h : has_good_index e.w C y) : pair_relation_def e y a y a := fun _ _ _ =>
  ⟨1, one_mem _, by rw [gl_rep_one]; exact approximation_from_convergence h, by rw [gamma_map_mul_inverse, map_preserves_one_p_adic_valuation_galois_2, one_mul]; exact congruent_mod_N_refl⟩
theorem pair_relation_def.symm (h : pair_relation_def e y a y' a') : pair_relation_def e y' a' y a := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  exact ⟨γ⁻¹, inv_mem g, by simpa only [action_inv_right] using level3_preserves_B_predicate e c (inv_mem g) (approximation_symm s),
    by simpa only [scalar_inverse_mul_cancel] using rel_mul_left (fun _ => base_element_satisfies_condition γ⁻¹) (relation_M_symmetric u)⟩
theorem pair_relation_def.trans (h : pair_relation_def e y a y' a') (h' : pair_relation_def e y' a' y'' a'') : pair_relation_def e y a y'' a'' := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  obtain ⟨γ', g', s', u'⟩ := h' M m c
  exact ⟨γ' * γ, mul_mem g' g, by rw [action_composition_group_action_height_bounds_2]; exact matrix_weight_support_transitivity e c (level3_preserves_B_predicate e c g' s) s',
    by rw [character_mul_homomorphism, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc]; exact relation_M_transitive (rel_mul_left (fun _ => base_element_satisfies_condition γ') u) u'⟩
theorem good_homomorphism_data.pair_relation_preserves_integrality (h : good_homomorphism_data y a y' a') (i : has_good_index e.w C y) : has_good_index e.w C y' := let ⟨d, α, _, h, u, _⟩ := h; u ▸ e.extract_witness_from_existential_bounded_field_degree_framework d α y h i
theorem good_homomorphism_data.commutation_with (h : good_homomorphism_data y a y' a') (i : a ∈ transfer_structure_congruence D p) : a' ∈ transfer_structure_congruence D p := let ⟨_, _, _, h, _, u⟩ := h; u ▸ target_set_mul_closed (alpha_construction_in_target_set h) i
variable (h3 : 3 < p)
include h3
theorem congruence_implies_equality (h : ∀ M, 0 < M → M.Coprime p → p_adic_approximation_p_adic_valuation_galois_2 (3 * M) a b) : a = b :=
  prime_gt_three_implies_equal hasDerivAt_product_scaled h3 fun M l => rel_divisor_down (Dvd.intro_left 3 rfl) (h M l.1 l.2.2)
theorem mul_mem_of_mem (u : a ∈ unit_approximation_set D p 3) (u' : b * a ∈ unit_approximation_set D p 3) : b ∈ unit_approximation_set D p 3 := by
  simpa only [mul_assoc, right_inverse_in_units_set h3 u.1, mul_one] using modular_set_mul_closed u' (inverse_in_level_set h3 u)
theorem cancel_mul_left (u : k ∈ transfer_structure_congruence D p) (h : a * k = b * k) : a = b := by
  simpa only [mul_assoc, right_inverse_in_units_set h3 u, mul_one] using congrArg (· * k⁻¹) h
theorem good_homomorphism_data.tag_of (h : good_homomorphism_data y a y' a') (u : a ∈ unit_approximation_set D p 3) (u' : a' ∈ unit_approximation_set D p 3) : ∃ γ ∈ D.tag_of 3, y' = multiplicative_action_instance γ y ∧ a' = semiconj_map p (int_vec_to_rat γ) * a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨γ, g, rfl⟩ := lift_to_set_member h c three_pos (abs_le_one_cases h3) (mul_mem_of_mem h3 u u')
  exact ⟨γ, g, hom_group_action_equiv γ y, rfl⟩
theorem pair_relation_def.preserves_mem (h : pair_relation_def e y a y' a') (u : a ∈ unit_approximation_set D p 3) : a' ∈ unit_approximation_set D p 3 := by
  have : a' * a⁻¹ ∈ compatible_subring_structure D p := fun M m c => let ⟨γ, g, _, w⟩ := h M m c; ⟨γ, g, by
    simpa only [mul_assoc, right_inverse_in_units_set h3 u.1, mul_one] using rel_mul_right (integral_iff_unit_everywhere.1 u.2.2) (rel_divisor_down (Dvd.intro_left 3 rfl) w)⟩
  simpa only [mul_assoc, left_inverse_in_units_set h3 u.1, mul_one] using modular_set_mul_closed (unit_in_level_set h3 this) u
theorem mem_via_pairing (g : b ∈ transfer_structure_congruence D p) (u : k ∈ unit_approximation_set D p 3) (u' : k' ∈ unit_approximation_set D p 3) (h : p_adic_approximation_p_adic_valuation_galois_2 3 (b * k) k') (h' : p_adic_approximation_p_adic_valuation_galois_2 1 (b⁻¹ * k') k) :
    b ∈ unit_approximation_set D p 3 := by
  have := rel_mul_right (integral_iff_unit_everywhere.1 u.2.2) h
  have t := rel_mul_right (integral_iff_unit_everywhere.1 u'.2.2) h'
  rw [mul_assoc, right_inverse_in_units_set h3 u.1, mul_one] at this
  rw [mul_assoc, right_inverse_in_units_set h3 u'.1, mul_one] at t
  exact ⟨g, relation_M_transitive this (modular_set_mul_closed u' (inverse_in_level_set h3 u)).2.1, relation_M_transitive t (integral_iff_unit_everywhere.2 fun _ => modular_set_implies_condition (modular_set_mul_closed u (inverse_in_level_set h3 u')))⟩
theorem pair_relation_def.mul_preservation (h : pair_relation_def e y a y' a') (u : a ∈ unit_approximation_set D p 3) (h1 : good_homomorphism_data y (a * η) z k) (h2 : good_homomorphism_data y' (a' * η) z' k') (v : k ∈ unit_approximation_set D p 3)
    (v' : k' ∈ unit_approximation_set D p 3) : pair_relation_def e z k z' k' := fun M m c => by
  obtain ⟨d, α, c1, h1, rfl, rfl⟩ := h1
  obtain ⟨d', β, c2, h2, rfl, rfl⟩ := h2
  have := h1.1
  have := h2.1
  obtain ⟨γ, g, s, w⟩ := h (M * (d * d') ^ 2) (by positivity) (c.mul_left ((c1.mul_left c2).pow_left 2))
  have i : ∀ q : primes_neq_p p, norm_bounded_by_p_adic_valuation_galois_2 q ‖(d : ℚ_[q.1.1])‖⁻¹ η := fun q => by
    have := (integral_iff_unit_everywhere.1 u.2.2 q).mul ((det_is_unit_in_completion (inv_integral_extension_automorphism h1)).mul (modular_set_implies_condition v) (by positivity) zero_le_one) zero_le_one (by positivity)
    rwa [one_mul, mul_one, ← mul_assoc (semiconj_map p _), inv_det_mul_det_eq_one h1, one_mul, ← mul_assoc, left_inverse_in_units_set h3 u.1, one_mul] at this
  have hk := mul_integral_extension_automorphism_3 (mul_integral_extension_automorphism_3 h2 (unit_for g)) (inv_integral_extension_automorphism h1)
  have A : p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (β * int_vec_to_rat γ * α⁻¹) * (semiconj_map p α * (a * η))) (semiconj_map p β * (a' * η)) := by
    rw [map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, ← mul_assoc (semiconj_map p α⁻¹), inv_det_mul_det_eq_one h1, one_mul, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, ← mul_assoc _ a]
    exact rel_scaled_mul h2.1 h1.1 (fun _ => det_is_unit_in_completion h2) i (rel_divisor_down ⟨d * d', by ring⟩ w)
  have B : p_adic_approximation_p_adic_valuation_galois_2 1 ((semiconj_map p (β * int_vec_to_rat γ * α⁻¹))⁻¹ * (semiconj_map p β * (a' * η))) (semiconj_map p α * (a * η)) := by
    rw [det_inv_eq_inv_det hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (right_inv_2 h1), is_unit_inverse, map_preserves_multiplication_p_adic_valuation_galois_2, map_preserves_multiplication_p_adic_valuation_galois_2, mul_assoc, mul_assoc,
      ← mul_assoc (semiconj_map p β⁻¹), inv_det_mul_det_eq_one h2, one_mul, ← mul_assoc _ a']
    exact rel_scaled_mul h1.1 h1.1 (fun _ => det_is_unit_in_completion h1) i (rel_divisor_down ⟨3 * M * d' ^ 2, by ring⟩ (scalar_inverse_mul_cancel γ a ▸ rel_mul_left (fun _ => base_element_satisfies_condition γ⁻¹) (relation_M_symmetric w) :
      p_adic_approximation_p_adic_valuation_galois_2 (3 * (M * (d * d') ^ 2)) _ _))
  obtain ⟨γ', g', t⟩ := lift_to_set_member hk ((c2.mul_left (Nat.coprime_one_left p)).mul_left c1) three_pos (abs_le_one_cases h3)
    (mem_via_pairing h3 (alpha_construction_in_target_set hk) v v' (rel_divisor_down (Dvd.intro M rfl) A) B)
  refine ⟨γ', g', ?_, t ▸ A⟩
  rw [← hom_group_action_equiv, ← t, ← hom_composition_action, mul_assoc, left_inv_2 h1, mul_one, hom_composition_action, hom_group_action_equiv]
  exact (e.M_of.sub_fin_succ M 0 c).2.2 d' c2 _ _ _ h2 (approximation_level_monotone ⟨M * d' ^ 2, by ring⟩ ⟨d ^ 2, by ring⟩ (by positivity) s)
theorem exists_a_prime_for (s : multiplicative_submultiplicative e.w C 3 0 y y') (u : a ∈ unit_approximation_set D p 3) : ∃ a', pair_relation_def e y a y' a' := by
  choose! γ g t using fun M (c : Nat.Coprime M p) => ((e.M_of.sub_fin_succ M 0 c).1 y y' s).1
  have k : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (int_vec_to_rat (γ M)) * a) (semiconj_map p (int_vec_to_rat (γ M')) * a) := fun M M' m c l =>
    have c' := c.coprime_dvd_left l
    rel_mul_right (fun _ => modular_set_implies_condition u) (to_witness e c' (g M c') (g M' c) (matrix_weight_support_transitivity e c' (t M c')
      (approximation_symm (approximation_level_monotone (Dvd.intro M rfl) (mul_dvd_mul_left 3 l) (by positivity) (t M' c)))))
  obtain ⟨a', h⟩ := ultralimit hasDerivAt_product_scaled (fun M => semiconj_map p (int_vec_to_rat (γ M)) * a) fun M M' m c l => rel_divisor_down (Dvd.intro_left 3 rfl) (k M M' m c l)
  exact ⟨a', fun M m c => have c' := (abs_le_one_cases h3).mul_left c
    ⟨γ M, g M c, t M c, relation_M_transitive (k M _ (by positivity) c' (Dvd.intro_left 3 rfl)) (h (3 * M) (by positivity) c')⟩⟩
theorem unique_idempotent_eigenvalue_bounds (l : 3 ∣ M) {c : refined_local_solution_data e.w C e.s M} {x E E'} (h : c.is_pull_family x y E) (h' : c.is_pull_family x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((c.fr _ _ _ h).2.2 _ _).1 h'
  rw [← eq_int_cast_map, embedding_rat_injective (congruence_implies_equality h3 fun N _ c => to_witness e c (set_antitone_in_M l g) (one_mem _) (by
    rw [← u, gl_rep_one]; exact approximation_from_convergence (convergence_from h'))), gamma_map_mul_inverse, one_integral_extension_automorphism, Matrix.mul_one]
theorem over_map_relation (l : 3 ∣ M) (l' : 3 ∣ M') {c : refined_local_solution_data e.w C e.s M} {c' : refined_local_solution_data e.w C e.s M'} {φ g x E E'} (o : matrix_degree_bounded.Over c c' φ g α)
    (h : c.is_pull_family x y E) (h' : c'.is_pull_family (x.comp φ) (transpose_2 α y) E') : projection_pair_data e.w E (E' * le_pow_base_bound α) := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [unique_idempotent_eigenvalue_bounds h3 l u h, unique_idempotent_eigenvalue_bounds h3 l' u' h', Nat.cast_one, one_smul] at w
  exact ⟨g.1.map x, g.isUnit.map x.mapMatrix, fun i j t => (congrArg x (o.2.1 i j t)).trans (map_zero x), w⟩
theorem coprime_over_relation {c c' : refined_local_solution_data e.w C e.s 3} (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {x x' E E'} (cd : d.Coprime p) (hk : multiplier_structure D D d α)
    (h : c.is_pull_family x y E) (h' : c'.is_pull_family x' (transpose_2 α y) E') : projection_pair_data e.w E (E' * le_pow_base_bound α) := by
  have X := convergence_implies_membership_idempotent_eigenvalue_bounds (convergence_from h)
  have o := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  have t := hom_identity_action y
  obtain ⟨a, admissible_from_relation, ξ, φ, g, ⟨F, u⟩, rfl, w⟩ := e.full_system_cond.image_set_under_morphism 1 d α y c' m' x' E' o cd hk X h'
  obtain ⟨b, graded_alg_hom_iterated, index_map_2, φ', g', ⟨F', u'⟩, rfl, w'⟩ := e.full_system_cond.image_set_under_morphism 1 d 1 y c m x E o cd (norm_one_is_unit hk.1) X (t.symm ▸ h)
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.full_system_cond.meet _ a admissible_from_relation b graded_alg_hom_iterated ξ index_map_2 y F F' u u'
  have A := over_map_relation h3 l l v u'' (t.symm ▸ u)
  have B := over_map_relation h3 l l v' u'' (t.symm ▸ u')
  have B' := over_map_relation h3 l dvd_rfl w' u' (t.symm ▸ h)
  rw [one_integral_extension_automorphism, Matrix.mul_one] at A B B'
  exact ((B.close_rings_symm A).close_rings_symm B').close_rings_symm (over_map_relation h3 l dvd_rfl w u h')

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.A
