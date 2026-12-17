import Proofs.trace_pairing_matrix_properties
import Proofs.block_diagonal_matrix

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
open automorphic_forms_lie_algebra (group_action_separation_structure)
open automorphic_forms_lie_algebra.B (continuous_linear_map_pi_proj low_level_map_evaluation_maps_and_complement_decomposition_3 rho_map_preserves_commutator rho_linear_map_injective commutator_embed_embed rho_z_commute z_map_self_commute embed_rational_commutes_with_toR embed_weight_rational_commutes_with_toR)
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct cast_to_complex toR int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds gl_secondary_theorem)
open approximation_growth_bounds (growth_param_conditions E Le)
open approximation_growth_bounds.U.product_structure_property (φ block_diag_invertibility_iff block_diagonal_map block_diagonal_entry block_diagonal_injective block_matrix_symm_posdef block_diag_real_map_decomposition e2)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g m R : ℕ} (c : group_action_separation_structure D.L D.y₀ g m) {x y v : vec_2 D.n ℝ} {σ : triplet_structure g}

theorem convex_combination_probabilistic_independence_bounds_3 {e : sq_matrix D.n ℝ} (i : e * e = e) (h : ∀ x, e * ad D.L ℝ x = ad D.L ℝ x * e) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    e *ᵥ x + (1 - e) *ᵥ y ∈ D.X := by
  have h' : ∀ x, (1 - e) * ad D.L ℝ x = ad D.L ℝ x * (1 - e) := fun x => by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have k : ∀ x ∈ D.X, e *ᵥ x + (1 - e) *ᵥ y ∈ special_mu_set D.L := fun x hx => by
    obtain ⟨a1, a2⟩ := X_mem_domain_of_L hx
    obtain ⟨bound_iterated, k_leq_R_bound⟩ := X_mem_domain_of_L hy
    have ha := h x
    have hb := h y
    have t := central_element_transpose_relation h
    rw [special_mu_set, Set.mem_setOf, ad_additive_adjoint_structure_constants, central_element_ad_action h, central_element_ad_action h']
    generalize ad D.L ℝ x = a, ad D.L ℝ y = b, transpose_relation D.L ℝ = κ at *
    have m : ∀ a b a' b' : sq_matrix D.n ℝ, e * a = a * e → e * b = b * e →
        (e * a + (1 - e) * b) * (e * a' + (1 - e) * b') = e * (a * a') + (1 - e) * (b * b') := fun a b a' b' p q => by
      linear_combination (norm := noncomm_ring) (i * (a - b) - e * p - (1 - e) * q) * (a' - b')
    refine ⟨by rw [pow_three, m a b a b ha hb, m a b _ _ ha hb, ← pow_three, ← pow_three, a1, bound_iterated, mul_neg, mul_neg, neg_add], ?_⟩
    have f : -(κ * (1 + (2 : ℝ) • (e * a + (1 - e) * b) ^ 2)) = eᴴ * -(κ * (1 + (2 : ℝ) • a ^ 2)) * e +
        (1 - e)ᴴ * -(κ * (1 + (2 : ℝ) • b ^ 2)) * (1 - e) := by
      rw [sq, m a b a b ha hb, conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) t * ((1 + (2 : ℝ) • a ^ 2) * e - (1 + (2 : ℝ) • b ^ 2) * (1 - e)) + (2 : ℝ) • (κ * (i + i * a ^ 2 +
        i * b ^ 2 - e * (ha * a + a * ha) + (1 - e) * (hb * b + b * hb)))
    have p1 := a2.posSemidef.conjTranspose_mul_mul_same e
    have p2 := k_leq_R_bound.posSemidef.conjTranspose_mul_mul_same (1 - e)
    rw [f]
    refine .of_dotProduct_mulVec_pos (p1.add p2).1 fun v v0 => ?_
    have q : ∀ Q A : sq_matrix D.n ℝ, star v ⬝ᵥ (Aᴴ * Q * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v := fun Q A => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [add_mulVec, dotProduct_add]
    by_cases z : e *ᵥ v = 0
    · exact add_pos_of_nonneg_of_pos (p1.dotProduct_mulVec_nonneg v) (q _ _ ▸ k_leq_R_bound.dotProduct_mulVec_pos (by
        rwa [sub_mulVec, one_mulVec, z, sub_zero]))
    · exact add_pos_of_pos_of_nonneg (q _ _ ▸ a2.dotProduct_mulVec_pos z) (p2.dotProduct_mulVec_nonneg v)
  exact (on_X_is_X hy).le ((isPreconnected_connectedComponentIn.image (fun x => e *ᵥ x + (1 - e) *ᵥ y) (Continuous.continuousOn
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const))).subset_connectedComponentIn
    ⟨y, hy, by simp [sub_mulVec]⟩ (by rintro _ ⟨x, hx, rfl⟩; exact k x hx) ⟨x, hx, rfl⟩)

theorem proportional_entries_from (hy : y ∈ D.X) (o : c.morphism_compatibility_structure σ y) (p : v ∈ D.pp y) (v0 : v ≠ 0) {a : ℝ} (e : alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ v = a • v) :
    ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k := by
  obtain ⟨s, t, u, f, -, A_factorial_bound⟩ := homogeneous_polynomial_extension_holds _ D.L y (X_mem_domain_of_L hy) v ((lie_instance D y hy).2.1.ge p)
  have st : ∀ z, ∀ x ∈ LinearMap.eqLocus (alternating_bilinear_form_siegel_parabolic_covering c ℝ).mulVecLin (a • LinearMap.id),
      Lie.commutator_x D.L ℝ z x ∈ LinearMap.eqLocus (alternating_bilinear_form_siegel_parabolic_covering c ℝ).mulVecLin (a • LinearMap.id) := fun z x (h : alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ x = a • x) =>
    show alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ ad D.L ℝ z *ᵥ x = a • ad D.L ℝ z *ᵥ x by rw [mulVec_mulVec, normalized_trace_commutes_with_ad, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨i⟩ : Nonempty (Fin s) := not_isEmpty_iff.1 fun _ => v0 (f.sum.trans (Finset.sum_of_isEmpty _))
  replace A_factorial_bound : alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ u i = a • u i := A_factorial_bound _ (fun x _ => st x) (st y) e i
  obtain ⟨-, u0, u1, double_submodule_via_product⟩ := f.pos i
  generalize u i = w at A_factorial_bound u0 u1 double_submodule_via_product
  have j := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ o.1.1).1
  have h1 := automorphic_forms_lie_algebra.U.coefficient_true_branch period_domain_axiom_holds_matrix_quadratic_form_bounds o w
  have h2 := commutator_embed_embed c y w
  have k := congrArg (continuous_linear_map_pi_proj ℝ c) double_submodule_via_product
  rw [show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w = -w from lie_pp_iff.1 u1, map_neg, neg_neg] at h1
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, rho_map_preserves_commutator, rho_map_preserves_commutator c w (_ *ᵥ y), ad_antisymmetric_simultaneous_diagonalization_lie, map_neg] at k
  rw [← o.2] at h2
  have analytic : continuous_linear_map_pi_proj ℝ c w * cast_to_complex σ = -(cast_to_complex σ * continuous_linear_map_pi_proj ℝ c w) := by
    linear_combination (norm := noncomm_ring) j * continuous_linear_map_pi_proj ℝ c w * cast_to_complex σ - cast_to_complex σ * h1
  rw [show continuous_linear_map_pi_proj ℝ c (ad D.L ℝ y *ᵥ w) = -(continuous_linear_map_pi_proj ℝ c w * cast_to_complex σ) by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (analytic - h2), neg_neg] at k
  have one_le_two_pow_nat : (4 : ℝ) • continuous_linear_map_pi_proj ℝ c w ^ 3 = continuous_linear_map_pi_proj ℝ c w := by
    generalize cast_to_complex σ = J, continuous_linear_map_pi_proj ℝ c w = A at k j analytic
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * analytic) - A * analytic * A) * J
  have β : (4 : ℝ) • ad D.L ℝ w ^ 5 + ad D.L ℝ w = (5 : ℝ) • ad D.L ℝ w ^ 3 := mulVec_injective (funext fun x => rho_linear_map_injective c (by
    simp only [add_mulVec, smul_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec, map_add, map_smul, rho_map_preserves_commutator]
    generalize continuous_linear_map_pi_proj ℝ c w = A, continuous_linear_map_pi_proj ℝ c x = X at one_le_two_pow_nat
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) A * A * one_le_two_pow_nat * X - one_le_two_pow_nat * X - (5 : ℝ) • (A * one_le_two_pow_nat * X * A) - (10 : ℝ) • (A * A * X * one_le_two_pow_nat) +
      (10 : ℝ) • (one_le_two_pow_nat * X * A * A) + (5 : ℝ) • (A * X * one_le_two_pow_nat * A) - X * one_le_two_pow_nat * A * A + X * one_le_two_pow_nat))
  have t0 := pairing_via_trace_product c w w
  rw [← inverse_times_normalized_gives_trace, ← mulVec_mulVec, A_factorial_bound, mulVec_smul, dotProduct_smul, ad_trace_bilinear_form, smul_eq_mul] at t0
  have mem_A_zero_iff : continuous_linear_map_pi_proj ℝ c w ≠ 0 := fun z => u0 (rho_linear_map_injective c (z.trans (map_zero _).symm))
  generalize continuous_linear_map_pi_proj ℝ c w = A, ad D.L ℝ w = B at one_le_two_pow_nat β t0 mem_A_zero_iff
  have t1 := automorphic_forms_lie_algebra.compact_range_matrix_bounds.idempotent_real_matrix_trace_bound (e := (4 : ℝ) • (A * A)) (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (one_le_two_pow_nat * A))
  have t2 := automorphic_forms_lie_algebra.compact_range_matrix_bounds.idempotent_real_matrix_trace_bound (e := (4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B)) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 / 9 : ℝ) • B ^ 3 + (1 / 3 : ℝ) • B) * β)
  have sum_bounded_by_next_growth := automorphic_forms_lie_algebra.compact_range_matrix_bounds.idempotent_real_matrix_trace_bound (e := (16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((64 / 9 : ℝ) • B ^ 3 - (16 / 3 : ℝ) • B) * β)
  have height_zero_real : ((4 : ℝ) • (A * A)).rank ≠ 0 := fun z => mem_A_zero_iff (by
    have : ((4 : ℝ) • (A * A)).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)
    rw [← one_le_two_pow_nat, pow_three', ← smul_mul_assoc, toLin'.map_eq_zero_iff.1 this, zero_mul])
  have r1 := rank_le_card_width ((4 : ℝ) • (A * A))
  have r2 := rank_le_width ((4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B))
  have minimum_exponential_sum_implies_zero_derivative := rank_le_width ((16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4)
  simp only [trace_sub, trace_smul, smul_eq_mul, Fintype.card_sum, Fintype.card_fin] at t1 t2 sum_bounded_by_next_growth r1
  generalize Matrix.rank ((4 : ℝ) • (A * A)) = i, Matrix.rank (_ - (1 / 3 : ℝ) • (B * B)) = k₁ at *
  generalize Matrix.rank (_ - (16 / 3 : ℝ) • B ^ 4) = k₂ at *
  have q : a * (4 * k₁ + k₂ : ℕ) = i := by push_cast; linear_combination t1 + 4 * t0 - a * (4 * t2 + sum_bounded_by_next_growth)
  have kappa_injective : ((4 * k₁ + k₂ : ℕ) : ℝ) ≠ 0 := right_ne_zero_of_mul (q.trans_ne (Nat.cast_ne_zero.2 height_zero_real))
  exact ⟨i, _, by omega, r1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 kappa_injective), by omega, eq_div_of_mul_eq kappa_injective q⟩

theorem existence_of_commuting_projection {n : ℕ} {Q T G : sq_matrix n ℝ} (C : idempotent_projection_properties Q T) {l : ℝ} (h : (T - l • 1) * (T - l • 1) * G * ((T - l • 1) * (T - l • 1)) =
    (T - l • 1) * (T - l • 1)) : 1 - (T - l • 1) * G * (T - l • 1) = C.E l := by
  have e : T - l • 1 = C.F (id - l • 1) := by rw [map_sub, C.id, map_smul, map_one]
  have k : C.F (id - l • 1)⁻¹ * ((T - l • 1) * (T - l • 1)) = T - l • 1 := by
    rw [e, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun x => (mul_assoc _ _ _).symm.trans (inv_mul_mul_self _))
  refine C.ext' fun a _ v ev => ?_
  have n : (T - l • 1) *ᵥ v = (a - l) • v := by rw [sub_mulVec, ev, smul_mulVec, one_mulVec, sub_smul]
  generalize T - l • 1 = ν at h k n
  by_cases z : a = l
  · rw [sub_mulVec, ← mulVec_mulVec, n, ← z, C.spectral_idempotent_fixes_eigenvector ev, sub_self, zero_smul, mulVec_zero, sub_zero, one_mulVec]
  · rw [C.exp_four_i_u_ne_zero ev z, ← smul_eq_zero_iff_right (sub_ne_zero.2 z), ← mulVec_smul, ← n, mulVec_mulVec, show (1 - ν * G * ν) * ν = 0 by
      linear_combination (norm := noncomm_ring) k * G * ν * ν - C.F (id - l • 1)⁻¹ * h - k, zero_mulVec]
theorem division_uniqueness_mod_q {n : ℕ} {A B : sq_matrix n ℚ} (h : map_to_real_x A = map_to_real_x B) : A = B := Matrix.map_injective Rat.cast_injective h
variable {c}
theorem height_bind_le (lin : bounded_coefficient_growth) (on : automorphic_forms_lie_algebra.local_trivialization_exists) (n : witt_congruence_pair D R) (s : coefficients_bounded_by_fast_growing_bounds_algebraic c R) : ∃ j ≤ E 1 R, ∃ (ε : Fin j → sq_matrix D.n ℚ) (q : ℕ), 0 < q ∧ q ≤ E 1 R ∧
    (∀ i, map_to_real_x (ε i) * map_to_real_x (ε i) = map_to_real_x (ε i) ∧ (∀ x, map_to_real_x (ε i) * ad D.L ℝ x = ad D.L ℝ x * map_to_real_x (ε i)) ∧ ∀ a b, rational_bounded_by (E 5 R) (ε i a b)) ∧
    (∀ x, (∀ i, ε i *ᵥ x = 0) → x = 0) ∧ ∀ y ∈ D.X, ∀ v ∈ D.pp y, ∑ i, alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ map_to_real_x (ε i) *ᵥ v = (q : ℝ) • v := by
  classical
  have b := n.1
  have n1 := n.2.1.1
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  obtain ⟨Q, q_bracket_bound, pm_identity⟩ : ∃ Q : Finset ℚ, Q.card ≤ (g + g) * (5 * D.n) ∧ ∀ a, a ∈ Q ↔
      ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k :=
    ⟨(Finset.Ioc 0 (g + g) ×ˢ Finset.Ioc 0 (5 * D.n)).image fun p => p.1 / p.2, Finset.card_image_le.trans (by simp), fun a => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.exists, and_assoc, eq_comm]⟩
  have x1 : Le 1 R (g + g) := .add (.le_of_le_R s.1) (.le_of_le_R s.1)
  have c0_prime_bound : Le 1 R (5 * D.n) := .mul .rational_num_bound (.le_of_le_R n1)
  have : ∀ a : Q, ∃ (μ : ℕ) (e : sq_matrix D.n ℚ), 0 < μ ∧ μ ≤ (g + g).factorial * (5 * D.n) ∧ μ * a.1 = (g + g).factorial ∧ matrix_entry_bound_diophantine_approximation_bounds_7 10 (E 4 R) e ∧
      ∀ y (C : idempotent_projection_properties (neg_j_times_tau D.L y) (alternating_bilinear_form_siegel_parabolic_covering c ℝ)), map_to_real_x e = C.E a.1 := fun ⟨a, ha⟩ => by
    obtain ⟨i, k, i0, i_two_ge_one, kappa_injective, matrix_right_inverse, e⟩ := (pm_identity a).1 ha
    obtain ⟨μ, hμ⟩ := Nat.dvd_factorial i0 i_two_ge_one
    have ν : matrix_entry_bound_diophantine_approximation_bounds_7 13 (E 2 R) (alternating_bilinear_form_siegel_parabolic_covering c ℚ - a • 1) := (specific_trace_property lin n s).sub_2 (matrix_entry_bound_diophantine_approximation_bounds_7.smul (.le_of_le_R (bounded_iff_rat_decomposition.2 ⟨i, k, Nat.le_add_right_of_le i_two_ge_one, kappa_injective,
      Nat.le_add_left_of_le matrix_right_inverse, by simpa using e⟩) (approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum b (x1.add c0_prime_bound).mono))) .one_2)
    obtain ⟨G, g1, g2⟩ := lin _ _ (E 3 R) _ (b.E 3) (approximation_growth_bounds.le_R_implies_le_E 3 l) (approximation_growth_bounds.le_R_implies_le_E 3 l) fun x y => (ν.mul (b.E 2) (approximation_growth_bounds.le_R_implies_le_E 2 l) ν x y).approximate_function b
    have ν' : matrix_entry_bound_diophantine_approximation_bounds_7 0 (E 4 R) (alternating_bilinear_form_siegel_parabolic_covering c ℚ - a • 1) := fun x y => .le_of_le_R ((ν x y).approximate_function b) (approximation_growth_bounds.up le_rfl)
    have mu_is_nonzero : 0 < μ := Nat.pos_of_mul_pos_left (hμ ▸ Nat.factorial_pos _)
    rw [approximation_growth_bounds.E_add_cancel] at g2
    refine ⟨μ * k, 1 - (alternating_bilinear_form_siegel_parabolic_covering c ℚ - a • 1) * G * (alternating_bilinear_form_siegel_parabolic_covering c ℚ - a • 1), by positivity, Nat.mul_le_mul (hμ ▸ Nat.le_mul_of_pos_left _ i0) matrix_right_inverse,
      by simp only [hμ, e]; push_cast; field_simp, matrix_entry_bound_diophantine_approximation_bounds_7.one_2.sub_2 ((ν'.mul (b.E 4) (approximation_growth_bounds.le_R_implies_le_E 4 l) fun x y => .le_of_le_R (g2 x y) le_rfl).mul (b.E 4)
        (approximation_growth_bounds.le_R_implies_le_E 4 l) ν'.mono), fun y C => ?_⟩
    have r : map_to_real_x (alternating_bilinear_form_siegel_parabolic_covering c ℚ - a • 1) = alternating_bilinear_form_siegel_parabolic_covering c ℝ - (a : ℝ) • 1 := by
      rw [← base_change_rational_to_real]
      ext i j
      simp only [map_to_real_x, map_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs <;> simp
    replace g1 := congrArg map_to_real_x g1
    simp only [rat_det_mul, r] at g1
    rw [← existence_of_commuting_projection C g1, ← r, ← rat_det_mul, ← rat_det_mul, ← coe_matrix_one]
    exact Matrix.map_sub _ Rat.cast_sub _ _
  choose μ e mu_is_nonzero μ1 μ2 e1 e2 using this
  have e0 : map_to_real_x (1 - ∑ a, e a) = 1 - ∑ a, map_to_real_x (e a) := by
    rw [← coe_matrix_one]; ext; simp only [map_to_real_x, map_apply, Matrix.sub_apply, Matrix.sum_apply, Rat.cast_sub, Rat.cast_sum]
  have A_factorial_bound := fun y (hy : y ∈ D.X) => simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy)) (commute_scaled_matrix c y)
  obtain ⟨C⟩ := A_factorial_bound _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  have exp_decay_factor : ∀ a a', map_to_real_x (e a) * map_to_real_x (e a') = if a = a' then map_to_real_x (e a) else 0 := fun a a' => mulVec_injective (funext fun v => by
    change _ *ᵥ v = _ *ᵥ v
    rw [← mulVec_mulVec, e2 a _ C, e2 a' _ C]
    split_ifs with h
    · rw [h, C.spectral_idempotent_fixes_eigenvector (C.spectral_idempotent_eigenvector _ v)]
    · rw [C.exp_four_i_u_ne_zero (C.spectral_idempotent_eigenvector _ v) fun o => h (Subtype.ext (Rat.cast_injective o.symm)), zero_mulVec])
  have idempotent_commutes_with_a : ∀ a x, map_to_real_x (e a) * ad D.L ℝ x = ad D.L ℝ x * map_to_real_x (e a) := fun a x => by
    rw [e2 a _ C]
    exact C.iterated_power_tower_bounded_height_finiteness C (φ := id) (fun a _ v h => by rw [mulVec_mulVec, normalized_trace_commutes_with_ad, ← mulVec_mulVec, h, mulVec_smul, id]) _
  have int_to_rat_coe : Le 2 R (Fintype.card Q) := (x1.mul c0_prime_bound).Le_antitone (by simpa using q_bracket_bound)
  let π := (Fintype.equivFin (Option (Σ a : Q, Fin (μ a)))).symm
  refine ⟨_, approximation_growth_bounds.le_one_of_le_enum b ?_, fun i => (π i).elim (1 - ∑ a, e a) fun p => e p.1, (g + g).factorial, Nat.factorial_pos _,
    approximation_growth_bounds.le_one_of_le_enum b x1.le_factorial.mono, fun i => ?_, fun x h => ?_, fun y hy v p => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    exact Le.add (Le.height_sum_le_bounded_arithmetic_instances_3 int_to_rat_coe.mono fun a _ => ((x1.le_factorial.mul c0_prime_bound.mono).Le_antitone (μ1 a)).mono) .rational_num_bound
  · beta_reduce
    obtain _ | p := π i
    · refine ⟨?_, fun x => ?_, fun x y => (matrix_entry_bound_diophantine_approximation_bounds_7.one_2.sub_2 (matrix_entry_bound_diophantine_approximation_bounds_7.height_sum_le_bounded_arithmetic_instances_3 (b.E 4) (approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum b int_to_rat_coe.mono)) e1) x y).approximate_function b⟩ <;>
        rw [Option.elim, e0]
      · simp [sub_mul, mul_sub, Finset.sum_mul_sum, exp_decay_factor]
      · simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, idempotent_commutes_with_a, one_mul, mul_one]
    · exact ⟨(exp_decay_factor _ _).trans (if_pos rfl), idempotent_commutes_with_a _, fun x y => (e1 _ x y).approximate_function b⟩
  · have h0 := h (π.symm none)
    have h1 := fun a => h (π.symm (some ⟨a, 0, mu_is_nonzero a⟩))
    simp only [π.apply_symm_apply, Option.elim] at h0 h1
    simpa [sub_mulVec, sum_mulVec, h1] using h0
  obtain ⟨C⟩ := A_factorial_bound y hy
  obtain ⟨σ, o⟩ := on g _ m _ _ c D.mem y hy
  have boolean_component_weight : ∑ a, map_to_real_x (e a) *ᵥ v = v := by
    rw [← C.spectral_decomposition_identity v]
    simp only [mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases z : C.E a *ᵥ v = 0
    · simp [z]
    obtain ⟨i, k, i0, i_two_ge_one, kappa_injective, matrix_right_inverse, r⟩ := proportional_entries_from c hy o (C.lift_matrix_invariance (by
      rintro _ ⟨x, rfl⟩
      exact ⟨alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, normalized_trace_commutes_with_ad]⟩) _ v p) z (C.spectral_idempotent_eigenvector a v)
    have r' : a = ((i / k : ℚ) : ℝ) := by rw [r]; push_cast; rfl
    rw [Finset.sum_eq_single ⟨_, (pm_identity _).2 ⟨i, k, i0, i_two_ge_one, kappa_injective, matrix_right_inverse, rfl⟩⟩ (fun a' _ d => by
      rw [e2 a' _ C, C.exp_four_i_u_ne_zero (C.spectral_idempotent_eigenvector _ v) fun o => d (Subtype.ext (Rat.cast_injective (o.symm.trans r')))]) (by simp), e2 _ _ C, ← r',
      C.spectral_idempotent_fixes_eigenvector (C.spectral_idempotent_eigenvector _ v)]
  rw [π.sum_comp fun o => alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ map_to_real_x (o.elim (1 - ∑ a, e a) fun p => e p.1) *ᵥ v, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Option.elim, e0, sub_mulVec, one_mulVec, sum_mulVec, boolean_component_weight, sub_self, mulVec_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [← boolean_component_weight, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e2 a _ C, C.spectral_idempotent_eigenvector, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (· • _) (by exact_mod_cast μ2 a)
theorem trace_of_linear_map_sum {j : ℕ} (A : Fin j → matrix_over g ℝ) : (φ ℝ A).trace = ∑ i, (A i).trace := by
  rw [← trace_blockDiagonal]
  exact (e2 g j).symm.sum_comp fun p => blockDiagonal A p p
theorem matrix_entry_bound_diophantine_approximation_bounds_7.φ {j k : ℕ} {A : Fin j → matrix_over g ℚ} (h : ∀ i, matrix_entry_bound_diophantine_approximation_bounds_7 k R (A i)) : matrix_entry_bound_diophantine_approximation_bounds_7 k R (φ ℚ A) := fun x y => by
  obtain ⟨⟨p, i⟩, rfl⟩ := (e2 g j).surjective x
  obtain ⟨⟨q, i'⟩, rfl⟩ := (e2 g j).surjective y
  rw [block_diagonal_entry]
  exact bounded_at_level.ite_bound _ (h i p q)

theorem on_implies (on : automorphic_forms_lie_algebra.local_trivialization_exists) : decomposition_implies_approximation_monotonicity_growth_bounds := fun lin bounded_search_existence D g m c R n s => by
  obtain ⟨j, delta_x_expansion_sum, ε, q, q0, q_bracket_bound, h1, h2, h3⟩ := height_bind_le lin on n s
  obtain ⟨y, u, ⟨hy, u1, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩ := bounded_search_existence D R n
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 double_submodule_via_product
  choose τ hτ using fun i => on g _ m _ _ c D.mem _ (convex_combination_probabilistic_independence_bounds_3 (h1 i).1 (h1 i).2.1 matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V hy)
  have b := n.1
  have l := approximation_growth_bounds.le_R_implies_le_E 5 (show Fintype.card (Fin D.n) ≤ R by simpa using n.2.1.1)
  have i_two_ge_one : ∀ i, ε i * ε i = ε i := fun i => division_uniqueness_mod_q (by rw [rat_det_mul, (h1 i).1])
  have inv_gamma_mul_eq_one : ∀ i x, ε i * ad D.L ℚ x = ad D.L ℚ x * ε i := fun i x => division_uniqueness_mod_q (by rw [rat_det_mul, rat_det_mul, ← ad_real_commutes_with_coe, (h1 i).2.1])
  have commutator_x : ∀ (e e' : sq_matrix D.n ℚ) x x', (∀ x, e * ad D.L ℚ x = ad D.L ℚ x * e) → (∀ x, e' * ad D.L ℚ x = ad D.L ℚ x * e') →
      ad D.L ℚ (e *ᵥ x) *ᵥ e' *ᵥ x' = (e * e') *ᵥ ad D.L ℚ x *ᵥ x' := fun e e' x x' p p' => by
    rw [central_element_ad_action p, mulVec_mulVec, mul_assoc, ← p', ← mul_assoc, mulVec_mulVec]
  have iterate_three_eq_compose : ∀ i x, (1 - ε i) * ad D.L ℚ x = ad D.L ℚ x * (1 - ε i) := fun i x => by rw [sub_mul, mul_sub, inv_gamma_mul_eq_one, one_mul, mul_one]
  obtain ⟨P, W, p1, p2, two_pow_le_ack_three⟩ : ∃ (P : Fin (m + D.n) → vec_2 D.n ℚ) (W : Fin (m + D.n) → vec_2 m ℚ), (∀ k l, ad D.L ℚ (P k) *ᵥ P l = 0) ∧
      (∀ k, (∀ i, bounded_at_level 0 (E 5 R) (P k i)) ∧ ∀ i, bounded_at_level 0 (E 5 R) (W k i)) ∧
      ∃ t : vec_2 (m + D.n) ℝ, ∑ k, t k • int_to_rat_coe (P k) = (2 : ℝ) • y ∧ ∑ k, t k • int_to_rat_coe (W k) = c.t :=
    ⟨Fin.append 0 u, Fin.append (fun k i => if i = k then 1 else 0) 0, fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [ad_zero_simultaneous_diagonalization_lie, u1],
      fun k => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
        exacts [⟨fun _ => .ite_bound False .one_2, fun _ => .ite_bound _ .one_2⟩, ⟨fun i => .le_of_le_R (triple_product_of_t_minus_one_is_zero k i) le_rfl, fun _ => .ite_bound False .one_2⟩],
      Fin.append c.t ((2 : ℝ) • a), by rw [← ha]; ext i; simp [Fin.sum_univ_add, int_to_rat_coe, Finset.mul_sum, mul_assoc], by
        ext i; simp [Fin.sum_univ_add, int_to_rat_coe, apply_ite]⟩
  obtain ⟨t, t1, t2⟩ := two_pow_le_ack_three
  have sp : ∀ x w, anti_commutes_with_J (continuous_linear_map_pi_proj ℚ c x + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) := fun x w => automorphic_forms_lie_algebra.B.closure_is_subalgebra c gl_secondary_theorem _ ((automorphic_forms_lie_algebra.B.rational_algebra_membership_characterization c _).2 ⟨x, w, rfl⟩)
  have submatrix_2 : ∀ x : vec_2 D.n ℚ, ∑ k, x k • φ ℚ (fun i => continuous_linear_map_pi_proj ℚ c (ε i *ᵥ Pi.single k 1)) = φ ℚ fun i => continuous_linear_map_pi_proj ℚ c (ε i *ᵥ x) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ' x]
  have sr : ∀ x : vec_2 D.n ℝ, ∑ k, x k • (φ ℚ fun i => continuous_linear_map_pi_proj ℚ c (ε i *ᵥ Pi.single k 1)).map (Rat.cast : ℚ → ℝ) =
      φ ℝ fun i => continuous_linear_map_pi_proj ℝ c (map_to_real_x (ε i) *ᵥ x) := fun x => by
    simp only [block_diagonal_map _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, show ∀ z, (continuous_linear_map_pi_proj ℚ c z).map Rat.cast = continuous_linear_map_pi_proj ℝ c (int_to_rat_coe z) from embed_rational_commutes_with_toR c, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [int_to_rat_coe, map_to_real_x, mulVec, dotProduct, Pi.single_apply, mul_comm])
  have cm : ∀ (A B : Fin j → vec_2 D.n ℚ) w w', (∀ i, ad D.L ℚ (A i) *ᵥ B i = 0) → φ ℚ (fun i => continuous_linear_map_pi_proj ℚ c (A i) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w) *
      φ ℚ (fun i => continuous_linear_map_pi_proj ℚ c (B i) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w') = φ ℚ (fun i => continuous_linear_map_pi_proj ℚ c (B i) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w') * φ ℚ fun i => continuous_linear_map_pi_proj ℚ c (A i) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w :=
    fun A B w w' h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (funext fun i => sub_eq_zero.1 ((automorphic_forms_lie_algebra.B.commutator_product_antisymmetry c _ _ _ _).trans (by rw [h, map_zero])))
  have hs : ∀ {κ : Type} [Fintype κ] {k} {x : κ → ℚ} {A : κ → matrix_over g ℚ}, Fintype.card κ ≤ E 5 R → (∀ i, bounded_at_level k (E 5 R) (x i)) →
      (∀ i a b, rational_bounded_by R (A i a b)) → matrix_entry_bound_diophantine_approximation_bounds_7 (k + 4) (E 5 R) (∑ i, x i • (A i).map (Rat.cast : ℚ → ℚ)) := fun l p p' =>
    matrix_entry_bound_diophantine_approximation_bounds_7.height_sum_le_bounded_arithmetic_instances_3 (b.E 5) l fun i => matrix_entry_bound_diophantine_approximation_bounds_7.smul (p i) fun _ _ => .le_of_le_R (p' i _ _) (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _)
  have he : ∀ i, matrix_entry_bound_diophantine_approximation_bounds_7 0 (E 5 R) (ε i) := fun i x y => .le_of_le_R ((h1 i).2.2 x y) le_rfl
  refine ⟨j * g, m + D.n, ⟨fun k => φ ℚ fun i => continuous_linear_map_pi_proj ℚ c (ε i *ᵥ Pi.single k 1),
    fun k => φ ℚ fun i => continuous_linear_map_pi_proj ℚ c ((1 - ε i) *ᵥ P k) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c (W k), t, approximation_growth_bounds.U.reindex_family_via_equiv_structure_transfer_via_reindexing τ, Fintype.linearIndependent_iff.2 fun x h =>
      congrFun (h2 x fun i => rho_linear_map_injective c ((congrFun (block_diagonal_injective _ ((submatrix_2 x).symm.trans (h.trans (map_zero _).symm))) i).trans (map_zero _).symm)),
    fun k l => ?_, fun k => (block_diag_invertibility_iff _).2 fun i => by simpa using sp _ 0, fun k => (block_diag_invertibility_iff _).2 fun i => sp _ _,
    fun k => ⟨fun l => by
      simpa only [map_zero, add_zero] using cm _ (fun i => ε i *ᵥ Pi.single l 1) (W k) 0 fun i => by
        rw [commutator_x _ _ _ _ (iterate_three_eq_compose i) (inv_gamma_mul_eq_one i), sub_mul, one_mul, i_two_ge_one, sub_self, zero_mulVec],
      fun l => cm _ _ _ _ fun i => by rw [commutator_x _ _ _ _ (iterate_three_eq_compose i) (iterate_three_eq_compose i), p1, mulVec_zero]⟩,
    block_matrix_symm_posdef fun i => (hτ i).1.1, (((period_domain_axiom_holds_matrix_quadratic_form_bounds _).1 _ (block_matrix_symm_posdef fun i => (hτ i).1.1)).2.2.2.2 _).2 ?_⟩, q, q0, approximation_growth_bounds.up q_bracket_bound,
    ⟨approximation_growth_bounds.up (approximation_growth_bounds.approximate_function b (.mul (.le_of_le_R delta_x_expansion_sum) (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E 1 s.1)))), approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum b (.add (.le_of_le_R s.2.1) (.le_of_le_R n.2.1.1))),
      fun k x y => bounded_monotone_monotonicity_growth_bounds ((matrix_entry_bound_diophantine_approximation_bounds_7.φ (fun i => hs l (fun x => bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 (b.E 5) (.le_of_le_R l) fun z => (he i x z).mul (by
        rw [Pi.single_apply]; exact .ite_bound _ .one_2)) s.2.2.1) x y).approximate_function b) (approximation_growth_bounds.up le_rfl),
      fun k x y => bounded_monotone_monotonicity_growth_bounds ((matrix_entry_bound_diophantine_approximation_bounds_7.φ (fun i => (hs l (fun x => bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 (b.E 5) (.le_of_le_R l) fun z => (matrix_entry_bound_diophantine_approximation_bounds_7.one_2.sub_2 (he i) x z).mul
        ((p2 k).1 z).mono) s.2.2.1).add (hs (approximation_growth_bounds.le_R_implies_le_E 5 (by simpa using s.2.1)) (p2 k).2 s.2.2.2).mono) x y).approximate_function b) (approximation_growth_bounds.up le_rfl)⟩,
    fun y hy v p => ?_⟩
  · rw [submatrix_2 fun s => D.L.c k s l, ← map_mul, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun i => (rho_map_preserves_commutator c _ _).symm.trans (congrArg _ ?_))
    rw [commutator_x _ _ _ _ (inv_gamma_mul_eq_one i) (inv_gamma_mul_eq_one i), i_two_ge_one, ad_eq_linear_map, ad_linear_map_simultaneous_diagonalization_lie, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl
  · rw [block_diag_real_map_decomposition fun i => (hτ i).1.1, sr]
    simp only [block_diagonal_map _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum, ← map_add]
    refine congrArg _ (funext fun i => ?_)
    have r : map_to_real_x (1 - ε i) = 1 - map_to_real_x (ε i) := coe_matrix_one ▸ Matrix.map_sub _ Rat.cast_sub _ _
    simp only [(hτ i).2, automorphic_forms_lie_algebra.B.card_eq_double, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, show ∀ z w, (continuous_linear_map_pi_proj ℚ c z + low_level_map_evaluation_maps_and_complement_decomposition_3 ℚ c w).map Rat.cast =
      continuous_linear_map_pi_proj ℝ c (int_to_rat_coe z) + low_level_map_evaluation_maps_and_complement_decomposition_3 ℝ c (int_to_rat_coe w) from fun z w => (automorphic_forms_lie_algebra.B.toR_map_add _ _).trans (congrArg₂ (· + ·) (embed_rational_commutes_with_toR c z) (embed_weight_rational_commutes_with_toR c w)), smul_add,
      Finset.sum_add_distrib, ← coe_matrix_vecMul_commute, r, map_add]
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, t1, t2, add_assoc]
  · rw [automorphic_forms_lie_algebra.group_action_separation_structure.t_pow_r_eq, sr, sq, ← map_mul, trace_of_linear_map_sum, ← smul_eq_mul (q : ℝ), ← dotProduct_smul, ← mulVec_smul, ← h3 y hy v p, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : map_to_real_x (ε i) *ᵥ alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ map_to_real_x (ε i) *ᵥ v = alternating_bilinear_form_siegel_parabolic_covering c ℝ *ᵥ map_to_real_x (ε i) *ᵥ v := ad_L_injective_char_zero D.mem (by
      rw [central_element_ad_action (h1 i).2.1, (h1 i).2.1, central_element_ad_action (normalized_trace_commutes_with_ad c), central_element_ad_action (h1 i).2.1, (h1 i).2.1, mul_assoc, mul_assoc, (h1 i).1])
    rw [Pi.mul_apply, ← pairing_via_trace_product, ← inverse_times_normalized_gives_trace, ← mulVec_mulVec, ← vecMul_transpose (map_to_real_x (ε i)) v, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec _ _ (transpose_relation D.L ℝ), central_element_transpose_relation (h1 i).2.1, ← mulVec_mulVec, e]

end fast_growing_bounds_algebraic.B
