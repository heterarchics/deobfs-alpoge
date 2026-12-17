import Proofs.bounded_geometry_decomposition
import Proofs.invariant_submodule_exp
import Proofs.seminorm_approximation_lipschitz
import Proofs.psd_matrix_determinant_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.growth_bounds_and_global_properties.quadratic_remainder_estimates
open Matrix Complex Metric almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure
variable {n j : ℕ} {L : structure_alt_jac n} {x y b : vec_2 n ℝ} {N : Seminorm ℝ (vec_2 n ℝ)} (m : seminorm_structure L y N) (h : y ∈ special_mu_set L)
include m h
theorem norm_estimate_quadratic_remainder (k : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing L y) {r : ℝ} (l : N (real_to_complex L y b - y) ≤ r) (l' : N b ≤ r) {u : vec_2 n ℝ} (o : N u ≤ 1) :
    N ((left_mult_conjugation L y * left_mult_conjugation L (real_to_complex L y b)) *ᵥ u - u + (4 : ℝ) • ad L ℝ b *ᵥ u) ≤ 6 * r ^ 2 := by
  have twisted_coeval_term : ∀ w, N (left_mult_conjugation L y *ᵥ w) ≤ N w := fun w => sq_le_implies_le_seminorm_approximation_decomposition (by rw [m.sq, m.sq, twisted_bilinear_form_eval, twisted_bilinear_form_eval, trace_norm_weight h, dot_product_symmetry])
  have e := eq_add_of_sub_eq (exponential_map_identity k)
  obtain ⟨d, hd⟩ : ∃ d, real_to_complex L y b = y + d := ⟨real_to_complex L y b - y, by simp⟩
  rw [hd, add_sub_cancel_left] at e l
  have height_zero_real := (apply_nonneg N d).trans l
  have e0 : N (ad L ℝ b *ᵥ d) ≤ r ^ 2 := (m.commutator_x b d).trans ((mul_le_mul l' l (apply_nonneg N d) height_zero_real).trans_eq (sq r).symm)
  generalize ad L ℝ b *ᵥ d = f at e e0
  have h0 : ∀ w, ad L ℝ d *ᵥ w = (2 : ℝ) • (ad L ℝ b *ᵥ ad L ℝ y *ᵥ w - ad L ℝ y *ᵥ ad L ℝ b *ᵥ w) + ad L ℝ f *ᵥ w := fun w => by
    simp only [e, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_antisymmetry_lie_algebra_adjoint_properties, add_mulVec, smul_mulVec, sub_mulVec, mulVec_mulVec]
  have h1 := congrArg (ad L ℝ y *ᵥ ·) (h0 u)
  have h2 := h0 (ad L ℝ y *ᵥ u)
  have analytic := congrArg (· *ᵥ u) (k.1.mono_order h)
  have e1 : left_mult_conjugation L (y + d) *ᵥ u = left_mult_conjugation L y *ᵥ u - (4 : ℝ) • left_mult_conjugation L y *ᵥ ad L ℝ b *ᵥ u +
      (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ f *ᵥ u + ad L ℝ f *ᵥ ad L ℝ y *ᵥ u + ad L ℝ d *ᵥ ad L ℝ d *ᵥ u) := by
    simp only [left_mult_conjugation, ad_additive_adjoint_structure_constants, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      mulVec_sub] at analytic h1 ⊢
    linear_combination (norm := module) (2 : ℝ) • h1 + (2 : ℝ) • h2 + (2 : ℝ) • analytic
  rw [hd, ← mulVec_mulVec, e1, mulVec_add, mulVec_sub, mulVec_smul, trace_norm_weight h, trace_norm_weight h, show ∀ a b c : vec_2 n ℝ, a - b + c - a + b = c from
    fun a b c => by abel]
  refine (twisted_coeval_term _).trans ?_
  have p : ∀ {v w : vec_2 n ℝ} {s t : ℝ}, N v ≤ s → N w ≤ t → N (ad L ℝ v *ᵥ w) ≤ s * t := fun a c =>
    (m.commutator_x _ _).trans (mul_le_mul a c (apply_nonneg _ _) ((apply_nonneg _ _).trans a))
  rw [map_smul_eq_mul, Real.norm_two]
  linarith [(map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (p e0 o))
    (p e0 ((m.J u).trans o)))) (p l (p l o)))]
theorem imaginary_part_posSemidef_bound (hx : x ∈ special_mu_set L) (l : N (x - y) ≤ 1) : ((16 : ℝ) • neg_j_times_tau L y - neg_j_times_tau L x).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((posDef_simultaneous_diagonalization_lie h).smul (by norm_num : (0 : ℝ) < 16)).1.sub (posDef_simultaneous_diagonalization_lie hx).1) fun z => by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, star_trivial, ← m.sq]
    exact (m.swap_sum_components x z).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (2 : ℝ)) 4).trans
      (by norm_num)) (sq_nonneg _))
theorem quadratic_form_inequality_with_delta (int_vec_to_rat : quadratic_form_inequality_growth_bounds_and_global_properties) (hx : x ∈ special_mu_set L) (l : N (x - y) ≤ 1) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) {δ : ℝ} {u : vec_2 j ℝ}
    (o : N (B *ᵥ u) ≤ 1) (d0 : 0 ≤ δ) (k : ∀ z, 16 ^ 2 * δ ≤ N ((left_mult_conjugation L y * left_mult_conjugation L x) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) :
    (1 + δ) * h_mu_property (neg_j_times_tau L y) B ^ 2 ≤ h_mu_property (neg_j_times_tau L x) B * h_mu_property (neg_j_times_tau L (left_mult_conjugation L y *ᵥ x)) B := by
  have i : (left_mult_conjugation L y * left_mult_conjugation L x)⁻¹ = left_mult_conjugation L x * left_mult_conjugation L y := inv_eq_right_inv (by
    rw [mul_assoc, ← mul_assoc (left_mult_conjugation L x), left_mult_involution hx.1, one_mul, left_mult_involution h.1])
  have a : neg_j_times_tau L y * (left_mult_conjugation L y * left_mult_conjugation L x) = neg_j_times_tau L x := by rw [neg_j_times_tau, neg_j_times_tau, neg_mul, mul_assoc, ← mul_assoc (left_mult_conjugation L y), left_mult_involution h.1, one_mul]
  have a' : neg_j_times_tau L y * (left_mult_conjugation L x * left_mult_conjugation L y) = neg_j_times_tau L (left_mult_conjugation L y *ᵥ x) := by
    rw [neg_j_times_tau, neg_j_times_tau, (left_mult_matrix_is_invertible h.1).left_mult_conjugation (left_mult_involution h.1), neg_mul, mul_assoc, mul_assoc]
  have := int_vec_to_rat n j (neg_j_times_tau L y) (left_mult_conjugation L y * left_mult_conjugation L x) B 16 δ u (posDef_simultaneous_diagonalization_lie h) (a ▸ posDef_simultaneous_diagonalization_lie hx) r (by norm_num) (a ▸ imaginary_part_posSemidef_bound m h hx l)
    ((m.sq _).ge.trans (pow_le_one₀ (apply_nonneg _ _) o)) d0 fun z => (k z).trans_eq (m.sq _)
  rwa [i, a, a'] at this
omit m h
theorem tower_one_lower_bound {R : ℝ} (l : 8192 ≤ R) : R ^ 100 ≤ X 2 R := by
  have a := Real.quadratic_le_exp_of_nonneg (x := R) (by linarith)
  refine (pow_le_pow_left₀ (by linarith) (by nlinarith : R ≤ Real.exp R) 100).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem is_rat_of : main_hypothesis_bundle_growth_bounds_and_global_properties := fun _ int_vec_to_rat D t P R c d β χ implies_E hI id ir nat_matrix_to_real lifted_derivation_apply ch => by
  have h := D.mem
  obtain ⟨N, m⟩ := seminorm_existence h
  have e : ∀ v, evaluation_norm_bound D D.y₀ v = N v ^ 2 := fun v => (m.sq v).symm
  have bounded_cardinality : (8192 : ℝ) ≤ R := by exact_mod_cast implies_E.1
  replace nat_matrix_to_real : (c : ℝ) ≤ R := Nat.cast_le.2 nat_matrix_to_real
  replace lifted_derivation_apply : (d : ℝ) ≤ R := Nat.cast_le.2 lifted_derivation_apply
  have nR : (D.n : ℝ) ≤ R := Nat.cast_le.2 implies_E.2.1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  generalize (R : ℝ) = ϱ at ir bounded_cardinality nat_matrix_to_real lifted_derivation_apply nR
  have f_preserves_bound := tower_one_lower_bound bounded_cardinality
  obtain ⟨r, height_zero_real, hr⟩ : ∃ r : ℝ, 0 < r ∧ ϱ ^ 3 * r = 1 := ⟨(ϱ ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : 8192 * (ϱ * (ϱ * r)) ≤ 1 := by nlinarith [mul_pos (show 0 < ϱ * ϱ by positivity) height_zero_real]
  have r2 : 8192 * (ϱ * r) ≤ ϱ * (ϱ * r) := mul_le_mul_of_nonneg_right bounded_cardinality (by positivity)
  have minimum_exponential_sum_implies_zero_derivative : 8192 * r ≤ ϱ * r := mul_le_mul_of_nonneg_right bounded_cardinality height_zero_real.le
  have ad_scaling_real_extended : ∀ i, r ^ i ≤ 1 := fun i => pow_le_one₀ height_zero_real.le (by linarith)
  let ρ : (Fin d → ℂ) →ₗ[ℝ] vec_2 D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D.L D.y₀ ∧ χ a = real_to_complex D.L D.y₀ (ρ a) ∧ N (χ a - D.y₀) ≤ ‖a‖ ∧ ‖a‖ ≤ ϱ * N (ρ a) := fun a o => by
    obtain ⟨b, k, f⟩ := (complexify_cone_eq_image h).1.le (ch.pt a o).1.1
    have t := (ch.pt a o).2.1
    rw [← f, co_equals_lie h k] at t
    obtain rfl : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (real_part_of_lie_is_b _ b)
    obtain ⟨u, w⟩ := (ch.pt 0 (mem_ball_self one_pos)).2.2 a o
    rw [ch.surj_onto_image.1, coercion_difference, e, zero_sub, norm_neg] at u w
    have w' := sq_le_implies_le_seminorm_approximation_decomposition w
    refine ⟨k, f.symm, w', sq_le_implies_le_seminorm_approximation_decomposition (u.trans ?_)⟩
    have a1 := map_add_le_add N ((2 : ℝ) • ad D.L ℝ (ρ a) *ᵥ D.y₀) (ad D.L ℝ (ρ a) *ᵥ (real_to_complex D.L D.y₀ (ρ a) - D.y₀))
    rw [← eq_add_of_sub_eq (exponential_map_identity k), map_smul_eq_mul, Real.norm_two, (m.pp _ k.1).1, f] at a1
    have a2 := (m.commutator_x (ρ a) _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w'.trans (mem_ball_zero_iff.1 o).le))
    have a3 := mul_le_mul nat_matrix_to_real (pow_le_pow_left₀ (apply_nonneg _ _) (show N (χ a - D.y₀) ≤ 3 * N (ρ a) by linarith) 2) (sq_nonneg _)
      (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ ϱ * (ϱ - 9) by nlinarith) (sq_nonneg (N (ρ a)))]
  have hn : ∀ a, ‖a‖ ≤ ϱ * N (ρ a) := fun a => by
    rcases (norm_nonneg a).eq_or_lt with z | z
    · rw [← z]; positivity
    have i : 0 < (2 * ‖a‖)⁻¹ := by positivity
    have := (hb ((2 * ‖a‖)⁻¹ • a) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg i.le, inv_mul_lt_iff₀ (by positivity)]; linarith)).2.2.2
    rw [map_smul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg i.le, mul_left_comm] at this
    exact le_of_mul_le_mul_left this i
  have q0 : 0 < 2 * (4 * (d : ℝ) + 1) := by positivity
  have q_bracket_bound : 1 ≤ 2 * (4 * (d : ℝ) + 1) := by linarith
  have pm_identity : (r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2 ≤ (r ^ 6) ^ 3 / (2 * (4 * d + 1)) :=
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (ad_scaling_real_extended 6) (by norm_num)) q0 (by nlinarith)
  have ev_negation_identity : (r ^ 6) ^ 3 / (2 * (4 * d + 1)) ≤ 1 := (div_le_one q0).2 ((pow_le_one₀ (by positivity) (ad_scaling_real_extended 6)).trans q_bracket_bound)
  have four_arg_typed_product : 1 ≤ X 2 ϱ * ((r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right f_preserves_bound (by positivity))
    rw [← mul_div_assoc, one_le_div (by positivity), show ϱ ^ 100 * (r ^ 6) ^ 4 = (ϱ ^ 14) ^ 2 * (ϱ ^ 3 * r) ^ 24 by ring, hr, one_pow,
      mul_one]
    exact pow_le_pow_left₀ q0.le (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))) 2
  refine ⟨r, _, _, height_zero_real, by linarith, four_arg_typed_product.trans (mul_le_mul_of_nonneg_left pm_identity (le_trans (by positivity) f_preserves_bound)), ev_negation_identity, four_arg_typed_product, pm_identity.trans ev_negation_identity,
    fun ζ hζ j B rk iso ⟨A, hA⟩ ne => ?_⟩
  have nm : ∀ (i : Fin d) (k : ℕ), ‖(Pi.single i (I ^ k * ζ) : Fin d → ℂ)‖ = r := fun i k => by
    rw [Pi.norm_single, norm_mul, norm_pow, norm_I, hζ, one_pow, one_mul]
  have ms : ∀ (i : Fin d) (k : ℕ), Pi.single i (I ^ k * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i k => by
    rw [mem_ball_zero_iff, nm]; linarith
  have one_point_to_k := fun a o => X_mem_domain_of_L (ch.pt a o).1.1
  have g_at_base : 0 < h_mu_property (neg_j_times_tau D.L D.y₀) B := (E.pos_def_congruence_full_rank (posDef_simultaneous_diagonalization_lie h) rk).det_pos
  have gp : ∀ a ∈ ball 0 1, 0 < h_mu_property (neg_j_times_tau D.L (χ a)) B / h_mu_property (neg_j_times_tau D.L D.y₀) B := fun a o =>
    div_pos (E.pos_def_congruence_full_rank (posDef_simultaneous_diagonalization_lie (one_point_to_k a o)) rk).det_pos g_at_base
  have l1 : ∀ a ∈ ball 0 1, N (χ a - D.y₀) ≤ 1 := fun a o => (hb a o).2.2.1.trans (mem_ball_zero_iff.1 o).le
  have star_pair_index : ∀ a ∈ ball (0 : Fin d → ℂ) 1, -a ∈ ball 0 1 := fun a o => by simpa using o
  let ℓ := fun a => Real.log (h_mu_property (neg_j_times_tau D.L (χ a)) B / h_mu_property (neg_j_times_tau D.L D.y₀) B)
  have pr : ∀ a ∈ ball 0 1, ∀ (δ : ℝ) u, N (B *ᵥ u) ≤ 1 → 0 ≤ δ →
      (∀ z, 16 ^ 2 * δ ≤ N ((left_mult_conjugation D.L D.y₀ * left_mult_conjugation D.L (χ a)) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) → Real.log (1 + δ) ≤ ℓ a + ℓ (-a) :=
    fun a o δ u u1 δ0 k => by
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul (gp a o).ne' (gp _ (star_pair_index a o)).ne').symm, div_mul_div_comm, ← sq, ch.weight_inverse_exists a o]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ (by positivity)).2 (quadratic_form_inequality_with_delta m h int_vec_to_rat (one_point_to_k a o) (l1 a o) rk u1 δ0 k))
  have p0 : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) := fun a o => by simpa using pr a o 0 0 (by simp) le_rfl fun z => by simp
  have up : ∀ a ∈ ball 0 1, ℓ a ≤ 16 * ϱ := fun a o => by
    refine (Real.log_le_log (gp a o) ((div_le_iff₀ g_at_base).2 (min_det_inequality_posdef (posDef_simultaneous_diagonalization_lie (one_point_to_k a o)) (imaginary_part_posSemidef_bound m h (one_point_to_k a o) (l1 a o)) B (full_column_rank_implies_injective_mulVec B rk)))).trans ?_
    rw [Real.log_pow, mul_comm]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)])
      ((Nat.cast_le.2 (rk.ge.trans (rank_le_height B))).trans nR) (by positivity) (by norm_num)
  have s2 : ∀ p : Fin d × Fin 4, r ^ 6 * |ℓ (Pi.single p.1 (I ^ p.2.1 * ζ))| ≤ 1 := fun p => by
    have a := ms p.1 p.2
    have : r ^ 6 ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left height_zero_real.le (ad_scaling_real_extended 5)
    linarith [mul_le_mul this (abs_le.2 ⟨by linarith [p0 _ a, up _ (star_pair_index _ a)], up _ a⟩) (abs_nonneg _) height_zero_real.le]
  have s1 : r ^ 6 ≤ ∑ p : Fin d × Fin 4, ℓ (Pi.single p.1 (I ^ p.2.1 * ζ)) := not_lt.1 fun lt => by
    have e2 : ∀ (i : Fin d) (k : ℕ), (Pi.single i (I ^ (k + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ k * ζ) := fun i k => by
      rw [← Pi.single_neg, pow_add, I_sq, mul_neg_one, neg_mul]
    have submatrix_2 : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) < r ^ 6 := lt_of_eq_of_lt (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) lt
    obtain ⟨v, mv, f, v1, _, ⟨w, rfl⟩, x1, tail_span⟩ := ir (LinearMap.range (P * B).mulVecLin)
      (fun z => ne (mulVec_injective (funext fun u => (z.le ⟨u, rfl⟩).trans (zero_mulVec u).symm))) (by
        rintro _ ⟨u, rfl⟩
        rw [mulVecLin_apply]
        exact ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1], by rw [hA, ← mulVec_mulVec, quadratic_form_transpose_identity, iso, zero_mulVec, dotProduct_zero]⟩)
    have nat_poly_bound_growth_bound_predicates : P *ᵥ (P * B) *ᵥ w = (P * B) *ᵥ w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1]
    replace tail_span := fun z => tail_span _ ⟨z, rfl⟩
    simp only [mulVecLin_apply] at x1 tail_span
    obtain ⟨u, hu⟩ : ∃ u, (P * B) *ᵥ w = B *ᵥ u := ⟨A *ᵥ w, by rw [hA, mulVec_mulVec]⟩
    rw [hu] at x1 tail_span nat_poly_bound_growth_bound_predicates
    rw [e] at x1 v1
    replace x1 : N (B *ᵥ u) ≤ 1 := sq_le_implies_le_seminorm_approximation_decomposition (x1.trans_eq (one_pow 2).symm)
    replace v1 : N v ≤ 1 := sq_le_implies_le_seminorm_approximation_decomposition (v1.trans_eq (one_pow 2).symm)
    let approx_pair_polynomial_approximation_bounds_2 := fun a (ε : ℝ) => ∃ z, N (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z) ≤ ε
    have big_O_add : ∀ a a' ε ε', approx_pair_polynomial_approximation_bounds_2 a ε → approx_pair_polynomial_approximation_bounds_2 a' ε' → approx_pair_polynomial_approximation_bounds_2 (a + a') (ε + ε') := fun a a' ε ε' ⟨z, k⟩ ⟨z', k'⟩ => ⟨z + z', by
      rw [map_add, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, add_sub_add_comm]
      exact (map_add_le_add N _ _).trans (add_le_add k k')⟩
    have one : ∀ i k (s : ℝ), |s| * r ≤ ϱ → ℓ (Pi.single i (I ^ k * ζ)) + ℓ (-Pi.single i (I ^ k * ζ)) < r ^ 6 →
        approx_pair_polynomial_approximation_bounds_2 (s • Pi.single i (I ^ k * ζ)) (2 * (ϱ * r)) := fun i k s hs lo => by
      obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, -⟩ := hb _ (ms i k)
      have theta_log_map : r ^ 6 ≤ Real.log (1 + r ^ 5) := le_trans (by
        rw [le_div_iff₀ (by positivity), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show r * (r ^ 5 + 2) ≤ 2 by nlinarith [ad_scaling_real_extended 5]) (pow_pos height_zero_real 5).le])
        (Real.le_log_one_add_of_nonneg (pow_pos height_zero_real 5).le)
      obtain ⟨z, hz⟩ := not_forall.1 (mt (pr _ (ms i k) _ u x1 (pow_pos height_zero_real 5).le) (lo.trans_le theta_log_map).not_ge)
      replace hz := sq_le_implies_le_seminorm_approximation_decomposition (b := r ^ 2) ((not_le.1 hz).le.trans (by nlinarith [pow_pos height_zero_real 4]))
      rw [nm, matrix_left_inverse] at unit_shift_lemma
      have a := norm_estimate_quadratic_remainder m h matrix_right_inverse unit_shift_lemma ((m.extract_witness_from_existential_bounded_field_degree_framework h matrix_right_inverse).2.trans unit_shift_lemma) x1
      rw [matrix_left_inverse] at hz
      have a' := (map_sub_le_add N _ _).trans (add_le_add a hz)
      refine ⟨(s / 4) • (u - z), le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a' (show 0 ≤ |s| / 4 by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hs height_zero_real.le]))⟩
      rw [show |s| / 4 = ‖s / 4‖ by simp, ← map_smul_eq_mul, map_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, mulVec_sub]
      congr 1
      module
    obtain ⟨a, idempotent_commutes_with_a⟩ := (ch.height_range_card (Lie.evaluated_family_in_kernel D.L D.y₀ v)).2 ⟨eigenvector_neg_I_pm (eigenvalue_neg_I_lie ((pp_membership_iff h).1 mv)), by
      rw [Lie.evaluated_family_in_kernel, mulVec_add, mulVec_smul, ← mat_vec_mul_commutes_real_embedding, ← mat_vec_mul_commutes_real_embedding, f, Lie.commutator_x, parabolic_automorphism_structure.commutator_x hI.1.1.2, f, hI.2.2.1]⟩
    obtain rfl : ρ a = v := (congrArg (fun v i => re (v i)) idempotent_commutes_with_a).trans (real_part_of_lie_is_b _ v)
    have al : ∀ s : Finset (Fin d), approx_pair_polynomial_approximation_bounds_2 (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, (2 * (ϱ * r) + 2 * (ϱ * r))) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [ad_zero_simultaneous_diagonalization_lie]⟩
      | insert i s k ih =>
        rw [Finset.sum_insert k, Finset.sum_insert k]
        refine big_O_add _ _ _ _ ?_ ih
        have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 _ (ms i 0)) (p0 _ (ms i 1))) (Finset.mem_univ i)).trans_lt submatrix_2
        have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne height_zero_real.ne')
        have b : ‖a i / ζ‖ * r ≤ ϱ := by
          rw [norm_div, hζ, div_mul_cancel₀ _ height_zero_real.ne']
          exact (norm_le_pi_norm a i).trans ((hn a).trans (mul_le_of_le_one_right (by linarith) v1))
        rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
          rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
          Pi.single_add, Pi.single_smul', Pi.single_smul']
        exact big_O_add _ _ _ _ (one i 0 _ ((mul_le_mul_of_nonneg_right (abs_re_le_norm _) height_zero_real.le).trans b) (by linarith [p0 _ (ms i 1)]))
          (one i 1 _ ((mul_le_mul_of_nonneg_right (abs_im_le_norm _) height_zero_real.le).trans b) (by linarith [p0 _ (ms i 0)]))
    obtain ⟨z, hz⟩ := al Finset.univ
    rw [Finset.univ_sum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have k := descent_approximation_framework.rank_bound_group_action.metric_decrease_under_idempotent_action hI.2.2.2 (fun x => (id.2.2 x).symm) id.2.1 (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z)
    rw [mulVec_sub, mulVec_mulVec _ P, id.2.2, ← mulVec_mulVec, nat_poly_bound_growth_bound_predicates, mulVec_mulVec z] at k
    have k' := (tail_span z).trans (mul_le_mul_of_nonneg_left (k.trans ((e _).trans_le (pow_le_pow_left₀ (apply_nonneg _ _)
      (hz.trans (mul_le_mul_of_nonneg_right lifted_derivation_apply (by positivity))) 2))) (by linarith))
    have : ϱ * (ϱ * (2 * (ϱ * r) + 2 * (ϱ * r))) ^ 2 = 16 * (ϱ * (ϱ * r)) * (ϱ ^ 3 * r) := by ring
    rw [this, hr] at k'
    linarith
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith [pow_pos height_zero_real 6]), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (E.rational_num_bound (pow_pos height_zero_real 6) (ad_scaling_real_extended 6) (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg g_at_base.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u := gp _ (ms p.1 p.2)
  exact (congrArg (· ^ _) (div_mul_cancel₀ _ g_at_base.ne').symm).trans ((Real.mul_rpow u.le g_at_base.le).trans
    (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end fast_growing_bounds_algebraic.growth_bounds_and_global_properties.quadratic_remainder_estimates
