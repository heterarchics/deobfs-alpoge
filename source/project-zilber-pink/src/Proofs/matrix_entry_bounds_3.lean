import Proofs.submodule_height_bounds
import Proofs.lie_algebra_centralizer_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec bilinear_form_antisymmetry_bounded_lattice_approximation)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain.T (determinant_mul_lie_lattice_entry_bounds pair_height_add P_idempotent floor_log_theta_inverse_over_f)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {U W : nat_le_mul_class D.n} {x y w z : vec_2 D.n ℝ} {N : ℕ} {v : sq_matrix D.n ℤ} {t : vec_2 D.n ℤ} {γ : gl_int D.n}

theorem trace_int_cast_commutes (A : sq_matrix n ℤ) : (int_matrix_to_real_matrix_quadratic_form_bounds A).trace = (A.trace : ℤ) := by simp [trace, int_matrix_to_real_matrix_quadratic_form_bounds]
theorem product_of_powers_of_two_bound {A B : sq_matrix n ℤ} {a b : ℝ} (h : ∀ i j, |(A i j : ℝ)| ≤ a) (k : ∀ i j, |(B i j : ℝ)| ≤ b) (i j : Fin n) :
    |((A * B) i j : ℝ)| ≤ Fintype.card (Fin n) * (a * b) := bilinear_form_shift_operator.Z.dot_product_integer_bound (h i) fun l => k l j
theorem witt_trunc_lift (h : y ∈ D.X) : (D.real_quadratic_operator y)ᵀ = D.real_quadratic_operator y := (bounded_lattice_approximation.posDef_bounded_lattice_approximation h).1
theorem base_three_property_automorphism_valuation_transfer (s1 : matrix_quadratic_form_bounds.zero_block_matrix) (cancellation_mod_three : matrix_quadratic_form_bounds.sl2_triple_structure_matrix_determinant_diophantine_approximation) (iterated_ack_right_bound : matrix_quadratic_form_bounds.ring_hom_row_transfer) : existence_of_special_jets := fun D P P' c hc => by
  obtain ⟨C, H⟩ := pair_height_add (κ := Fin D.n) s1 cancellation_mod_three iterated_ack_right_bound hc
  obtain ⟨p, hp⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P'.1 q.1 q.2 : ℝ)|
  obtain ⟨p', hp'⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P⁻¹.1 q.1 q.2 : ℝ)|
  refine ⟨Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * (p * (C * 2)) * p'),
    fun x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j => ?_⟩
  have b := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : gl_int D.n) (Z : sq_matrix D.n ℝ), int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * (int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show int_matrix_to_real_matrix_quadratic_form_bounds γ.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 = 1 from (gl_int_to_matrix_R_inv γ).1, one_mul]
    change (int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * _ * int_matrix_to_real_matrix_quadratic_form_bounds P.1 * _ = ((int_matrix_to_real_matrix_quadratic_form_bounds P'.1)ᵀ * _ * int_matrix_to_real_matrix_quadratic_form_bounds P'.1 * _)ᵀ
    simp only [determinant_mul_lie_lattice_entry_bounds, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, witt_trunc_lift hx', mul_assoc]
    rw [← mul_assoc (D.real_quadratic_operator x), ← e, mul_assoc]) (by
    rw [← determinant_mul_lie_lattice_entry_bounds, trace_int_cast_commutes, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := product_of_powers_of_two_bound (B := P⁻¹.1) (product_of_powers_of_two_bound (A := P'.1) (fun i j => hp (i, j)) b) (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  exact this.trans_eq (by ring)

theorem all {W : Submodule ℝ (vec_2 n ℝ)} (h : ∀ i, int_to_rat_coe (cast_vec_int_to_rat (Pi.single i 1)) ∈ W) (w : vec_2 n ℝ) : w ∈ W := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h i using 1
  funext j; simp only [int_to_rat_coe, cast_vec_int_to_rat, Pi.single_apply]; split_ifs <;> simp
theorem matrix_int_to_zmod (v : sq_matrix n ℤ) (a : vec_2 n ℤ) : int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = int_to_rat_coe (cast_vec_int_to_rat (v *ᵥ a)) := by
  funext i; simp [int_matrix_to_real_matrix_quadratic_form_bounds, int_to_rat_coe, cast_vec_int_to_rat, mulVec, dotProduct]
theorem vec_single_of_vanishing (h : ∀ i, cast_vec_int_to_rat (v *ᵥ Pi.single i 1) ∈ W) (w : vec_2 D.n ℝ) : int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ w ∈ real_span_lie W :=
  all (W := (real_span_lie W).comap (int_matrix_to_real_matrix_quadratic_form_bounds v).mulVecLin) (fun i => by
    rw [Submodule.mem_comap, mulVecLin_apply, matrix_int_to_zmod]; exact coe_mem_real_span (h i)) w
theorem Q_to_B (o : D.compatible_tau_lie U y) (m : w ∈ real_span_lie U) (k : ∀ z ∈ real_span_lie U, w ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = 0) : w = 0 := by_contra fun ne => by
  have := (bounded_lattice_approximation.posDef_bounded_lattice_approximation o.1).dotProduct_mulVec_pos ne
  rw [star_trivial, bilinear_form_antisymmetry_bounded_lattice_approximation, k _ (bounded_lattice_approximation.mulVec_mem_extension o m), neg_zero] at this
  exact this.false
section
variable (p : D.projection_structure_step_filtration_projection U N v)
include p
theorem zeta_eval_pair : (0 : ℝ) < N := Nat.cast_pos.2 p.1
theorem poly_q_is (w : vec_2 D.n ℝ) : int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ w ∈ real_span_lie U := vec_single_of_vanishing (fun _ => (p.2 _).1) w
theorem p_ne_two_jet_integral_uniqueness (w : vec_2 D.n ℝ) (hz : z ∈ real_span_lie U) : (int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ w) ⬝ᵥ transpose_relation D.L ℝ *ᵥ z = N * (w ⬝ᵥ transpose_relation D.L ℝ *ᵥ z) := by
  rw [eq_comm, ← sub_eq_zero, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  refine all (W := LinearMap.ker ((dotProductBilin ℝ ℝ).flip (transpose_relation D.L ℝ *ᵥ z) ∘ₗ ((N : ℝ) • LinearMap.id - (int_matrix_to_real_matrix_quadratic_form_bounds v).mulVecLin)))
    (fun i => ?_) w
  change ((N : ℝ) • int_to_rat_coe _ - int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ _) ⬝ᵥ _ = 0
  rw [matrix_int_to_zmod, show ∀ a b : vec_2 D.n ℚ, (N : ℝ) • int_to_rat_coe a - int_to_rat_coe b = int_to_rat_coe ((N : ℚ) • a - b) from fun a b => funext fun i => by simp [int_to_rat_coe]]
  exact bounded_lattice_approximation.span_map_eq_map_span (dotProductBilin ℝ ℝ (int_to_rat_coe ((N : ℚ) • cast_vec_int_to_rat (Pi.single i 1) - cast_vec_int_to_rat (v *ᵥ Pi.single i 1))) ∘ₗ (transpose_relation D.L ℝ).mulVecLin) ⊥
    (fun b m => (Submodule.mem_bot ℝ).2 ((bounded_lattice_approximation.dot_prod_coe_commute _ b).trans (by rw [(p.2 _).2 b m, Rat.cast_zero]))) hz
variable (o : D.compatible_tau_lie U y)
include o
theorem two_pow_le_ack_three (m : w ∈ real_span_lie U) : int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ w = (N : ℝ) • w := sub_eq_zero.1 (Q_to_B o (sub_mem (poly_q_is p w) (Submodule.smul_mem _ _ m))
  fun _ k => by rw [sub_dotProduct, p_ne_two_jet_integral_uniqueness p w k, smul_dotProduct, smul_eq_mul, sub_self])
theorem pow_four_le_two_pow : (int_matrix_to_real_matrix_quadratic_form_bounds v)ᵀ * D.real_quadratic_operator y = D.real_quadratic_operator y * int_matrix_to_real_matrix_quadratic_form_bounds v := matrix_bilinear_form_injective fun a b => by
  have k : ∀ a b, N * (a ⬝ᵥ D.real_quadratic_operator y *ᵥ int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ b) = (int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ a) ⬝ᵥ D.real_quadratic_operator y *ᵥ int_matrix_to_real_matrix_quadratic_form_bounds v *ᵥ b := fun a b => by
    rw [bilinear_form_antisymmetry_bounded_lattice_approximation, bilinear_form_antisymmetry_bounded_lattice_approximation, p_ne_two_jet_integral_uniqueness p a (bounded_lattice_approximation.mulVec_mem_extension o (poly_q_is p b)), mul_neg]
  have s : ∀ a b, a ⬝ᵥ D.real_quadratic_operator y *ᵥ b = b ⬝ᵥ D.real_quadratic_operator y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, witt_trunc_lift o.1, dotProduct_comm]
  refine mul_left_cancel₀ (zeta_eval_pair p).ne' ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k, dotProduct_mulVec a, vecMul_transpose, s _ b, k, s]
theorem ad_H_is_diagonalizable : (((v * v).trace : ℤ) : ℝ) ≤ (D.n * N ^ 2 + 1 : ℕ) := by
  have q : int_matrix_to_real_matrix_quadratic_form_bounds v * int_matrix_to_real_matrix_quadratic_form_bounds v = (N : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, two_pow_le_ack_three p o (poly_q_is p _), smul_mulVec]
  have := P_idempotent (P := (N : ℝ)⁻¹ • int_matrix_to_real_matrix_quadratic_form_bounds v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ (zeta_eval_pair p).ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ (zeta_eval_pair p), Fintype.card_fin] at this
  rw [← trace_int_cast_commutes, determinant_mul_lie_lattice_entry_bounds, q, trace_smul, smul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this (zeta_eval_pair p).le]
theorem computable_pred_nat_le_computable_function_closure_5 (h : ∀ i, cast_vec_int_to_rat (v *ᵥ Pi.single i 1) ∈ W) : U ≤ W := fun _ m =>
  coe_mem_real_span_iff.1 (((real_span_lie W).smul_mem_iff (zeta_eval_pair p).ne').1 (two_pow_le_ack_three p o (coe_mem_real_span m) ▸ vec_single_of_vanishing h _))
end
theorem e_is {s C : ℝ} {m : ℕ} (h : s ≤ C * m) : s ≤ (⌈C⌉₊ * m : ℕ) :=
  h.trans (Nat.cast_mul (α := ℝ) _ m ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil C) m.cast_nonneg)
theorem existence_of_bounded_coefficients_bounded_approximation_properties_3 (monomial_inverse_map : def_integral_approximation_bound) (P : gl_int D.n) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ U y N, D.approximable_by_witness P c y → D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
    bounded_rational_submodule U (C * N ^ 2) ∧ ∃ v, D.projection_structure_step_filtration_projection U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  obtain ⟨C, H⟩ := monomial_inverse_map D P c hc
  refine ⟨⌈C⌉₊, fun U y N r o d => ?_⟩
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' := fun i j => e_is (m := N ^ 2) ((b i j).trans_eq (by rw [Nat.cast_pow]))
  refine ⟨computable_pred_nat_le_computable_function_closure_5 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i

theorem computable_snd_snd_triple (a : root_data_structure D U t x) : ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0 := a.2 _ a.1 (ad_self_zero _)
theorem injectivity_on_fiber (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (o : D.compatible_tau_lie U y) (m : x ∈ D.shifted_set U y) (a : root_data_structure D U t x) (b : root_data_structure D U t y) : x = y := by
  let Z := U ⊓ Submodule.comap (ad D.L ℚ (cast_vec_int_to_rat t)).mulVecLin ⊥
  have z : ∀ w ∈ Z, ad D.L ℚ (cast_vec_int_to_rat t) *ᵥ w = 0 := fun _ => And.right
  have h : ∀ w ∈ Z, ad D.L ℝ y *ᵥ int_to_rat_coe w = 0 := fun w k => b.2 w k.1 (by rw [ad_antisymmetric_simultaneous_diagonalization_lie, z w k, neg_zero])
  have e := ((galois_gl_finite_fiber_3 D ⊥ y (bounded_lattice_approximation.trivial_submodule_point_properties o.1)).2.1 Z ⟨o.1, fun u k w l => ⟨o.2.1 u k.1 w l.1, (twisted_discriminant _ _ _).trans (by
      rw [z u k, z w l, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero])⟩, fun w k => by rw [h w k]; exact zero_mem _⟩
    fun _ k => ⟨k.1, bounded_lattice_approximation.integral_form_monotone bot_le k.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun w k => by
      have := ad_y_squared_neg_one o.1 k.2
      rw [show ad D.L ℝ y *ᵥ w = 0 from ad_real_span_closure (W := ⊥) h w k.1, mulVec_zero, zero_eq_neg] at this
      exact this ▸ zero_mem _))
  refine sub_eq_zero.1 ((real_span_le_iff (W := ⊥)).2 (fun w (k : w = 0) => k ▸ funext fun _ => Rat.cast_zero)
    (e.ge ⟨m.1, real_span_inf.ge ⟨m.2, span_rational_comap_iff.2 ?_⟩⟩).2)
  rw [← ad_real_commutes_with_coe, mulVec_sub, ad_antisymmetric_simultaneous_diagonalization_lie _ x, ad_antisymmetric_simultaneous_diagonalization_lie _ y, computable_snd_snd_triple a, computable_snd_snd_triple b, sub_self]
  exact zero_mem _
theorem group_action_preserves_relation_bounded_approximation_properties_3 (h : preserves_structure D.L D.y₀ γ) (a : root_data_structure D U t x) : root_data_structure D (U.map (int_vec_to_rat γ).mulVecLin) (γ.1 *ᵥ t) (multiplicative_action_instance γ x) := by
  refine ⟨⟨_, a.1, (embedding_mul_vec _ _).symm⟩, ?_⟩
  rintro _ ⟨b, m, rfl⟩ e
  rw [embedding_mul_vec] at e
  have e' : ad D.L ℝ x *ᵥ int_to_rat_coe b = 0 := a.2 b m (by
    rw [← one_mulVec (ad D.L ℚ b *ᵥ _), ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, (parabolic_automorphism_structure.commutator_x (ad_int_equivariance h) b (cast_vec_int_to_rat t)).trans e, mulVec_zero])
  rw [spectral_sl2_analytic, mulVecLin_apply, bounded_lattice_approximation.rat_coe_mulVec_commute, bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]
  exact (parabolic_automorphism_structure.commutator_x (ad_int_equivariance h) x (int_to_rat_coe b)).symm.trans (by rw [e', mulVec_zero])
theorem inverse_transform_action (h : preserves_structure D.L D.y₀ γ) : (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * D.real_quadratic_operator (multiplicative_action_instance γ x) = D.real_quadratic_operator x * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 := by
  change (gl_int_to_matrix_R ℝ γ)ᵀ * -(transpose_relation D.L ℝ * left_mult_conjugation D.L (gl_int_to_matrix_R ℝ γ *ᵥ x)) = -(transpose_relation D.L ℝ * left_mult_conjugation D.L x) * gl_int_to_matrix_R ℝ γ⁻¹
  rw [parabolic_automorphism_structure.left_mult_conjugation (ad_int_equivariance h) (gl_int_to_matrix_R_inv γ).1, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, M_invariant_under_int_symplectic h]
theorem ad_L_anticommutes_with (h : ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat t) = 0) : (int_matrix_to_real_matrix_quadratic_form_bounds (ad D.L ℤ t))ᵀ * D.real_quadratic_operator x = D.real_quadratic_operator x * int_matrix_to_real_matrix_quadratic_form_bounds (-ad D.L ℤ t) := by
  have c : Commute (ad D.L ℝ x) (ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t))) := sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, h, ad_zero_simultaneous_diagonalization_lie])
  have e : int_matrix_to_real_matrix_quadratic_form_bounds (ad D.L ℤ t) = ad D.L ℝ (int_to_rat_coe (cast_vec_int_to_rat t)) := by
    rw [ad_real_commutes_with_coe, adjoint_commutes_with_coe]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [show int_matrix_to_real_matrix_quadratic_form_bounds (-ad D.L ℤ t) = -int_matrix_to_real_matrix_quadratic_form_bounds (ad D.L ℤ t) from Matrix.ext fun _ _ => Int.cast_neg _, e, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, neg_mul_neg, mul_neg,
    ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ((Commute.one_left _).add_left ((c.pow_left 2).smul_left (2 : ℝ))).eq]

open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
theorem sum_bounded_by_next_growth (monomial_inverse_map : def_integral_approximation_bound) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (action_preserves_subspace_and_rank : F.axiom_equivariance) (M_of : step_2_commutator_property) (submatrix_2 : Ab_condition_def) (bs : existence_of_special_jets) :
    irreducible_triple_structure := fun D P P' c hc => by
  obtain ⟨a, ha⟩ := submatrix_2 D
  obtain ⟨C1, h1⟩ := existence_of_bounded_coefficients_bounded_approximation_properties_3 monomial_inverse_map P hc
  obtain ⟨main_rank_bound, h2⟩ := existence_of_bounded_coefficients_bounded_approximation_properties_3 monomial_inverse_map P' hc
  obtain ⟨ring_hom_commutes, h3⟩ := bs D P P' c hc
  obtain ⟨m_def_11, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := polynomial_nat_bounded_by_power ((2 * (C main_rank_bound * .X ^ 2 + C ⌈m_def_11⌉₊ * (.X + 1) + C ⌈ring_hom_commutes⌉₊ * (C D.n * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U X Y r sc_inv_lam_pow_c d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, gamma_bound_to_self_bound, -⟩ := le_H_plus_one_times_pi D U y sc_inv_lam_pow_c.1
  obtain ⟨N, nb, mk_derivative_from_leibniz⟩ := (ha (D.exists_commute U) _ ((ha U _ (h1 U y X r sc_inv_lam_pow_c.1 d).1).2 ⊥ (show (⊥ : nat_le_mul_class D.n) ≤ _ from bot_le)).2).1 y gamma_bound_to_self_bound
  obtain ⟨v, predicate_from_base_condition⟩ := ((le_H_plus_one_times_pi D _ y gamma_bound_to_self_bound).2.1 N).1 mk_derivative_from_leibniz
  obtain ⟨S, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f (main_rank_bound * X ^ 2 + ⌈m_def_11⌉₊ * (Y + 1) + ⌈ring_hom_commutes⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : vec_2 D.n ℝ) => ∃ V t, D.compatible_tau_lie V p ∧ D.projection_structure_step_filtration_projection V X (of fun i j => d (0, i, j)) ∧
      root_data_structure D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - int_matrix_to_real_matrix_quadratic_form_bounds (of fun i j => d (2, i, j)) *ᵥ y ∈ real_span_lie V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ ⟨V', t', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩
    obtain rfl := le_antisymm (computable_pred_nat_le_computable_function_closure_5 a2 a1 fun _ => (k_leq_R_bound.2 _).1) (computable_pred_nat_le_computable_function_closure_5 k_leq_R_bound bound_iterated fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_L_injective_char_zero D.mem
      (by rw [adjoint_commutes_with_coe, adjoint_commutes_with_coe, a_le_t_minus_invR_times_J_with_Q, block_matrix_assembly] : ad D.L ℚ (cast_vec_int_to_rat t) = ad D.L ℚ (cast_vec_int_to_rat t'))) i)
    refine injectivity_on_fiber galois_gl_finite_fiber_3 bound_iterated ⟨a1.1, ((real_span_lie V).smul_mem_iff (zeta_eval_pair predicate_from_base_condition).ne').1 ?_⟩ a3 card_le_two_pow_T
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackermann_bound_by_A le_two_pow_T)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((C1 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have j_invariant_formula := ((galois_gl_finite_fiber_3 D U y sc_inv_lam_pow_c.1).1 x m).1
  have o' := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g j_invariant_formula).1
  obtain ⟨-, v', h_ev_submodule_transfer, bound_iterated⟩ := h2 _ _ X r' o' (bounded_lattice_approximation.map_preserves_dependence g d)
  have p' := group_action_preserves_relation_bounded_approximation_properties_3 g pi
  have k_leq_R_bound := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (ad_L_anticommutes_with (computable_snd_snd_triple p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ transpose_relation D.L ℤ *ᵥ γ.1 *ᵥ t = fixed_subfield_def D t t := by
      conv_rhs => rw [fixed_subfield_def, ← M_invariant_under_int_symplectic g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← ad_trace_bilinear_form, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have card_le_two_pow_T := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, transpose_mul, mul_assoc, inverse_transform_action g, ← mul_assoc, pow_four_le_two_pow predicate_from_base_condition (le_H_plus_one_times_pi D U x j_invariant_formula).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (matrix_bilinear_form_injective fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, bilinear_form_antisymmetry_bounded_lattice_approximation, bilinear_form_antisymmetry_bounded_lattice_approximation, bounded_lattice_approximation.linear_form_agrees_on_coset gamma_bound_to_self_bound m.2 (poly_q_is predicate_from_base_condition b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact ad_H_is_diagonalizable predicate_from_base_condition gamma_bound_to_self_bound)
  refine extended_structure_polynomial_ring_hom_triangulation (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_ev_submodule_transfer, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(bound_iterated i j).trans (Nat.cast_le.2 (by omega)), (e_is (k_leq_R_bound i j)).trans (Nat.cast_le.2 (by omega)),
      (e_is (card_le_two_pow_T i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := two_pow_le_ack_three predicate_from_base_condition gamma_bound_to_self_bound hz
    rw [mulVec_sub, Q_to_B gamma_bound_to_self_bound (poly_q_is predicate_from_base_condition u) fun z k => (p_ne_two_jet_integral_uniqueness predicate_from_base_condition u k).trans (mul_eq_zero_of_right _
      (((M_of D).2 y sc_inv_lam_pow_c.1.1).2.2 U ((field_descent_valuation_3 D U y).2 sc_inv_lam_pow_c).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • int_matrix_to_real_matrix_quadratic_form_bounds γ.1 *ᵥ x - int_matrix_to_real_matrix_quadratic_form_bounds (γ.1 * v) *ᵥ y ∈ _
    rw [determinant_mul_lie_lattice_entry_bounds, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact bounded_lattice_approximation.span_membership_under_map (Submodule.smul_mem _ _ (add_mem m.2 hu))

theorem good_filter {V : nat_le_mul_class D.n} (o : D.compatible_tau_lie U x) (hy : y ∈ D.X) (hm : U ≤ D.minimal_sub_object y) (m : x - y ∈ real_span_lie U) (a : D.good_sequence_properties V x)
    (b : ∀ u ∈ V, ∀ u' ∈ V, ad D.L ℚ u *ᵥ u' ∈ D.minimal_sub_object x) : D.good_sequence_properties (U ⊔ V ⊓ commutator_set D U U) y ∧
      ∀ u ∈ U ⊔ V ⊓ commutator_set D U U, ∀ u' ∈ U ⊔ V ⊓ commutator_set D U U, ad D.L ℚ u *ᵥ u' ∈ D.minimal_sub_object y := by
  have key : ∀ W, U ≤ W → (∀ u ∈ V ⊓ commutator_set D U U, ∀ u' ∈ V ⊓ commutator_set D U U, ad D.L ℚ u *ᵥ u' ∈ W) →
      ∀ u ∈ U ⊔ V ⊓ commutator_set D U U, ∀ u' ∈ U ⊔ V ⊓ commutator_set D U U, ad D.L ℚ u *ᵥ u' ∈ W := fun W l k u p u' p' => by
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨c', hc', e', coroot_commutes_with_other_e, rfl⟩ := Submodule.mem_sup.1 p'
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ad_antisymmetric_simultaneous_diagonalization_lie e c']
    exact add_mem (l (add_mem (o.2.1 c hc c' hc') (mem_annihilator_iff_mul_vec.1 coroot_commutes_with_other_e.2 c hc)))
      (add_mem (l (neg_mem (mem_annihilator_iff_mul_vec.1 he.2 c' hc'))) (k e he e' coroot_commutes_with_other_e))
  refine ⟨⟨hy, key _ le_sup_left fun u p u' p' => Submodule.mem_sup_right ⟨a.2.1 u p.1 u' p'.1, mem_annihilator_iff_mul_vec.2 fun c k => ?_⟩, ?_⟩,
    key _ hm fun u p u' p' => (sInf_le ⟨(projection_satisfies_relation hy).2.1, ?_⟩ : D.minimal_sub_object x ≤ D.minimal_sub_object y) (b u p.1 u' p'.1)⟩
  · rw [twisted_discriminant, ad_antisymmetric_simultaneous_diagonalization_lie u]
    exact add_mem (mem_annihilator_iff_mul_vec.1 p'.2 _ (mem_annihilator_iff_mul_vec.1 p.2 c k)) (neg_mem (mem_annihilator_iff_mul_vec.1 p.2 _ (mem_annihilator_iff_mul_vec.1 p'.2 c k)))
  · rw [← sub_sub_cancel x y]
    refine sub_mem (bounded_lattice_approximation.integral_form_monotone le_sup_right (real_span_inf.ge ⟨a.2.2, toR_mem_span_toR.2 fun φ => mem_annihilator_iff_mul_vec.2 fun c k => ?_⟩))
      (bounded_lattice_approximation.integral_form_monotone le_sup_left m)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← ad_map_linear_eq]
    exact neg_mem (toR_mem_span_toR.1 (o.2.2 c k) φ)
  · rw [← sub_add_cancel x y]
    exact add_mem (bounded_lattice_approximation.integral_form_monotone hm m) (projection_satisfies_relation hy).2.2

theorem implies_conjunction_of_properties (gamma_existence_2 : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (lv : F.theta_abelian_variety_heights) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (submatrix_2 : Ab_condition_def) (implies_four_properties : polynomial_pairing) : polynomial_nor_bound := fun D => by
  obtain ⟨c, PP, hc, R⟩ := gamma_existence_2 D
  obtain ⟨a, ha⟩ := submatrix_2 D
  choose C1 h1 using fun P : gl_int D.n => existence_of_bounded_coefficients_bounded_approximation_properties_3 monomial_inverse_map P hc
  obtain ⟨k, hk⟩ := polynomial_nat_bounded_by_power ((((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U y x X N₁ o hm m d cast_to_complex => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g ((galois_gl_finite_fiber_3 D U y o).1 x m).1).1
  have e := (action_preserves_subspace_and_rank D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at e
  obtain ⟨V, a1, a2, d'⟩ := (((implies_four_properties D).2 x m.1).2 N₁ cast_to_complex).1 γ hγ
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := good_filter o' (bounded_lattice_approximation.action_preserves_parabolic g o.1) (e ▸ Submodule.map_mono hm) ((bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ X r o' (bounded_lattice_approximation.map_preserves_dependence g d)).1 (by gcongr; omega)
  have s2 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ N₁ r (strong_implies_weak_condition a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, bounded_of_succ⟩ := (ha _ _ (height_sup_le_bounded_arithmetic_instances_3 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (strong_implies_weak_condition bound_iterated)
  have := (((implies_four_properties D).2 _ bound_iterated.1).2 N ⟨_, bound_iterated, k_leq_R_bound, bounded_of_succ⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at this
  exact ⟨N, this, nb.trans (hk _)⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
