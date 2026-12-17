import Mathlib
import Proofs.p_adic_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {n : ℕ}

theorem hermitian_idempotent_product_identity {q : sq_matrix n ℂ} (hq : qᴴ = q) (h_eq_q : q * q = q) (A : sq_matrix n ℂ) :
    (A * q) * (A * q)ᴴ = A * q * Aᴴ := by
  rw [conjTranspose_mul, hq]
  linear_combination (norm := noncomm_ring) A * h_eq_q * Aᴴ

theorem hermitian_idempotent_trace_identity {p : sq_matrix n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (A : sq_matrix n ℂ) :
    trace ((p * A) * (p * A)ᴴ) = trace (p * (A * Aᴴ)) := by
  rw [conjTranspose_mul, hp, show p * A * (Aᴴ * p) = p * (A * Aᴴ) * p by noncomm_ring, trace_mul_cycle, hpp]

theorem double_projection_trace_identity {p q : sq_matrix n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_eq_q : q * q = q) (N : sq_matrix n ℂ) :
    trace ((p * N * q) * (p * N * q)ᴴ) = trace (p * N * q * Nᴴ) := by
  have e : (p * N * q) * (p * N * q)ᴴ = p * (N * q * Nᴴ) * p := by
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq]
    linear_combination (norm := noncomm_ring) p * N * h_eq_q * Nᴴ * p
  rw [e, trace_mul_cycle, hpp]
  simp only [mul_assoc]

theorem trace_decomposition_idempotents {p q : sq_matrix n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_eq_q : q * q = q) (N : sq_matrix n ℂ) :
    trace (N * Nᴴ) = trace ((p * N * q) * (p * N * q)ᴴ) + trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) +
      trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
  have hq' : (1 - q)ᴴ = 1 - q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have h_q_3 : (1 - q) * (1 - q) = 1 - q := by linear_combination (norm := noncomm_ring) h_eq_q
  have hp' : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hpp' : (1 - p) * (1 - p) = 1 - p := by linear_combination (norm := noncomm_ring) hpp
  rw [double_projection_trace_identity hp hpp hq h_eq_q, double_projection_trace_identity hp hpp hq' h_q_3, hermitian_idempotent_trace_identity hp' hpp', ← trace_add, ← trace_add]
  congr 1
  noncomm_ring

theorem trace_conj_transpose_nonneg (A : sq_matrix n ℂ) : 0 ≤ trace (A * Aᴴ) := (posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem norm_eq_real_part_of_nonneg {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

theorem trace_bound_with_projections {t p q N frame_scalar_multiplication_property : sq_matrix n ℂ} (h_norm_sq_nonneg : t * t = 1) (hN : Nᴴ = t * frame_scalar_multiplication_property * t)
    (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_eq_q : q * q = q)
    (top_level_sigma_equals_base : t * p = p ∨ t * p = -p) (finite_tiling_existence : q * t = q ∨ q * t = -q) :
    ‖trace (p * N * q * frame_scalar_multiplication_property)‖ ≤ (trace (t * frame_scalar_multiplication_property * t * N)).re ∧ (trace (p * N * q * frame_scalar_multiplication_property) = 0 → p * N * q = 0) := by
  have h_norm_bound_23 : frame_scalar_multiplication_property = t * Nᴴ * t := by
    rw [hN]
    linear_combination (norm := noncomm_ring) -(h_norm_sq_nonneg * frame_scalar_multiplication_property * t * t) - frame_scalar_multiplication_property * h_norm_sq_nonneg
  have c : trace (p * N * q * frame_scalar_multiplication_property) = trace ((t * p) * N * (q * t) * Nᴴ) := by
    rw [h_norm_bound_23, show p * N * q * (t * Nᴴ * t) = (p * N * q * t * Nᴴ) * t by noncomm_ring, trace_mul_comm]
    congr 1
    noncomm_ring
  have key : trace (p * N * q * frame_scalar_multiplication_property) = trace (p * N * q * Nᴴ) ∨
      trace (p * N * q * frame_scalar_multiplication_property) = -trace (p * N * q * Nᴴ) := by
    rw [c]
    rcases top_level_sigma_equals_base with h1 | h1 <;> rcases finite_tiling_existence with h2 | h2 <;> rw [h1, h2]
    · left; rfl
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · left; congr 1; noncomm_ring
  have T1 := double_projection_trace_identity hp hpp hq h_eq_q N
  have h0 := trace_conj_transpose_nonneg (p * N * q)
  have hs : trace (t * frame_scalar_multiplication_property * t * N) = trace ((p * N * q) * (p * N * q)ᴴ) +
      trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) + trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
    rw [← trace_decomposition_idempotents hp hpp hq h_eq_q N, ← hN, trace_mul_comm]
  have noetherian_implies_factorization_opaque : ‖trace (p * N * q * frame_scalar_multiplication_property)‖ = (trace ((p * N * q) * (p * N * q)ᴴ)).re := by
    rw [← norm_eq_real_part_of_nonneg h0, T1]
    rcases key with k | k
    · rw [k]
    · rw [k, norm_neg]
  refine ⟨?_, fun z => ?_⟩
  · rw [noetherian_implies_factorization_opaque, hs, Complex.add_re, Complex.add_re]
    have a := Complex.nonneg_iff.1 (trace_conj_transpose_nonneg (p * N * (1 - q)))
    have b := Complex.nonneg_iff.1 (trace_conj_transpose_nonneg ((1 - p) * N))
    linarith [a.1, b.1]
  · apply trace_mul_conjTranspose_self_eq_zero_iff.1
    rw [T1]
    rcases key with k | k
    · rw [← k, z]
    · rw [← neg_eq_zero, ← k, z]

theorem conjugation_preserves_adjoint_relation {B integral_inverse_pair P A A' : sq_matrix n ℂ} (h_lin_form_bound : B * integral_inverse_pair = 1) (hP : Bᴴ * B = P) (h : Aᴴ * P = P * A') :
    (B * A * integral_inverse_pair)ᴴ = B * A' * integral_inverse_pair := by
  have h_inverse_mul : integral_inverse_pairᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, h_lin_form_bound, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  linear_combination (norm := noncomm_ring) -(integral_inverse_pairᴴ * Aᴴ * Bᴴ) * h_lin_form_bound + integral_inverse_pairᴴ * Aᴴ * hP * integral_inverse_pair + integral_inverse_pairᴴ * h * integral_inverse_pair -
    integral_inverse_pairᴴ * hP * A' * integral_inverse_pair + h_inverse_mul * B * A' * integral_inverse_pair

theorem conjugated_projection_properties {B integral_inverse_pair K θ a : sq_matrix n ℂ} (h_lin_form_bound : B * integral_inverse_pair = 1) (hBB' : integral_inverse_pair * B = 1) (hP : Bᴴ * B = -(K * θ))
    (h_bounded_alg_dep : θᴴ * K = K * θ) (w_height_bound : (B * θ * integral_inverse_pair)ᴴ = B * θ * integral_inverse_pair) (imaginary_part_inequality : a * a = a) (main_implication_one_holds_number_theoretic_transfer : aᴴ * K = K * a)
    (analytic_equiv_property_implication : θ * a = a ∨ θ * a = -a) :
    (B * a * integral_inverse_pair)ᴴ = B * a * integral_inverse_pair ∧ (B * a * integral_inverse_pair) * (B * a * integral_inverse_pair) = B * a * integral_inverse_pair ∧
    ((B * θ * integral_inverse_pair) * (B * a * integral_inverse_pair) = B * a * integral_inverse_pair ∧ (B * a * integral_inverse_pair) * (B * θ * integral_inverse_pair) = B * a * integral_inverse_pair ∨
     (B * θ * integral_inverse_pair) * (B * a * integral_inverse_pair) = -(B * a * integral_inverse_pair) ∧ (B * a * integral_inverse_pair) * (B * θ * integral_inverse_pair) = -(B * a * integral_inverse_pair)) := by
  have hH : (B * a * integral_inverse_pair)ᴴ = B * a * integral_inverse_pair := by
    refine conjugation_preserves_adjoint_relation h_lin_form_bound hP ?_
    rcases analytic_equiv_property_implication with h | h
    · have c : aᴴ * θᴴ = aᴴ := by rw [← conjTranspose_mul, h]
      linear_combination (norm := noncomm_ring) aᴴ * h_bounded_alg_dep - c * K - main_implication_one_holds_number_theoretic_transfer + K * h
    · have c : aᴴ * θᴴ = -aᴴ := by rw [← conjTranspose_mul, h, conjTranspose_neg]
      linear_combination (norm := noncomm_ring) aᴴ * h_bounded_alg_dep - c * K + main_implication_one_holds_number_theoretic_transfer + K * h
  refine ⟨hH, by linear_combination (norm := noncomm_ring) B * a * hBB' * a * integral_inverse_pair + B * imaginary_part_inequality * integral_inverse_pair, ?_⟩
  rcases analytic_equiv_property_implication with h | h
  · have e : (B * θ * integral_inverse_pair) * (B * a * integral_inverse_pair) = B * a * integral_inverse_pair := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * integral_inverse_pair + B * h * integral_inverse_pair
    refine Or.inl ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, hH, w_height_bound] at this
  · have e : (B * θ * integral_inverse_pair) * (B * a * integral_inverse_pair) = -(B * a * integral_inverse_pair) := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * integral_inverse_pair + B * h * integral_inverse_pair
    refine Or.inr ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_neg, hH, w_height_bound] at this

theorem trace_invariant_under_conjugation_weight_decomposition_proximity {B integral_inverse_pair : sq_matrix n ℂ} (hBB' : integral_inverse_pair * B = 1) (X : sq_matrix n ℂ) : trace (B * X * integral_inverse_pair) = trace X := by
  rw [trace_mul_cycle, hBB', one_mul]

theorem trace_bound_with_projections_v2 {K θ G lie_subalgebra_carrier_condition π π₀ B integral_inverse_pair : sq_matrix n ℂ} (h_lin_form_bound : B * integral_inverse_pair = 1) (hBB' : integral_inverse_pair * B = 1) (hB : Bᴴ * B = -(K * θ))
    (theta_sq_bound : θ * θ = 1) (h_bounded_alg_dep : θᴴ * K = K * θ) (hGK : Gᴴ * K = K * lie_subalgebra_carrier_condition)
    (hp1 : π * π = π) (hp2 : πᴴ * K = K * π) (hp3 : θ * π = π ∨ θ * π = -π)
    (integral_valued_implies_bounded_denominator : π₀ * π₀ = π₀) (norm_inv_two_rat_le_one : π₀ᴴ * K = K * π₀) (hq3 : θ * π₀ = π₀ ∨ θ * π₀ = -π₀) :
    ‖trace (π * G * π₀ * lie_subalgebra_carrier_condition)‖ ≤ (trace (θ * lie_subalgebra_carrier_condition * θ * G)).re ∧ (trace (π * G * π₀ * lie_subalgebra_carrier_condition) = 0 → π * G * π₀ = 0) := by
  have w_height_bound : (B * θ * integral_inverse_pair)ᴴ = B * θ * integral_inverse_pair := conjugation_preserves_adjoint_relation h_lin_form_bound hB (by linear_combination (norm := noncomm_ring) -(h_bounded_alg_dep * θ))
  have nat_le_mul_height : (B * G * integral_inverse_pair)ᴴ = B * (θ * lie_subalgebra_carrier_condition * θ) * integral_inverse_pair :=
    conjugation_preserves_adjoint_relation h_lin_form_bound hB (by linear_combination (norm := noncomm_ring) -(hGK * θ) + K * theta_sq_bound * lie_subalgebra_carrier_condition * θ)
  obtain ⟨power_membership, project_onto_lie_g, prime_ideal⟩ := conjugated_projection_properties h_lin_form_bound hBB' hB h_bounded_alg_dep w_height_bound hp1 hp2 hp3
  obtain ⟨hh_decomposition, h_nonzero_proj, nonzero_label⟩ := conjugated_projection_properties h_lin_form_bound hBB' hB h_bounded_alg_dep w_height_bound integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3
  have h_norm_sq_nonneg : (B * θ * integral_inverse_pair) * (B * θ * integral_inverse_pair) = 1 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * θ * integral_inverse_pair + B * theta_sq_bound * integral_inverse_pair + h_lin_form_bound
  have hN : (B * G * integral_inverse_pair)ᴴ = (B * θ * integral_inverse_pair) * (B * lie_subalgebra_carrier_condition * integral_inverse_pair) * (B * θ * integral_inverse_pair) := by
    rw [nat_le_mul_height]
    linear_combination (norm := noncomm_ring) -(B * θ * hBB' * lie_subalgebra_carrier_condition * integral_inverse_pair * B * θ * integral_inverse_pair) - B * θ * lie_subalgebra_carrier_condition * hBB' * θ * integral_inverse_pair
  have core := trace_bound_with_projections h_norm_sq_nonneg hN power_membership project_onto_lie_g hh_decomposition h_nonzero_proj (prime_ideal.imp (·.1) (·.1)) (nonzero_label.imp (·.2) (·.2))
  have e1 : (B * π * integral_inverse_pair) * (B * G * integral_inverse_pair) * (B * π₀ * integral_inverse_pair) * (B * lie_subalgebra_carrier_condition * integral_inverse_pair) = B * (π * G * π₀ * lie_subalgebra_carrier_condition) * integral_inverse_pair := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (integral_inverse_pair * B) * π₀ * (integral_inverse_pair * B) * lie_subalgebra_carrier_condition * integral_inverse_pair +
      B * π * G * hBB' * π₀ * (integral_inverse_pair * B) * lie_subalgebra_carrier_condition * integral_inverse_pair + B * π * G * π₀ * hBB' * lie_subalgebra_carrier_condition * integral_inverse_pair
  have e2 : (B * θ * integral_inverse_pair) * (B * lie_subalgebra_carrier_condition * integral_inverse_pair) * (B * θ * integral_inverse_pair) * (B * G * integral_inverse_pair) = B * (θ * lie_subalgebra_carrier_condition * θ * G) * integral_inverse_pair := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * lie_subalgebra_carrier_condition * (integral_inverse_pair * B) * θ * (integral_inverse_pair * B) * G * integral_inverse_pair +
      B * θ * lie_subalgebra_carrier_condition * hBB' * θ * (integral_inverse_pair * B) * G * integral_inverse_pair + B * θ * lie_subalgebra_carrier_condition * θ * hBB' * G * integral_inverse_pair
  have g_inverse_lipschitz : (B * π * integral_inverse_pair) * (B * G * integral_inverse_pair) * (B * π₀ * integral_inverse_pair) = B * (π * G * π₀) * integral_inverse_pair := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (integral_inverse_pair * B) * π₀ * integral_inverse_pair + B * π * G * hBB' * π₀ * integral_inverse_pair
  rw [e1, trace_invariant_under_conjugation_weight_decomposition_proximity hBB', e2, trace_invariant_under_conjugation_weight_decomposition_proximity hBB'] at core
  refine ⟨core.1, fun z => ?_⟩
  have h0 := core.2 z
  rw [g_inverse_lipschitz] at h0
  linear_combination (norm := noncomm_ring) integral_inverse_pair * h0 * B - hBB' * (π * G * π₀) * (integral_inverse_pair * B) - (π * G * π₀) * hBB'

theorem real_matrix_map_preserves_mul {A B : sq_matrix n ℝ} : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem rational_matrix_map_preserves_mul {A B : sq_matrix n ℚ} : (A * B).map ((↑) : ℚ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem real_matrix_map_conj_equals_transpose (A : sq_matrix n ℝ) : (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
theorem rational_matrix_map_conj_equals_transpose (A : sq_matrix n ℚ) : (A.map ((↑) : ℚ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
end

theorem height_bound_from_derivations_holds : trace_norm_inequality := by
  intro D g π π₀ θ x hx hg hθ hπ
  dsimp only
  obtain ⟨h3, hpd⟩ : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx
  obtain ⟨e_base_sequence, a0, hS⟩ : ∃ S : sq_matrix D.n ℝ, Sᵀ = S ∧ S * S = -(transpose_relation D.L ℝ * almost_complex_lattice_automorphic.L.left_mult_conjugation D.L x) :=
    ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).posSemidef.1, CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg⟩
  obtain ⟨pair_relation_def, height_zero_real⟩ := (isUnit_of_mul_isUnit_left (x := e_base_sequence) (y := e_base_sequence) (by rw [hS]; exact hpd.isUnit)).exists_right_inv
  have rho_preserves_integral_subring := mul_eq_one_comm.1 height_zero_real
  have k_div_r_nonneg : (transpose_relation D.L ℝ).map ((↑) : ℝ → ℂ) = transpose_relation D.L ℂ := by ext i j; simp [transpose_relation]
  have h_spectral_bound : (transpose_relation D.L ℚ).map ((↑) : ℚ → ℂ) = transpose_relation D.L ℂ := by ext i j; simp [transpose_relation]
  have weighted_sum_bound_sieve_approximation_implications : (almost_complex_lattice_automorphic.L.left_mult_conjugation D.L x)ᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * almost_complex_lattice_automorphic.L.left_mult_conjugation D.L x := by
    have e := almost_complex_lattice_automorphic.L.ad_transpose_anti_commute (L := D.L) x
    simp only [almost_complex_lattice_automorphic.L.left_mult_conjugation, pow_two, transpose_add, transpose_one, transpose_smul, transpose_mul, two_smul]
    linear_combination (norm := noncomm_ring) (ad D.L ℝ x)ᵀ * e + (ad D.L ℝ x)ᵀ * e - e * ad D.L ℝ x - e * ad D.L ℝ x
  have hgg : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
  have hgk := almost_complex_lattice_automorphic.L.parabolic_automorphism_structure.transpose_relation hg hgg
  have h_iso : matrix_determinant_diophantine_approximation.map_ofReal_formula g.1 * matrix_determinant_diophantine_approximation.map_ofReal_formula g⁻¹.1 = 1 := by
    simp only [matrix_determinant_diophantine_approximation.map_ofReal_formula]
    rw [← rational_matrix_map_preserves_mul, hgg]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_aeval_eq_9 : (matrix_determinant_diophantine_approximation.map_ofReal_formula g.1)ᴴ * transpose_relation D.L ℂ * matrix_determinant_diophantine_approximation.map_ofReal_formula g.1 = transpose_relation D.L ℂ := by
    simp only [matrix_determinant_diophantine_approximation.map_ofReal_formula]
    rw [rational_matrix_map_conj_equals_transpose, ← h_spectral_bound, ← rational_matrix_map_preserves_mul, ← rational_matrix_map_preserves_mul, hgk]
  have hGK : (matrix_determinant_diophantine_approximation.map_ofReal_formula g.1)ᴴ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * matrix_determinant_diophantine_approximation.map_ofReal_formula g⁻¹.1 := by
    linear_combination (norm := noncomm_ring) -((matrix_determinant_diophantine_approximation.map_ofReal_formula g.1)ᴴ * transpose_relation D.L ℂ) * h_iso + h_aeval_eq_9 * matrix_determinant_diophantine_approximation.map_ofReal_formula g⁻¹.1
  have theta_sq_bound : θ * θ = 1 := by
    rw [hθ, ← real_matrix_map_preserves_mul, almost_complex_lattice_automorphic.L.left_mult_involution h3]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_bounded_alg_dep : θᴴ * transpose_relation D.L ℂ = transpose_relation D.L ℂ * θ := by
    rw [hθ, real_matrix_map_conj_equals_transpose, ← k_div_r_nonneg, ← real_matrix_map_preserves_mul, ← real_matrix_map_preserves_mul, weighted_sum_bound_sieve_approximation_implications]
  have poly_eval_nonzero_2 : -(transpose_relation D.L ℝ * almost_complex_lattice_automorphic.L.left_mult_conjugation D.L x) = e_base_sequenceᵀ * e_base_sequence := by rw [a0, hS]
  have hB : (e_base_sequence.map ((↑) : ℝ → ℂ))ᴴ * e_base_sequence.map (↑) = -(transpose_relation D.L ℂ * θ) := by
    rw [real_matrix_map_conj_equals_transpose, ← real_matrix_map_preserves_mul, ← poly_eval_nonzero_2, hθ, ← k_div_r_nonneg, ← real_matrix_map_preserves_mul]
    ext i j
    simp
  have h_lin_form_bound : e_base_sequence.map ((↑) : ℝ → ℂ) * pair_relation_def.map (↑) = 1 := by
    rw [← real_matrix_map_preserves_mul, height_zero_real]
    exact Matrix.map_one _ (by simp) (by simp)
  have hBB' : pair_relation_def.map ((↑) : ℝ → ℂ) * e_base_sequence.map (↑) = 1 := by
    rw [← real_matrix_map_preserves_mul, rho_preserves_integral_subring]
    exact Matrix.map_one _ (by simp) (by simp)
  have hm : ∀ A : sq_matrix D.n ℚ, (W.over_morphism_component_properties A).map ((↑) : ℝ → ℂ) = matrix_determinant_diophantine_approximation.map_ofReal_formula A := fun A => by
    ext i j; simp [W.over_morphism_component_properties, matrix_determinant_diophantine_approximation.map_ofReal_formula]
  have h_total_degree : ((has_transition D x g : ℝ) : ℂ) = trace (θ * matrix_determinant_diophantine_approximation.map_ofReal_formula g⁻¹.1 * θ * matrix_determinant_diophantine_approximation.map_ofReal_formula g.1) := by
    rw [hθ, ← hm, ← hm, ← real_matrix_map_preserves_mul, ← real_matrix_map_preserves_mul, ← real_matrix_map_preserves_mul]
    simp [has_transition, Matrix.trace]
  obtain ⟨a1, a2, a3⟩ := hπ π (by simp)
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hπ π₀ (by simp)
  have c := trace_bound_with_projections_v2 h_lin_form_bound hBB' hB theta_sq_bound h_bounded_alg_dep hGK a1 a2 a3 bound_iterated k_leq_R_bound card_le_two_pow_T
  have e : has_transition D x g = (trace (θ * matrix_determinant_diophantine_approximation.map_ofReal_formula g⁻¹.1 * θ * matrix_determinant_diophantine_approximation.map_ofReal_formula g.1)).re := by rw [← h_total_degree, Complex.ofReal_re]
  rw [e]
  exact c

end almost_complex_lattice_automorphic.weight_decomposition_proximity
