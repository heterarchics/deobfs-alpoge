import Proofs.galois_descent_twist_analytic
import Proofs.lie_algebra_ad_stability
import Proofs.equivariant_homomorphism
import Proofs.matrix_exponential_convergence
import Proofs.kronecker_product_matrix
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties
open Matrix Filter Topology almost_complex_lattice_automorphic.L NormedSpace
variable {n : ℕ} {L : structure_alt_jac n} {x y Y Y' : Fin n → ℝ} {Q T : sq_matrix n ℝ} {s t : ℝ}
theorem trace_nonneg_from_posdef (h : Q.PosDef) (h' : (Q * T).PosSemidef) : 0 ≤ T.trace := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists h (T := T) (by
    have : (Q * T)ᵀ = Q * T := h'.1
    rwa [transpose_mul, show Qᵀ = Q from h.1] at this)
  refine (c.tr id fun a m => ?_).trans_eq (congrArg trace c.id)
  obtain ⟨v, z, e⟩ := c.span_covers_top a m
  have := h'.dotProduct_mulVec_nonneg v
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (mul_nonneg_iff_of_pos_right (h.dotProduct_mulVec_pos z)).1 this
theorem trace_inequality_monotone (c : idempotent_projection_properties Q T) {u v : ℝ → ℝ} (h : ∀ a b, 0 ≤ (u a - u b) * (v a - v b)) :
    (c.F u).trace * (c.F v).trace ≤ n * (c.F (u * v)).trace := by
  have k : ∀ p q r s : ℝ, (∀ a, 0 ≤ p * (u a * v a) - q * u a - r * v a + s * 1) →
      0 ≤ p * (c.F (u * v)).trace - q * (c.F u).trace - r * (c.F v).trace + s * n := fun p q r s h => by
    simpa only [map_add, map_sub, map_smul, map_one, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] using c.tr (p • (u * v) - q • u - r • v + s • 1) fun a _ => h a
  linarith [k n (c.F v).trace (c.F u).trace (c.F (u * v)).trace fun a => by
    linarith [k 1 (v a) (u a) (u a * v a) fun b => by linarith [h a b]]]
theorem posdef_is_open_geodesic_trace_ball_properties {X : Type} [TopologicalSpace X] {M : X → sq_matrix n ℝ} (c : Continuous M) {a : X} (h : (M a).PosDef) :
    ∀ᶠ b in 𝓝 a, (M b).IsHermitian → (M b).PosDef := by
  refine ((isCompact_sphere (0 : vec_2 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ M x *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))).mono fun x a p =>
        .of_dotProduct_mulVec_pos p fun v d => ?_
  have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem exp_ad_action_identity (h : y ∈ special_mu_set L) (v : vec_2 n ℝ) : exp (ad L ℝ (Real.pi • y)) *ᵥ v = left_mult_conjugation L y *ᵥ v := by
  have h1 := congrArg (· *ᵥ v) h.1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at h1
  rw [ad_smul_linear_bilinear_symplectic_bounds, left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  generalize ad L ℝ y = A at h1
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => ((matrix_entrywise_analytic_complex_structure_analytic_matrices.G.exp_of_nilpotent_truncated_series A u v t).fun_add (((Real.hasDerivAt_sin t).fun_mul
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.exp_of_nilpotent_truncated_series A u (A *ᵥ v) t)).fun_add (((Real.hasDerivAt_cos t).const_add 1).fun_mul
      (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.exp_of_nilpotent_truncated_series A u (A *ᵥ A *ᵥ v) t)))).congr_deriv (g' := 0) (by rw [h1, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) Real.pi 0
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith
variable (L) in
def inverse_shifted_imag_sq_is_order_1_smooth (x y : vec_2 n ℝ) : ℝ := (left_mult_conjugation L x * left_mult_conjugation L y).trace
variable (L) in
def upper_tail_sup (y Y : vec_2 n ℝ) : vec_2 n ℝ := exp (ad L ℝ Y) *ᵥ y
def exp_decay_factor (t a : ℝ) : ℝ := Real.exp (-2 * t * a)
theorem add_mul_single_index_vector_analyticity (s t : ℝ) : exp_decay_factor s * exp_decay_factor t = exp_decay_factor (s + t) := funext fun a => (Real.exp_add _ _).symm.trans (by
  unfold exp_decay_factor
  ring_nf)
theorem geodesic_at_zero_is_identity : upper_tail_sup L y 0 = y := by rw [upper_tail_sup, ad_zero_simultaneous_diagonalization_lie, NormedSpace.exp_zero, one_mulVec]
theorem distance_symmetry_geodesic_trace_ball_properties : inverse_shifted_imag_sq_is_order_1_smooth L x y = inverse_shifted_imag_sq_is_order_1_smooth L y x := trace_mul_comm _ _
theorem geodesic_direction_scalar_closed (p : eigenvector_equation L y Y) (t : ℝ) : eigenvector_equation L y (t • Y) := by rw [eigenvector_equation, mulVec_smul, p, smul_neg]
theorem imag_det_def (h : x ∈ special_mu_set L) : neg_j_times_tau L x * (left_mult_conjugation L x * left_mult_conjugation L y) = neg_j_times_tau L y := by
  rw [neg_j_times_tau, neg_j_times_tau, neg_mul, mul_assoc, ← mul_assoc (left_mult_conjugation L x), left_mult_involution h.1, one_mul]
variable (h : y ∈ special_mu_set L) (p : eigenvector_equation L y Y)
include h
theorem self_distance_is_n : inverse_shifted_imag_sq_is_order_1_smooth L y y = n := by rw [inverse_shifted_imag_sq_is_order_1_smooth, left_mult_involution h.1, trace_one, Fintype.card_fin]
include p
theorem to_transfer_data (c : idempotent_projection_properties (neg_j_times_tau L y) (ad L ℝ Y)) (t : ℝ) : left_mult_conjugation L (upper_tail_sup L y (t • Y)) = left_mult_conjugation L y * c.F (exp_decay_factor t) := by
  have := (geodesic_direction_scalar_closed p t).e_is_idempotent h rfl
  rw [show -ad L ℝ (t • Y) = c.F ((-t) • id) by rw [map_smul, c.id, ad_smul_linear_bilinear_symplectic_bounds, neg_smul], c.exp, ← map_mul] at this
  rw [← one_mul (left_mult_conjugation L _), ← left_mult_involution h.1, mul_assoc, upper_tail_sup, this]
  exact congrArg (fun f => left_mult_conjugation L y * c.F f) (funext fun a => (Real.exp_add _ _).symm.trans (congrArg Real.exp (by
    simp only [Pi.smul_apply, id, smul_eq_mul]
    ring)))
theorem distance_on_geodesic_line (c : idempotent_projection_properties (neg_j_times_tau L y) (ad L ℝ Y)) (s t : ℝ) : inverse_shifted_imag_sq_is_order_1_smooth L (upper_tail_sup L y (s • Y)) (upper_tail_sup L y (t • Y)) = (c.F (exp_decay_factor (t - s))).trace := by
  rw [inverse_shifted_imag_sq_is_order_1_smooth, to_transfer_data h p c t, show exp_decay_factor t = exp_decay_factor s * exp_decay_factor (t - s) by rw [add_mul_single_index_vector_analyticity, add_sub_cancel], map_mul, ← mul_assoc (left_mult_conjugation L y),
    ← to_transfer_data h p, ← mul_assoc, show left_mult_conjugation L (upper_tail_sup L y (s • Y)) * _ = 1 from left_mult_involution ((geodesic_direction_scalar_closed p s).exp_ad_maps_into_orbit h).1, one_mul]
theorem conv (hx : x ∈ special_mu_set L) {r : ℝ} (a : inverse_shifted_imag_sq_is_order_1_smooth L x y < r) (b : inverse_shifted_imag_sq_is_order_1_smooth L x (upper_tail_sup L y Y) < r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    inverse_shifted_imag_sq_is_order_1_smooth L x (upper_tail_sup L y (t • Y)) < r := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  have h1 : ∀ f : ℝ → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ (left_mult_conjugation L x * left_mult_conjugation L y * c.F f).trace := fun f hf => trace_nonneg_from_posdef (posDef_simultaneous_diagonalization_lie hx) (by
    convert (posDef_simultaneous_diagonalization_lie h).posSemidef.conjTranspose_mul_mul_same (c.F (Real.sqrt ∘ f)) using 1
    rw [conjTranspose_eq_transpose_of_trivial, c.sym, mul_assoc (neg_j_times_tau L y), ← map_mul, ← mul_assoc, imag_det_def hx]
    exact congrArg (fun f => neg_j_times_tau L y * c.F f) (funext fun a => (Real.mul_self_sqrt (hf a)).symm))
  have h2 := h1 ((1 - t) • 1 + t • exp_decay_factor 1 - exp_decay_factor t) fun a => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * 1 * a)) (sub_nonneg.2 t1) t0 (sub_add_cancel _ _)
    rw [Real.exp_zero, show (1 - t) • (0 : ℝ) + t • (-2 * 1 * a) = -2 * t * a by simp only [smul_eq_mul]; ring] at this
    exact sub_nonneg.2 this
  simp only [map_add, map_sub, map_smul, map_one, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc, ← to_transfer_data h p c,
    trace_add, trace_sub, trace_smul, one_smul] at h2
  exact (sub_nonneg.1 h2).trans_lt (convex_Iio r a b (sub_nonneg.2 t1) t0 (sub_add_cancel _ _))
theorem submultiplicativity_on_geodesic (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    inverse_shifted_imag_sq_is_order_1_smooth L y (upper_tail_sup L y (s • Y)) * inverse_shifted_imag_sq_is_order_1_smooth L (upper_tail_sup L y (s • Y)) (upper_tail_sup L y Y) ≤ n * inverse_shifted_imag_sq_is_order_1_smooth L y (upper_tail_sup L y Y) := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  have k : ∀ t, 0 ≤ t → Antitone (exp_decay_factor t) := fun t t0 a b l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (by linarith))
  have := trace_inequality_monotone c (u := exp_decay_factor (s - 0)) (v := exp_decay_factor (1 - s)) fun a b => (le_total a b).elim
    (fun l => mul_nonneg (sub_nonneg.2 (k _ (by linarith) l)) (sub_nonneg.2 (k _ (by linarith) l)))
    fun l => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (k _ (by linarith) l)) (sub_nonpos.2 (k _ (by linarith) l))
  rwa [add_mul_single_index_vector_analyticity, show s - 0 + (1 - s) = 1 - 0 by ring, ← distance_on_geodesic_line h p, ← distance_on_geodesic_line h p, ← distance_on_geodesic_line h p, zero_smul, one_smul, geodesic_at_zero_is_identity] at this
theorem low : n + Y ⬝ᵥ neg_j_times_tau L y *ᵥ Y ≤ inverse_shifted_imag_sq_is_order_1_smooth L y (upper_tail_sup L y Y) := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  have k : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x x0 => by
    linarith [Real.quadratic_le_exp_of_nonneg x0, Real.add_one_le_exp (-x)]
  have := c.tr (exp_decay_factor (1 - 0) + exp_decay_factor (0 - 1) - (2 : ℝ) • 1 - (2 : ℝ) • (id * id)) fun a _ => by
    show 0 ≤ Real.exp _ + Real.exp _ - 2 * 1 - 2 * (a * a)
    rw [show -2 * (1 - 0) * a = -(2 * a) by ring, show -2 * (0 - 1) * a = 2 * a by ring]
    rcases le_total 0 a with l | l
    · linarith [k (2 * a) (by linarith)]
    · have := k (-(2 * a)) (by linarith)
      rw [neg_neg] at this
      linarith
  simp only [map_add, map_sub, map_smul, map_one, map_mul, c.id, trace_add, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, ← distance_on_geodesic_line h p c, zero_smul, one_smul, geodesic_at_zero_is_identity, ← ad_trace_bilinear_form] at this
  rw [distance_symmetry_geodesic_trace_ball_properties (y := y)] at this
  rw [neg_j_times_tau, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg]
  linarith
theorem inj (p' : eigenvector_equation L y Y') (e : upper_tail_sup L y Y = upper_tail_sup L y Y') : Y = Y' := by
  obtain ⟨d⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (T := left_mult_conjugation L y * left_mult_conjugation L (upper_tail_sup L y Y)) (by
    rw [← show (neg_j_times_tau L y)ᵀ = neg_j_times_tau L y from (posDef_simultaneous_diagonalization_lie h).1, ← transpose_mul, imag_det_def h, show (neg_j_times_tau L y)ᵀ = neg_j_times_tau L y from (posDef_simultaneous_diagonalization_lie h).1, imag_det_def h]
    exact (posDef_simultaneous_diagonalization_lie (p.exp_ad_maps_into_orbit h)).1)
  have k : ∀ Z, eigenvector_equation L y Z → upper_tail_sup L y Y = upper_tail_sup L y Z → d.F Real.log = ad L ℝ ((-2 : ℝ) • Z) := fun Z q e => by
    obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (q.sym h)
    have := to_transfer_data h q c 1
    rw [one_smul] at this
    refine c.ext' fun a _ v boolean_component_weight => ?_
    rw [d.primrec_fst_of_tuple (a := exp_decay_factor 1 a) (by rw [e, this, ← mul_assoc, left_mult_involution h.1, one_mul, c.primrec_fst_of_tuple boolean_component_weight]), exp_decay_factor, Real.log_exp, ad_smul_linear_bilinear_symplectic_bounds,
      smul_mulVec, boolean_component_weight, smul_smul, mul_one]
  exact smul_right_injective _ (by norm_num) (ad_L_injective_char_zero h ((k Y p rfl).symm.trans (k Y' p' e)))
end almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties
