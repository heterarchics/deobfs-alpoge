import Proofs.gaussian_approximation_symmetry
import Proofs.lattice_smoothness_bounds
import Proofs.sin_arctan_identities
import Proofs.symmetry_instance_exists

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace good_triples_height.C.arc_relation_property
open matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.analysis_matrix_tools Matrix Complex Finset
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper)
open theta_series_lie_algebra (extended_siegel_domain delta_i twist_unit abs_ev at_5)
open strong_lift_property (sym_is_symm_inv)
variable {g r : ℕ}

def make_tuple (τ : triplet_structure g) (z : Matrix (Fin g) (Fin r) ℂ) (w : triplet_structure r) : triplet_structure (g + r) :=
  (fromBlocks τ z zᵀ w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem symmetric_matrix_from_blocks_extract (τ : triplet_structure g) (z : Matrix (Fin g) (Fin r) ℂ) (w : triplet_structure r) :
    delta_i (make_tuple τ z w) = τ ∧ twist_unit (make_tuple τ z w) = z ∧ bound_n_H (make_tuple τ z w) = w :=
  ⟨by ext i j; simp [delta_i, make_tuple], by ext i j; simp [twist_unit, make_tuple], by ext i j; simp [bound_n_H, make_tuple]⟩

theorem bilinear_map_equality {T : triplet_structure (g + r)} (h : T.IsSymm) : make_tuple (delta_i T) (twist_unit T) (bound_n_H T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [make_tuple, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exacts [rfl, rfl, h.apply _ _, rfl]

theorem block_matrix_entry_property_lift {X : Type} {P : (X → ℂ) → Prop} {τ : X → triplet_structure g} {z : X → Matrix (Fin g) (Fin r) ℂ} {w : X → triplet_structure r}
    (h1 : ∀ i j, P fun x => τ x i j) (h2 : ∀ i j, P fun x => z x i j) (h3 : ∀ i j, P fun x => w x i j) (i j : Fin (g + r)) :
    P fun x => make_tuple (τ x) (z x) (w x) i j := by
  simp only [make_tuple, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h1 _ _, h2 _ _, h2 _ _, h3 _ _]

theorem sym_injective_analytic_parametrization {u v : upper_triangle_function g} (e : sym u = sym v) : u = v :=
  funext fun p => (sym_eq_v_of_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (sym_eq_v_of_le _ p.2))
theorem sym_preserves_symmetry (v : upper_triangle_function g) : (sym v).IsSymm := IsSymm.ext fun _ _ => sym_symm_analysis_matrix_tools _ _ _
theorem real_valued_map_in_remainder_component (t : analysis_matrix_tools.bound_predicate g → ℝ) : reindexed_product_function t ∈ divisibility_structure g := (close_to_implies_psd_and_diag_bound (Metric.mem_closedBall_self (by positivity))).1

theorem product_of_powers_of_two_bound {A : Matrix (Fin g) (Fin g) ℝ} {B : Matrix (Fin g) (Fin r) ℝ} {a : ℝ} (hA : ∀ i j, |A i j| ≤ a)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin g) (j : Fin r) : |(A * B) i j| ≤ g * a :=
  sum_abs_bound_analysis_matrix_tools univ ((abs_nonneg _).trans (hA i i)) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hB k j)).trans (hA i k))

theorem unique_solution_bound {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) {A : Matrix (Fin g) (Fin r) ℝ} {ε : ℝ} (h : ∀ i j, |((sym v).map im * A) i j| ≤ ε)
    (i : Fin g) (j : Fin r) : |A i j| ≤ (q_nonneg g : ℝ) ^ 2 * (g * ε) :=
  matrix_vector_bound (Y := (sym v).map im) (m := fun i => A i j) (by linarith [(lower_bound g).2.2.2]) boolean_component_weight.1 boolean_component_weight.2.2.1 (fun i => h i j) i

abbrev parameter_space_type (g r : ℕ) := analysis_matrix_tools.bound_predicate g ⊕ ((Fin g × Fin r) ⊕ Fin g × Fin r) ⊕ analysis_matrix_tools.bound_predicate r
def trace_sequence (x : parameter_space_type g r → ℝ) : upper_triangle_function g := reindexed_product_function (preserves_mem (x ∘ .inl))
def property_z_monotone_in_R (x : parameter_space_type g r → ℝ) : Matrix (Fin g) (Fin r) ℝ := of fun i j => 3 / 2 * Q_a_le_J (x (.inr (.inl (.inr (i, j)))))
def integer_cast_bound_at_level (x : parameter_space_type g r → ℝ) : Matrix (Fin g) (Fin r) ℂ :=
  of fun i j => ⟨(g + 2) ^ 2 * Q_a_le_J (x (.inr (.inl (.inl (i, j))))), ((sym (trace_sequence x)).map im * property_z_monotone_in_R x) i j⟩
def index_map_apply (x : parameter_space_type g r → ℝ) : upper_triangle_function r := fun p => ⟨(g + 2) ^ 2 * Q_a_le_J (x (.inr (.inr (.inl p)))), x (.inr (.inr (.inr p)))⟩
def embed_real_to_lattice (x : parameter_space_type g r → ℝ) : triplet_structure (g + r) := make_tuple (sym (trace_sequence x)) (integer_cast_bound_at_level x) (sym (index_map_apply x))

theorem sym_entry_bound (i j : Fin g) (x : parameter_space_type g r → ℝ) : |(sym (trace_sequence x) i j).re| ≤ 3 / 4 :=
  symmetric_function_property_preservation (P := fun f => ∀ x, |(f x).re| ≤ 3 / 4) (w := trace_sequence) (fun p x => by
    simp only [trace_sequence, re_eq, edge_eval_inl_formula]; exact opaque_fn_scaled_bound (by norm_num) _) i j x

theorem pair_set_bounded_dependence_structure (x : parameter_space_type g r → ℝ) : bounded_strip_region (embed_real_to_lattice x) := by
  obtain ⟨e1, e2, -⟩ := symmetric_matrix_from_blocks_extract (sym (trace_sequence x)) (integer_cast_bound_at_level x) (sym (index_map_apply x))
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have a1 : ∀ i j (x : parameter_space_type g r → ℝ), |(integer_cast_bound_at_level x i j).re| ≤ (g + 2 : ℝ) ^ 2 := fun i j x =>
    opaque_fn_scaled_bound (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inl (.inl (i, j)))))
  have a2 := symmetric_function_property_preservation (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (w := index_map_apply (g := g) (r := r)) fun p x =>
    opaque_fn_scaled_bound (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inr (.inl p))))
  have a3 := block_matrix_entry_property_lift (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (τ := fun x => sym (trace_sequence x)) (z := integer_cast_bound_at_level)
    (w := fun x => sym (index_map_apply x)) (fun i j x => (sym_entry_bound i j x).trans (by nlinarith)) a1 a2
  have a_le_t_minus_invR_times_J_with_Q : (integer_cast_bound_at_level x).map im = (sym (trace_sequence x)).map im * property_z_monotone_in_R x := Matrix.ext fun _ _ => rfl
  have ackermann_bound_by_A : (fromBlocks (sym (trace_sequence x)) (integer_cast_bound_at_level x) (integer_cast_bound_at_level x)ᵀ (sym (index_map_apply x))).IsSymm := .fromBlocks (sym_preserves_symmetry _) rfl (sym_preserves_symmetry _)
  refine ⟨ackermann_bound_by_A.submatrix _, ?_, fun i j => a3 i j x, property_z_monotone_in_R x,
    fun i j => opaque_fn_scaled_bound (by norm_num) (x (.inr (.inl (.inr (i, j))))), by rw [embed_real_to_lattice, e1, e2, a_le_t_minus_invR_times_J_with_Q]⟩
  rw [embed_real_to_lattice, e1]
  refine ⟨sym_preserves_symmetry _, fun i j => sym_entry_bound i j x, of fun a b => nonunit_iff_valuation_lt_one a b (preserves_mem (x ∘ .inl)), fun k => indicator_vec k (preserves_mem (x ∘ .inl)),
    (teichm_ller_lift _).one, (teichm_ller_lift _).zero, fun i j l => ?_, (mv_poly_has_growth_bound _).pos, (adjacent_ratio_bounds _).1, (adjacent_ratio_bounds _).2, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, edge_eval_inr_formula l]; exact opaque_fn_scaled_bound (by norm_num) _
  · rw [transpose_diagonal_matrix_entry_formula]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (closedBall_entry_bound (Metric.mem_closedBall_self le_rfl) i j))

theorem inj {x y : parameter_space_type g r → ℝ} (e : embed_real_to_lattice x = embed_real_to_lattice y) : x = y := by
  obtain ⟨a1, a2, a3⟩ := symmetric_matrix_from_blocks_extract (sym (trace_sequence x)) (integer_cast_bound_at_level x) (sym (index_map_apply x))
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := symmetric_matrix_from_blocks_extract (sym (trace_sequence y)) (integer_cast_bound_at_level y) (sym (index_map_apply y))
  have e1 : trace_sequence x = trace_sequence y := sym_injective_analytic_parametrization (a1.symm.trans ((congrArg delta_i e).trans bound_iterated))
  have e2 : integer_cast_bound_at_level x = integer_cast_bound_at_level y := a2.symm.trans ((congrArg twist_unit e).trans k_leq_R_bound)
  have g_inverse_lipschitz : index_map_apply x = index_map_apply y := sym_injective_analytic_parametrization (a3.symm.trans ((congrArg bound_n_H e).trans card_le_two_pow_T))
  have c : (g + 2 : ℝ) ^ 2 ≠ 0 := by positivity
  funext l
  rcases l with l | (p | p) | p | p
  · exact congrFun (tangent_transform_injective (t_eq_t_prime_from_componentwise_agreement (fun p => (re_eq _ p).symm.trans ((congrArg re (congrFun e1 p)).trans (re_eq _ p)))
      fun i j h => (im_eq _ ⟨(i, j), h⟩).symm.trans ((congrArg im (congrFun e1 _)).trans (im_eq _ ⟨(i, j), h⟩)))) l
  · exact injective_analysis_matrix_tools (mul_left_cancel₀ c (congrArg re (congrFun₂ e2 p.1 p.2)))
  · have k := unique_solution_bound (real_valued_map_in_remainder_component (preserves_mem (y ∘ .inl))) (A := property_z_monotone_in_R x - property_z_monotone_in_R y) (ε := 0) (fun i j => by
      have : ((sym (trace_sequence x)).map im * property_z_monotone_in_R x) i j = ((sym (trace_sequence y)).map im * property_z_monotone_in_R y) i j := congrArg im (congrFun₂ e2 i j)
      rw [e1, trace_sequence] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, abs_zero]) p.1 p.2
    rw [mul_zero, mul_zero, abs_nonpos_iff, Matrix.sub_apply, sub_eq_zero] at k
    exact injective_analysis_matrix_tools (mul_left_cancel₀ (show (3 / 2 : ℝ) ≠ 0 by norm_num) k)
  · exact injective_analysis_matrix_tools (mul_left_cancel₀ c (congrArg re (congrFun g_inverse_lipschitz p)))
  · exact congrArg im (congrFun g_inverse_lipschitz p)

theorem omega_matrix_def {L : List (zero_count_main.bracket_structure (parameter_space_type g r))} (hL : ∀ l, (fun x : parameter_space_type g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ L) (i j : Fin (g + r)) :
    re_im_in_power_of_W L (3 * g + 9) fun x => embed_real_to_lattice x i j := by
  have a := symmetric_function_property_preservation (P := re_im_in_power_of_W L (3 * g + 2 + 2)) (w := trace_sequence) fun p =>
    ⟨by simp only [trace_sequence, re_eq, edge_eval_inl_formula]; exact zero_count_main.A.up (by omega) (scaled_basis_function_in_weight_space hL _ (.inl (.inl p))),
      by simp only [trace_sequence, im_eq]; exact composed_function_in_weight_space hL _ _ _⟩
  refine block_matrix_entry_property_lift (fun i j => degree_monotonicity_analysis_matrix_tools (a i j) (by omega)) (fun i j => ⟨zero_count_main.A.up (by omega) (scaled_basis_function_in_weight_space hL _ _), ?_⟩)
    (symmetric_function_property_preservation (w := index_map_apply) fun p => ⟨zero_count_main.A.up (by omega) (scaled_basis_function_in_weight_space hL _ _),
      zero_count_main.A.up (by omega) ((pow_one (zero_count_main.W L)).ge (zero_count_main.A.co_output_in_cone _))⟩) i j
  have e : (fun x => (integer_cast_bound_at_level x i j).im) =
      ∑ k, (fun x => (sym (trace_sequence x) i k).im) * fun x : parameter_space_type g r → ℝ => 3 / 2 * Q_a_le_J (x (.inr (.inl (.inr (k, j))))) :=
    funext fun x => by rw [Finset.sum_apply]; exact Matrix.mul_apply
  rw [e]
  exact sum_mem fun k _ => zero_count_main.A.up (by omega) (zero_count_main.A.mul_mem_weierstrass_pow (a i k).2 (scaled_basis_function_in_weight_space hL _ _))

theorem lattice_entry_bounds {T : triplet_structure (g + r)} (h : is_bounded_matrix T) : (∀ i j, |(twist_unit T i j).re| ≤ g + 1) ∧ ∀ i j, |(bound_n_H T i j).re| ≤ 1 + g * (g + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have a : ∀ i j, |(twist_unit T i j).re| ≤ g + 1 := fun i j => by
    have matrix_right_inverse : |(twist_unit T i j).re - ((delta_i T).map re * (((delta_i T).map im)⁻¹ * (twist_unit T).map im)) i j| ≤ 1 := h2 (.inl i) j
    have matrix_left_inverse := product_of_powers_of_two_bound (A := (delta_i T).map re) (B := ((delta_i T).map im)⁻¹ * (twist_unit T).map im) (a := 1)
      (fun i j => (h1.2.1 i j).trans (by norm_num)) (fun i j => (abs_neg _).ge.trans (h2 (.inr i) j)) i j
    linarith [abs_sub_abs_le_abs_sub (twist_unit T i j).re (((delta_i T).map re * (((delta_i T).map im)⁻¹ * (twist_unit T).map im)) i j)]
  refine ⟨a, fun i j => ?_⟩
  have b : ∀ i j, |∑ k, abs_ev T (.inr k) i * (twist_unit T k j).re| ≤ g * (g + 1) := fun i j => sum_abs_bound_analysis_matrix_tools univ (by positivity) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h2 _ _)).trans (a _ _))
  have e : at_5 T i j = bound_n_H T i j + ((2⁻¹ : ℝ) : ℂ) *
      (∑ k, (abs_ev T (.inr k) i : ℂ) * twist_unit T k j + ∑ k, (abs_ev T (.inr k) j : ℂ) * twist_unit T k i) := by
    rw [ofReal_inv, ofReal_ofNat]
    simp only [at_5, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, mul_comm (twist_unit T _ i)]
    rfl
  have k := h3 i j
  simp only [e, add_re, re_ofReal_mul, re_sum, abs_le] at k
  rw [abs_le]
  constructor <;> linarith [k.1, k.2, (abs_le.1 (b i j)).1, (abs_le.1 (b i j)).2, (abs_le.1 (b j i)).1, (abs_le.1 (b j i)).2]

theorem exists_tau_matching_JQ {b : ℕ} (hb : iterated_power_tower_bounded_height_finiteness 3 (g + 8) ≤ b) {T : triplet_structure (g + r)} (h : witt_congruence_pair b T) : ∃ x, embed_real_to_lattice x = T := by
  obtain ⟨⟨t1, t2⟩, S, hS, h⟩ := h
  obtain ⟨r1, r2⟩ := lattice_entry_bounds hS
  obtain ⟨-, ⟨s1', s2, ν, d, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩, cancellation_mod_three, -⟩ := hS
  obtain ⟨-, shift_two, degree_triple, square_cubic_bound⟩ := lower_bound g
  have triangular_action_conditions : (0 : ℝ) < q_nonneg g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ q_nonneg g := by nlinarith
  have exponent_q_P : 4 * (g + 1 : ℝ) ≤ q_nonneg g := by nlinarith
  have e0 : 0 < 1 / (q_nonneg g : ℝ) ^ 4 := by positivity
  have e2 : (q_nonneg g : ℝ) ^ 2 * ((q_nonneg g : ℝ) ^ 2 * (1 / (q_nonneg g : ℝ) ^ 4)) = 1 := by field_simp
  have g_inverse_lipschitz : 1 / (q_nonneg g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
  have eventually_property_c_at_top : q_nonneg g ^ 4 ≤ b := (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans
    ((E.o_lower_and_upper_bounds g).2.2.2.trans ((iterated_op_monotone (by norm_num) _).trans hb))
  replace h := fun i j => (h i j).trans (one_div_le_one_div_of_le (pow_pos triangular_action_conditions 4) (by exact_mod_cast eventually_property_c_at_top))
  generalize 1 / (q_nonneg g : ℝ) ^ 4 = ε at h e0 e2 g_inverse_lipschitz
  have kappa_injective : 0 < (q_nonneg g : ℝ) ^ 2 * ε := by positivity
  have hr : ∀ i j, |(T i j).re| ≤ |(S i j).re| + ε := fun i j => by
    linarith [abs_sub_abs_le_abs_sub (T i j).re (S i j).re, show |(T i j).re - (S i j).re| ≤ ε from (abs_re_le_norm _).trans (h i j)]
  have hi : ∀ i j, |(T i j).im - (S i j).im| ≤ ε := fun i j => (abs_im_le_norm (T i j - S i j)).trans (h i j)
  have u : good_action_structure ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have p_adic_prime_nonzero := cholesky_exact u a_le_t_minus_invR_times_J_with_Q fun i j _ => rfl
  obtain ⟨t0, -, k_leq_R_bound, -⟩ := existence_of_approximating_solution (Y := gram_matrix_analysis_matrix_tools ν d) (η := 0) 0 (fun _ => by simp) a1 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six (fun i => by linarith [a_le_t_minus_invR_times_J_with_Q i])
    fun i j h => by simp [p_adic_prime_nonzero i j h]
  have dl : ∀ i, 8 * (q_nonneg g * ε) ≤ d i := fun i => by
    have := (mv_poly_has_growth_bound t0).one i
    simp only [k_leq_R_bound, p_adic_prime_nonzero i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ triangular_action_conditions
    nlinarith [mul_le_mul_of_nonneg_right cN (a_le_t_minus_invR_times_J_with_Q i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (q_nonneg g : ℝ) ^ 2 by nlinarith) kappa_injective.le]
  have η := mul_le_mul_of_nonneg_right shift_two e0.le
  have sp : sym (restrict_upper (delta_i T)) = delta_i T := sym_is_symm_inv t2.1
  obtain ⟨x1, c1, abs_le_one_cases⟩ := main_existence_theorem_analysis_matrix_tools (Y := tail_2 (restrict_upper (delta_i T))) (fun q => (restrict_upper (delta_i T) q).re)
    (fun q => (hr _ _).trans_lt (by linarith [show |(S (Fin.castAdd r q.1.1) (Fin.castAdd r q.1.2)).re| ≤ 1 / 2 from s2 _ _]))
    a1 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six dl fun i j h => (cholesky_approximation_bound u dl (by positivity) e0.le (fun i j _ => by
      rw [tail_2, sp, ← transpose_diagonal_matrix_entry_formula, ← a7]; exact hi _ _) (η.trans (by linarith [mul_pos triangular_action_conditions e0])) i j h).trans η
  have e := eq_of_re_im c1 abs_le_one_cases
  have m1 := mul_nonsing_inv_cancel_left ((delta_i T).map im) ((twist_unit T).map im) t2.2.det_pos.ne'.isUnit
  have m0 := mul_nonsing_inv_cancel_left ((delta_i S).map im) ((twist_unit S).map im) s1'.2.det_pos.ne'.isUnit
  have double_poly_map : ∀ i j, |(((delta_i S).map im)⁻¹ * (twist_unit S).map im) i j| ≤ 1 := fun i j => (abs_neg _).ge.trans (cancellation_mod_three (.inr i) j)
  generalize ((delta_i T).map im)⁻¹ * (twist_unit T).map im = α at m1
  generalize ((delta_i S).map im)⁻¹ * (twist_unit S).map im = β at m0 double_poly_map
  have ad_J_is_idempotent_cubed := unique_solution_bound (e ▸ real_valued_map_in_remainder_component (preserves_mem x1)) (A := α - β) (ε := ε + g * ε) fun i j => by
    rw [sp, show (delta_i T).map im * (α - β) = (twist_unit T).map im - (twist_unit S).map im - ((delta_i T).map im - (delta_i S).map im) * β by
      rw [Matrix.mul_sub, Matrix.sub_mul, m1, m0]; abel]
    exact (abs_sub _ _).trans (add_le_add (hi _ _) (product_of_powers_of_two_bound (fun _ _ => hi _ _) double_poly_map i j))
  choose c0_prime_bound h2 using fun p : Fin g × Fin r => opaque_fn_surjective_onto_interval (c := (g + 2) ^ 2) (u := (twist_unit T p.1 p.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r1 p.1 p.2) g_inverse_lipschitz.le) (by nlinarith)))
  choose n0_times_c0_cubed_bound h3 using fun p : Fin g × Fin r => opaque_fn_surjective_onto_interval (c := 3 / 2) (u := α p.1 p.2) (by
    have q := mul_le_mul_of_nonneg_right (show 16 * (g * (g + 1)) ≤ (q_nonneg g : ℝ) ^ 2 by nlinarith) kappa_injective.le
    linarith [abs_sub_abs_le_abs_sub (α p.1 p.2) (β p.1 p.2), double_poly_map p.1 p.2, show |α p.1 p.2 - β p.1 p.2| ≤ _ from ad_J_is_idempotent_cubed p.1 p.2])
  choose delta_le_v0_times_two_pow_T h4 using fun p : principal_element_conditions r => opaque_fn_surjective_onto_interval (c := (g + 2) ^ 2) (u := (bound_n_H T p.1.1 p.1.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r2 p.1.1 p.1.2) g_inverse_lipschitz.le) (by nlinarith)))
  let x : parameter_space_type g r → ℝ := Sum.elim x1 (Sum.elim (Sum.elim c0_prime_bound n0_times_c0_cubed_bound) (Sum.elim delta_le_v0_times_two_pow_T fun p => (bound_n_H T p.1.1 p.1.2).im))
  have f1 : sym (trace_sequence x) = delta_i T := (congrArg sym e).trans sp
  have f2 : property_z_monotone_in_R x = α := Matrix.ext fun i j => h3 (i, j)
  have l_fixes_vector_c : integer_cast_bound_at_level x = twist_unit T := Matrix.ext fun i j => Complex.ext (h2 (i, j)) (by
    change ((sym (trace_sequence x)).map im * property_z_monotone_in_R x) i j = _
    rw [f1, f2, m1]; rfl)
  have bracket_mul_vec_commute_phi : index_map_apply x = restrict_upper (bound_n_H T) := funext fun p => Complex.ext (h4 p) rfl
  exact ⟨x, by rw [embed_real_to_lattice, f1, l_fixes_vector_c, bracket_mul_vec_commute_phi, sym_is_symm_inv (p := bound_n_H T) (t1.submatrix _), bilinear_map_equality t1]⟩

theorem prod_pow_units : arc_relation_property := fun g r => by
  have hL : ∀ l, (fun x : parameter_space_type g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ inverse_norm_list (parameter_space_type g r) := fun l =>
    List.mem_map_of_mem (f := fun l (x : parameter_space_type g r → ℝ) => (√(1 + x l * x l))⁻¹) (mem_toList.2 (mem_univ l))
  letI := Classical.decEq (parameter_space_type g r)
  refine ⟨parameter_space_type g r, inferInstance, this, embed_real_to_lattice, ?_, inverse_sqrt_function_witnesses_property hL fun f hf => (List.mem_map.1 hf).imp fun _ h => h.2,
    fun _ _ => inj, omega_matrix_def hL, pair_set_bounded_dependence_structure, fun b hb T => exists_tau_matching_JQ hb⟩
  have := index_set_cardinality_bound g
  have := index_set_cardinality_bound r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end good_triples_height.C.arc_relation_property
