import Proofs.good_triples_height
import Proofs.matrix_poly_degree
import Proofs.lie_lattice_entry_bounds

set_option autoImplicit false
noncomputable section
namespace good_triples_height.ideal_saturation_main_theorems
open Matrix Complex MvPolynomial Filter Topology
open matrix_quadratic_form_bounds theta_series_lie_algebra matrix_quadratic_form_bounds.gaussian_sum_period_domain.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev W (g r : ℕ) := matrix_over g ℝ × is_product_function g r ℝ × neighborhood_structure r ℝ
def projection_pair_data (w : W g r) (T : triplet_structure (g + r)) : Prop := T ∈ extended_siegel_domain g r ∧ commuting_pair_with_t w.1 (delta_i T) ∧ abs_ev T = w.2.1 ∧ at_5 T = real_cast_bound_at_level w.2.2
abbrev pure_shimura_bounds_composite_structure (G : ℕ) := Unit ⊕ grid_pair G
def of_entries {G : ℕ} (x : pure_shimura_bounds_composite_structure G → ℂ) : triplet_structure G := of fun i j => x (.inr (i, j))
def bezout_coprime_data (w u : W g r) (d : ℂ) (T : triplet_structure (g + r)) : Prop :=
  (tau_matrix 0 + -(delta_i T * fromCols (0 : triplet_structure g) (1 : triplet_structure g))) * (real_cast_bound_at_level w.1 + d • real_cast_bound_at_level u.1) * (extract_row_from_torus 0 + fromRows (1 : triplet_structure g) (0 : triplet_structure g) * delta_i T) = (0 : triplet_structure g) ∧ Tᵀ = T ∧
    twist_unit T = (tau_matrix 0 + -(delta_i T * fromCols (0 : triplet_structure g) (1 : triplet_structure g))) * (real_cast_bound_at_level w.2.1 + d • real_cast_bound_at_level u.2.1) ∧
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + (2 : ℂ)⁻¹ • ((real_cast_bound_at_level w.2.1.toRows₂ + d • real_cast_bound_at_level u.2.1.toRows₂)ᵀ * twist_unit T +
      (twist_unit T)ᵀ * (real_cast_bound_at_level w.2.1.toRows₂ + d • real_cast_bound_at_level u.2.1.toRows₂)) = real_cast_bound_at_level w.2.2 + d • real_cast_bound_at_level u.2.2

theorem solution_exists_dim3 (w u : W g r) : involutive_structure 3 {x | bezout_coprime_data w u (x (.inl ())) (of_entries x)} := by
  have a : matrix_entries_are_polynomials_of_degree_le 1 fun x => delta_i (of_entries (G := g + r) x) := matrix_entries_are_polynomials_of_degree_le.projection_2 _
  have b : matrix_entries_are_polynomials_of_degree_le 1 fun x => twist_unit (of_entries (G := g + r) x) := matrix_entries_are_polynomials_of_degree_le.projection_2 _
  have c : matrix_entries_are_polynomials_of_degree_le 1 fun x => of_entries (G := g + r) x := matrix_entries_are_polynomials_of_degree_le.projection_2 _
  have e : matrix_entries_are_polynomials_of_degree_le 1 fun x => (of_entries (G := g + r) x).submatrix (Fin.natAdd g) (Fin.natAdd g) := matrix_entries_are_polynomials_of_degree_le.projection_2 _
  have l := (matrix_entries_are_polynomials_of_degree_le.const (tau_matrix 0)).add (a.mul (matrix_entries_are_polynomials_of_degree_le.const (k := 0) (fromCols (0 : triplet_structure g) (1 : triplet_structure g)))).neg_2
  exact (((l.mul (matrix_entries_are_polynomials_of_degree_le.linear_combination_of_evaluations _ _ _)).mul ((matrix_entries_are_polynomials_of_degree_le.const _).add ((matrix_entries_are_polynomials_of_degree_le.const (k := 0) _).mul a))).predicate_monotone_in_radius_v2 (matrix_entries_are_polynomials_of_degree_le.const _)).tower_le_prod
    ((c.transpose_2.mono.predicate_monotone_in_radius_v2 c.mono).tower_le_prod ((b.mono.predicate_monotone_in_radius_v2 (l.mul (matrix_entries_are_polynomials_of_degree_le.linear_combination_of_evaluations _ _ _)).mono).tower_le_prod ((e.mono.add
      ((((matrix_entries_are_polynomials_of_degree_le.linear_combination_of_evaluations _ _ _).transpose_2.mul b).add (b.transpose_2.mul (matrix_entries_are_polynomials_of_degree_le.linear_combination_of_evaluations _ _ _))).smul _).mono).predicate_monotone_in_radius_v2 (matrix_entries_are_polynomials_of_degree_le.linear_combination_of_evaluations _ _ _).mono)))

theorem lt_def_zero_iff (h1 : inverse_sq_list) (m_divisible_by_three : orbit_decomposition_axioms) (w u : W g r) (s : ℝ) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    bezout_coprime_data w u s T ↔ projection_pair_data (w + s • u) T := by
  have e : ∀ {m n : Type} (A B : Matrix m n ℝ), real_cast_bound_at_level A + (s : ℂ) • real_cast_bound_at_level B = real_cast_bound_at_level (A + s • B) := fun A B => by
    ext; simp [real_cast_bound_at_level]
  have one_le_I_one : tau_matrix 0 + -(delta_i T * fromCols (0 : triplet_structure g) (1 : triplet_structure g)) = tau_matrix (delta_i T) := by rw [mul_fromCols]; ext i (j | j) <;> simp [tau_matrix]
  have one_le_two_pow_nat : extract_row_from_torus 0 + fromRows (1 : triplet_structure g) (0 : triplet_structure g) * delta_i T = extract_row_from_torus (delta_i T) := by rw [fromRows_mul]; ext (i | i) j <;> simp [extract_row_from_torus]
  have z : ∀ (τ : triplet_structure g) (v : is_product_function g r ℝ) S, twist_unit (scaled_y0 τ v S) = tau_matrix τ * real_cast_bound_at_level v := fun τ v S => by ext; simp [twist_unit, scaled_y0]
  have k : ∀ v, twist_unit T = tau_matrix (delta_i T) * real_cast_bound_at_level v ↔ abs_ev T = v := fun v => ⟨fun h => by
    obtain ⟨-, a, b, -⟩ := (m_divisible_by_three g r).2.1 (delta_i T) hT.2 v 0 isSymm_zero
    rw [← b, abs_ev, abs_ev, a, z, h], fun h => by rw [← h, ← z _ _ (at_5 T), ((m_divisible_by_three g r).1 T hT).1]⟩
  rw [bezout_coprime_data, one_le_I_one, one_le_two_pow_nat, e, e, e, e, k]
  refine ⟨fun h => ⟨hT, (membership_iff_equation h1 hT.2).2 h.1, h.2.2.1, ?_⟩, fun h => ⟨(membership_iff_equation h1 hT.2).1 h.2.1, hT.1, h.2.2.1, ?_⟩⟩
  · rw [at_5, h.2.2.1]; exact h.2.2.2
  · have := h.2.2.2
    rwa [at_5, h.2.2.1] at this

theorem bracket_is_symmetric (p q : is_product_function g r ℝ) : (make_tuple p q).IsSymm := by
  simp only [make_tuple, IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel
theorem wt_one_eq_degree (h1 : inverse_sq_list) {τ : triplet_structure g} (h : τ ∈ symm_implies g) {a c : ℝ} (q : ∀ i k, |neg_j_times_tau τ i k| ≤ a) (c0 : 0 < c) (ha : a ≤ c)
    (hc : Fintype.card (fin_g_coproduct g) * a ≤ c) : p_adic_condition c⁻¹ (neg_j_times_tau τ) fun _ => 1 := by
  refine ⟨isHermitian_iff_isSymm.1 ((h1 g).1 τ h).2.2.1.1, fun _ => one_pos,
    fun i k => inv_mul_le_one_of_le₀ ((q i k).trans ha) c0.le, fun m => ?_⟩
  have := (tau_matrix_satisfies_shift h1 h (fun i k => jacobian_mul_eq τ ▸ (j_filtration_decreasing q i k).1) c0 hc).2.dotProduct_mulVec_nonneg m
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, sub_nonneg] at this
  simp only [one_mul, sq]
  exact this
theorem surj_mulvec_preserves_pairing (h2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) (hs : (neg_j_times_tau (multiplicative_action_instance γ.1 τ)).IsSymm) :
    neg_j_times_tau τ * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1 = (neg_j_times_tau (multiplicative_action_instance γ.1 τ) * int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ := by
  have inv_gamma_mul_eq_one : (int_matrix_to_real_matrix_quadratic_form_bounds γ.1)ᵀ * J (Fin g) ℝ * int_matrix_to_real_matrix_quadratic_form_bounds γ.1 = J (Fin g) ℝ := by
    have := congrArg int_matrix_to_real_matrix_quadratic_form_bounds (SymplecticGroup.mem_iff'.1 γ.2)
    rw [determinant_mul_lie_lattice_entry_bounds, determinant_mul_lie_lattice_entry_bounds, ← toR_jacobian_eq (J _ _), intEmbed_symplectic_form, toR_map_jordan_block] at this
    exact this
  rw [transpose_mul, hs.eq, neg_j_times_tau, neg_j_times_tau, equivariance_of_embedding h2 γ h]
  linear_combination (norm := noncomm_ring) inv_gamma_mul_eq_one * cast_to_complex τ * int_matrix_to_real_matrix_quadratic_form_bounds γ⁻¹.1
theorem j_bounded_by_one : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := fun i k => by
  simpa only [mul_one] using (j_filtration_decreasing (A := 1) (a := 1) (fun i k => by rw [one_apply]; split_ifs <;> simp) i k).1

variable (f : gaussian_sum_period_domain.Frame) (choice_q_H_pi_bound : symplectic_embedding_axioms) (m_divisible_by_three : orbit_decomposition_axioms)
include f m_divisible_by_three

theorem action_preserves_structure {γ : multiplicative_submultiplicative (g + r)} {γ₀ : multiplicative_submultiplicative g} {b c} (hc : c.IsSymm) (e : omega_is_good γ.1 = six_zero_instance (omega_is_good γ₀.1) b c) {T : triplet_structure (g + r)}
    (hT : T ∈ extended_siegel_domain g r) : multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r ∧ delta_i (multiplicative_action_instance γ.1 T) = multiplicative_action_instance γ₀.1 (delta_i T) ∧
      abs_ev (multiplicative_action_instance γ.1 T) = int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T + map_to_real_x b ∧
      at_5 (multiplicative_action_instance γ.1 T) = at_5 T + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T)) := by
  obtain ⟨a1, a2, -⟩ := (m_divisible_by_three g r).1 T hT
  have s := ((f.hL2 g).2.1 γ₀).1
  have := ((m_divisible_by_three g r).2.1 _ hT.2 (abs_ev T) _ a2).2.2.2.2 _ s b c hc
  rw [show T.submatrix _ _ = delta_i T from rfl, a1, ← e, ← (f.hL2 _).1, ← (f.hL2 _).1, toR_jacobian_eq] at this
  rw [this]
  refine ((m_divisible_by_three g r).2.1 _ ((f.hL2 g).1 _ _ ▸ (((f.hL2 g).2.2.2 _ s).2 _ hT.2).1) _ _ (a2.add (IsSymm.map
    ((hc.map _).add (IsSymm.smul ?_ _)) _))).imp_right (And.imp_right (And.imp_right And.left))
  exact bracket_is_symmetric _ _

include choice_q_H_pi_bound
omit f m_divisible_by_three in
theorem decomposition_implies_symmetry {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) {γ₀ b c} (e : omega_is_good γ.1 = six_zero_instance γ₀ b c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', s, e'⟩ := (((choice_q_H_pi_bound g r).1 ℚ).1 _).1 ((choice_q_H_pi_bound g r).2.2.1 γ h).1
  have k := (reindex _ _).injective (e.symm.trans e')
  rw [fromBlocks_inj, fromBlocks_inj] at k
  obtain rfl := (fromCols_inj k.2.1).2
  rwa [sub_left_injective k.2.2.2.2.1]

theorem move {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) (w u : W g r) : ∃ w' u' : W g r, ∀ s : ℝ, ∀ T ∈ extended_siegel_domain g r,
    projection_pair_data (w' + s • u') (multiplicative_action_instance γ.1 T) ↔ projection_pair_data (w + s • u) T := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (choice_q_H_pi_bound g r).2.2.1 γ h
  have hc := decomposition_implies_symmetry choice_q_H_pi_bound h e
  generalize b.map (Int.cast : ℤ → ℚ) = b, (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c at e hc
  refine ⟨(int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * w.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ₀⁻¹.1, int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * w.2.1 + map_to_real_x b, w.2.2 + (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b)
    (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * w.2.1))), (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * u.1 * int_matrix_to_real_matrix_quadratic_form_bounds γ₀⁻¹.1, int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * u.2.1, u.2.2 + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b)
    (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * u.2.1)), fun s T hT => ?_⟩
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := action_preserves_structure f m_divisible_by_three hc e hT
  have i_two_ge_one := inverse_representative_determinant_product γ₀
  have ackermann_bound_by_A : cast_to_complex (delta_i (multiplicative_action_instance γ.1 T)) = _ := a2 ▸ equivariance_of_embedding f.hL2 γ₀ hT.2
  generalize int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 = A, int_matrix_to_real_matrix_quadratic_form_bounds γ₀⁻¹.1 = A' at *
  have e1 : abs_ev (multiplicative_action_instance γ.1 T) = A * w.2.1 + map_to_real_x b + s • (A * u.2.1) ↔ abs_ev T = w.2.1 + s • u.2.1 := by
    rw [a3, add_right_comm, add_left_inj, ← Matrix.mul_smul, ← Matrix.mul_add]
    exact ⟨fun h => by simpa [← Matrix.mul_assoc, i_two_ge_one] using congrArg (A' * ·) h, congrArg _⟩
  refine and_congr (iff_of_true a1 hT) (and_congr (and_congr (iff_of_true a1.2 hT.2) ?_)
    ((and_congr_left' e1).trans (and_congr_right fun h => ?_)))
  · show _ * (_ + s • _) = (_ + s • _) * _ ↔ cast_to_complex (delta_i T) * (_ + s • _) = (_ + s • _) * cast_to_complex (delta_i T)
    rw [ackermann_bound_by_A, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
    generalize w.1 + s • u.1 = t
    change A * cast_to_complex (delta_i T) * A' * _ = _ * (A * cast_to_complex (delta_i T) * A') ↔ _
    have k : ∀ x y, A * x * A' * (A * y * A') = A * (x * y) * A' := fun x y => by
      linear_combination (norm := noncomm_ring) A * x * i_two_ge_one * y * A'
    rw [k, k, (IsUnit.of_mul_eq_one _ i_two_ge_one).mul_left_inj, (IsUnit.of_mul_eq_one_right _ i_two_ge_one).mul_right_inj]
  · rw [a_le_t_minus_invR_times_J_with_Q, h, ← add_left_inj (real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) (A * (w.2.1 + s • u.2.1)))) (b := at_5 T)]
    refine Eq.congr_right ?_
    ext
    simp [real_cast_bound_at_level, make_tuple, Matrix.mul_add, Matrix.add_mul]
    ring

theorem diophantine_union {M R : ℕ} (G : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M R) (hr : r ≤ R) : ∃ Γ : Finset (multiplicative_submultiplicative (g + r)), Γ.card ≤ approximation_growth_bounds.E 12 R ∧
    ∀ T ∈ extended_siegel_domain g r, (neg_j_times_tau (delta_i T)).trace ≤ R → (∀ i j, |abs_ev T i j| ≤ R) → (∀ i j, |(at_5 T i j).re| ≤ R) →
      ∃ γ ∈ Γ, fixes_low_vectors γ ∧ is_bounded_matrix (multiplicative_action_instance γ.1 T) := by
  obtain ⟨hR, hκ⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, -, -, e_map_i_idempotent, c0, hcR, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  obtain ⟨c', h_beta_le_iterate, c1, existence_bound_nat_param⟩ := transform_inverse_bound_unconditional g c c0 R hR hκ hcR
  have p2 : (0 : ℝ) < approximation_growth_bounds.E 2 R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 2))
  obtain ⟨C, beta_plus_one_le_iter, iterated_ack_right_bound⟩ := matrix_entry_bound_pair (κ := fin_g_coproduct g) f.det_diophantine (inv_pos.2 p2) (hR.E 2) (approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum hR (by
    simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))) (inv_inv _).le
  rw [approximation_growth_bounds.E_add_cancel] at beta_plus_one_le_iter
  obtain ⟨Γ, S1, extended_structure_polynomial_ring_hom_triangulation⟩ := floor_log_theta_inverse_over_f (approximation_growth_bounds.E 10 R) (fun (d : fin_g_coproduct g × fin_g_coproduct g ⊕ fin_g_coproduct g × Fin r ⊕ Fin r × Fin r → ℤ) (γ : multiplicative_submultiplicative (g + r)) =>
    omega_is_good γ.1 = six_zero_instance (omega_is_good (of fun i j => d (.inl (i, j)))) ((of fun i j => d (.inr (.inl (i, j)))).map Int.cast)
      ((2 : ℚ)⁻¹ • (of fun i j => d (.inr (.inr (i, j)))).map Int.cast))
    fun d p q a b => Subtype.ext (intEmbed_injective (a.trans b.symm))
  have io := approximation_growth_bounds.card_sigma_le_bound hR hκ
  have pair_relation_def := approximation_growth_bounds.E_geq_R_monotone_lower_bound 0 R
  refine ⟨Γ, S1.trans (approximation_growth_bounds.approximate_function (k := 11) hR (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := approximation_growth_bounds.le_R_implies_le_E 11 hκ; have := approximation_growth_bounds.le_R_implies_le_E 11 hr; have := approximation_growth_bounds.up (k := 11) (le_refl (approximation_growth_bounds.E 10 R)); repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)), fun T hT t1 t2 sum_bounded_by_next_growth => ?_⟩
  obtain ⟨γ, hγ, j⟩ : ∃ γ, fixes_low_vectors γ ∧ is_bounded_matrix (multiplicative_action_instance γ.1 T) := by
    obtain ⟨γ₀, j⟩ := G.red.1 _ hT.2
    obtain ⟨γ, hγ, c, e, hc⟩ := (choice_q_H_pi_bound g r).2.2.2 γ₀ (-(int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T).map Int.floor) ((at_5 T).map re + (2 : ℝ)⁻¹ • make_tuple
      (map_to_real_x ((-(int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T).map Int.floor).map Int.cast)) (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T)) ((((m_divisible_by_three g r).1 T hT).2.1.map _).add
      ((bracket_is_symmetric _ _).smul _))
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := action_preserves_structure f m_divisible_by_three (decomposition_implies_symmetry choice_q_H_pi_bound hγ e) e hT
    refine ⟨γ, hγ, a1, a2 ▸ j, fun i k => ?_, fun i k => le_trans (le_of_eq ?_) ((hc i k).trans (by norm_num))⟩
    · rw [a3]
      generalize int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T = X
      show |X i k + (((-⌊X i k⌋ : ℤ) : ℚ) : ℝ)| ≤ 1
      push_cast
      exact abs_le.2 ⟨by linarith [Int.floor_le (X i k)], by linarith [Int.lt_floor_add_one (X i k)]⟩
    · rw [a_le_t_minus_invR_times_J_with_Q]
      exact congrArg abs ((add_assoc (at_5 T i k).re (c i k) _).symm.trans (add_right_comm _ _ _))
  obtain ⟨-, γ₀, b, x, -, e⟩ := (choice_q_H_pi_bound g r).2.2.1 γ hγ
  obtain ⟨-, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := action_preserves_structure f m_divisible_by_three (decomposition_implies_symmetry choice_q_H_pi_bound hγ e) e hT
  obtain ⟨-, -, q, -⟩ := (f.complexification_tensor_lift_2 g).1 (delta_i T) hT.2
  have q_bracket_bound := fun i k => (trace_bound_entries q.posSemidef i k).trans t1
  have gamma_existence_2 : hermite_reduction_conditions c (multiplicative_action_instance γ₀.1 (delta_i T)) := e_map_i_idempotent ▸ G.red.2.1 _ (a2 ▸ j.2.1)
  have bound_iterated : ∀ i k, |int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 i k| ≤ approximation_growth_bounds.E 8 R := fun i k => (iterated_ack_right_bound (neg_j_times_tau (delta_i T)) _ (fun _ => 1) _ γ₀.1 γ₀⁻¹.1
    (2 * Fintype.card (fin_g_coproduct g) + 1) (wt_one_eq_degree f.complexification_tensor_lift_2 hT.2 q_bracket_bound p2 (approximation_growth_bounds.le_R_implies_le_E_real 2 le_rfl) (approximation_growth_bounds.ninety_nine_le_E_succ (k := 1) hR (by
      have := approximation_growth_bounds.up (k := 1) pair_relation_def; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)))
    ((f.det_diophantine _ Unit _ _ _ c1 (existence_bound_nat_param _ gamma_existence_2).1).1 _ (inv_pos.2 p2) (inv_le_of_inv_le₀ c1 h_beta_le_iterate)) (by positivity)
    (surj_mulvec_preserves_pairing f.hL2 γ₀ hT.2 (existence_bound_nat_param _ gamma_existence_2).1.1) (by rw [inverse_representative_determinant_product, trace_one]; linarith) i k).trans
    (approximation_growth_bounds.approx_mul_leq_E_succ (k := 7) hR (approximation_growth_bounds.le_E_up_real beta_plus_one_le_iter) (by positivity) (by have := approximation_growth_bounds.up (k := 7) io; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  have k_leq_R_bound := product_of_powers_of_two_bound bound_iterated t2
  have h_refl_x := le_refl (approximation_growth_bounds.E 8 R)
  have card_le_two_pow_T : ∀ i k, |map_to_real_x (b.map Int.cast) i k| ≤ approximation_growth_bounds.E 9 R := fun i k => by
    rw [← sub_eq_of_eq_add' a3]
    exact ((abs_sub _ _).trans (add_le_add (j.2.2.1 i k) (k_leq_R_bound i k))).trans (approximation_growth_bounds.ninety_nine_le_E_succ (k := 8) hR (by have := approximation_growth_bounds.up (k := 8) io; have := approximation_growth_bounds.up (k := 8) pair_relation_def; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound))
  have j_invariant_shifted_product := j_bounded_by_one (g := g)
  refine ⟨γ, extended_structure_polynomial_ring_hom_triangulation (Sum.elim (fun p => γ₀.1 p.1 p.2) (Sum.elim (fun p => b p.1 p.2) fun p => x p.1 p.2)) γ ?_ e, hγ, j⟩
  rintro (p | p | ⟨i, k⟩)
  · exact approximation_growth_bounds.le_E_up_real (bound_iterated p.1 p.2)
  · exact approximation_growth_bounds.le_E_up_real ((congrArg abs (Rat.cast_intCast (b p.1 p.2))).ge.trans (card_le_two_pow_T p.1 p.2))
  have block_matrix_assembly := (abs_sub _ _).trans (add_le_add (product_of_powers_of_two_bound (product_of_powers_of_two_bound (A := (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T)ᵀ) (fun i k => k_leq_R_bound k i) j_invariant_shifted_product) card_le_two_pow_T i k)
    (product_of_powers_of_two_bound (product_of_powers_of_two_bound (A := (map_to_real_x (b.map Int.cast))ᵀ) (fun i k => card_le_two_pow_T k i) j_invariant_shifted_product) k_leq_R_bound i k))
  have le_two_pow_T : (x i k : ℝ) = 2 * (at_5 (multiplicative_action_instance γ.1 T) i k).re - 2 * (at_5 T i k).re - make_tuple (map_to_real_x (b.map Int.cast)) (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T) i k := by
    rw [a_le_t_minus_invR_times_J_with_Q]
    generalize make_tuple (map_to_real_x (b.map Int.cast)) (int_matrix_to_real_matrix_quadratic_form_bounds γ₀.1 * abs_ev T) = y
    show _ = 2 * ((at_5 T i k).re + ((((2 : ℚ)⁻¹ * (x i k : ℚ) : ℚ) : ℝ) + 2⁻¹ * y i k)) - _ - _
    push_cast
    ring
  refine (congrArg abs le_two_pow_T).trans_le (((abs_sub _ _).trans (add_le_add (b := 2 + 2 * (R : ℝ)) ?_ block_matrix_assembly)).trans
    (approximation_growth_bounds.ninety_nine_le_E_succ (k := 9) hR (by have := le_refl (approximation_growth_bounds.E 9 R); have := approximation_growth_bounds.up (k := 9) io; have := approximation_growth_bounds.up (k := 9) pair_relation_def; have := approximation_growth_bounds.up (k := 9) h_refl_x; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)))
  have := abs_le.1 (j.2.2.2 i k)
  have := abs_le.1 (sum_bounded_by_next_growth i k)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end good_triples_height.ideal_saturation_main_theorems
