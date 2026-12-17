import Proofs.power_expansion_identities
import Proofs.char_two_valuation_identities

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

theorem algebraic_identity_elimination {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ w3, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * w3) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := good_tuple_structure_truncated_gauge_approximation.a_pow8_expansion (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := good_tuple_structure_truncated_gauge_approximation.c_pow8_expansion (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem valuation_structure_valuation_derivation_core.linear_combination_nonvanishing {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨valuation_structure_valuation_derivation_core.H.case_analysis_map (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((valuation_structure_valuation_derivation_core.H.case_analysis_map h.1).add (valuation_structure_valuation_derivation_core.H.twentieth_root_of_J.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨g23_has_valuation_one, product_le_exponential⟩ := valuation_structure_valuation_derivation_core.zero' ht h.1 h1 (by c2 G.two, e)
    exact List.forall_mem_cons.2 ⟨g23_has_valuation_one, h3 product_le_exponential⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t
theorem element_in_image_of_embedding.le_of_log_le_log {c f g : unit_ball_subring_valuation_derivation_core K t} (h : element_in_image_of_embedding c) (h0 : c ≠ 0) (a : cross_pair_norm (c * f) ≤ cross_pair_norm (c * g)) : cross_pair_norm f ≤ cross_pair_norm g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem element_in_image_of_embedding.tower_G_monotone_up {c f g : unit_ball_subring_valuation_derivation_core K t} (h : element_in_image_of_embedding c) (a : cross_pair_norm f ≤ cross_pair_norm g) : cross_pair_norm (c * f) ≤ cross_pair_norm (c * g) := by
  rw [h.valuation_mul_nonneg, h.valuation_mul_nonneg]; exact mul_le_mul_of_nonneg_left a (norm_nonneg_valuation_derivation_core _)
theorem element_in_image_of_embedding.constant_color_count {c : unit_ball_subring_valuation_derivation_core K t} (h : element_in_image_of_embedding c) (h1 : cross_pair_norm c = 1) (g : unit_ball_subring_valuation_derivation_core K t) : cross_pair_norm (c * g) = cross_pair_norm g := by rw [h.valuation_mul_nonneg, h1, one_mul]
theorem descent_data_structure_valuation_derivation_core_2.valuation_component_zero_or_eight (C : descent_data_structure_valuation_derivation_core_2 K t) {μ a b ρ secondary_classification_result c0 four_element_fin_vector choice_dimension_positive value_preservation x1 total_scale xz : unit_ball_subring_valuation_derivation_core K t} (h_homogeneous_dynamics : element_in_image_of_embedding μ) (mu_is_nonzero : μ ≠ 0) (hμ : cross_pair_norm μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b) (ha : cross_pair_norm (a - (1 + T)) < 1) (hb : cross_pair_norm (b - (1 + T)) < 1)
    (z_sub_x_ne_zero : element_in_image_of_embedding secondary_classification_result) (h0 : element_in_image_of_embedding c0) (h4 : element_in_image_of_embedding four_element_fin_vector) (h5 : element_in_image_of_embedding choice_dimension_positive) (reduction_coordinate_height_dichotomy : element_in_image_of_embedding value_preservation) (h1 : element_in_image_of_embedding x1) (h2 : element_in_image_of_embedding total_scale) (h3 : element_in_image_of_embedding xz)
    (h : cross_pair_norm (secondary_classification_result * T ^ 8 + c0 + four_element_fin_vector * T ^ 4 + choice_dimension_positive * (C.x * T ^ 5) + value_preservation * (C.z * T ^ 6) + x1 * (C.x * T) +
      total_scale * (C.z * T ^ 2) + xz * (C.x * C.z * T ^ 3)) ≤ cross_pair_norm (μ * ρ)) :
    cross_pair_norm secondary_classification_result ≤ cross_pair_norm ρ ∧ cross_pair_norm c0 ≤ cross_pair_norm ρ ∧ cross_pair_norm choice_dimension_positive ≤ cross_pair_norm ρ ∧ cross_pair_norm total_scale ≤ cross_pair_norm ρ ∧ cross_pair_norm xz ≤ cross_pair_norm ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7]
  have key := fun i => (valuation_lower_bound_independent R ![T ^ 8, 1, T ^ 4, C.z * T ^ 6, C.z * T ^ 2, (b - a * T) * T ^ 5, (b - a * T) * T,
    (a * T + b + μ * a * b) * T ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ (T ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ (T ^ 4) + y 3 * R.ρ _ (C.z * T ^ 6) +
        y 4 * R.ρ _ (C.z * T ^ 2) + y 5 * R.ρ _ ((b - a * T) * T ^ 5) + y 6 * R.ρ _ ((b - a * T) * T) +
        y 7 * R.ρ _ ((a * T + b + μ * a * b) * T ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have g23_has_valuation_one := (valuation_structure_valuation_derivation_core.linear_combination_nonvanishing (R.theta_diff_in_valuation_subring R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        c2 (R.G R.root).two, e')
      simp only [List.forall_mem_cons] at g23_has_valuation_one
      obtain ⟨g23_has_valuation_one, poly_struct_invariance, complex_expression_le_bound, p_adic_quotient_comp, product_le_exponential, -, card_le_two_pow_threshold, bound_le_two_pow_threshold, index_three, -⟩ := g23_has_valuation_one
      exact all index_three g23_has_valuation_one product_le_exponential card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance (by rwa [poly_struct_invariance, zero_add] at p_adic_quotient_comp))
    ![secondary_classification_result, c0, four_element_fin_vector + xz, value_preservation + choice_dimension_positive, total_scale + x1, μ * choice_dimension_positive, μ * x1, μ * xz]
    (all z_sub_x_ne_zero h0 (h4.add h3) (reduction_coordinate_height_dichotomy.add h5) (h2.add h1) (h_homogeneous_dynamics.mul h5) (h_homogeneous_dynamics.mul h1) (h_homogeneous_dynamics.mul h3)) i).trans
    ((congrArg cross_pair_norm (by
      rw [Fin.sum_univ_eight]
      show secondary_classification_result * T ^ 8 + c0 * 1 + (four_element_fin_vector + xz) * T ^ 4 + (value_preservation + choice_dimension_positive) * (C.z * T ^ 6) + (total_scale + x1) * (C.z * T ^ 2) +
        μ * choice_dimension_positive * ((b - a * T) * T ^ 5) + μ * x1 * ((b - a * T) * T) + μ * xz * ((a * T + b + μ * a * b) * T ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have scaled_product_le_c_m_sq_c_le_one : cross_pair_norm (total_scale + x1) ≤ cross_pair_norm (μ * ρ) := key 4
  exact ⟨(key 0).trans (valuation_mul_le_right_valuation_derivation_core _ _), (key 1).trans (valuation_mul_le_right_valuation_derivation_core _ _), h_homogeneous_dynamics.le_of_log_le_log mu_is_nonzero (key 5),
    (congrArg cross_pair_norm (by ring)).trans_le (valuation_sub_le_max_valuation_derivation_core (scaled_product_le_c_m_sq_c_le_one.trans (valuation_mul_le_right_valuation_derivation_core _ _)) (h_homogeneous_dynamics.le_of_log_le_log mu_is_nonzero (key 6))), h_homogeneous_dynamics.le_of_log_le_log mu_is_nonzero (key 7)⟩
theorem root_of_unity_valuation_one_valuation_derivation_core {c : unit_ball_subring_valuation_derivation_core K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : cross_pair_norm c = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg_valuation_derivation_core c) hn).1 (by rw [← norm_pow_valuation_derivation_core, h, norm_of_one])
theorem descent_data_structure_valuation_derivation_core_2.approximate_square_root (C : descent_data_structure_valuation_derivation_core_2 K t) {u c r : unit_ball_subring_valuation_derivation_core K t} (curry_pair : element_in_image_of_embedding u) (cc : element_in_image_of_embedding c) (h1 : cross_pair_norm c = 1)
    (h : cross_pair_norm (u ^ 2 - c ^ 2) ≤ cross_pair_norm (2 * r)) : ∃ d, element_in_image_of_embedding d ∧ d ^ 2 = c ^ 2 ∧ cross_pair_norm (u - d) ≤ cross_pair_norm r := by
  have key : ∀ d, element_in_image_of_embedding d → d ^ 2 = c ^ 2 → cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) ≤ cross_pair_norm (u + d) → cross_pair_norm (u - d) ≤ cross_pair_norm r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (curry_pair.add cd).valuation_mul_nonneg, (element_in_image_of_embedding.unit_of_nat 2).valuation_mul_nonneg] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (norm_nonneg_valuation_derivation_core _)).trans h) (norm_pos_of_ne_zero_valuation_derivation_core C.two_nonzero)
  rcases le_or_gt (cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t)) (cross_pair_norm (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.val_le_neg, neg_sq c, key _ cc.val_le_neg (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := valuation_sub_lt_max b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.constant_color_count h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem descent_data_structure_valuation_derivation_core_2.zeta (C : descent_data_structure_valuation_derivation_core_2 K t) {w k : unit_ball_subring_valuation_derivation_core K t} (h2 : w ^ 8 = 2) (pair_eliminate : element_in_image_of_embedding k) (h : cross_pair_norm (k ^ 4 + 1) ≤ cross_pair_norm (w ^ 27)) :
    ∃ z, element_in_image_of_embedding z ∧ z ^ 8 = -1 ∧ cross_pair_norm (k ^ 2 - z ^ 4) ≤ cross_pair_norm (w ^ 19) ∧ cross_pair_norm (k - z ^ 2) ≤ cross_pair_norm (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (element_in_image_of_embedding.one_2.val_le_neg : element_in_image_of_embedding (-1 : unit_ball_subring_valuation_derivation_core K t)).H_sq_root two_pos
  obtain ⟨i', ci', e1, g23_has_valuation_one⟩ := C.approximate_square_root (r := w ^ 19) (pair_eliminate.pow 2) ci (root_of_unity_valuation_one_valuation_derivation_core four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg cross_pair_norm (by linear_combination -hi)).trans_le h).trans_eq (congrArg cross_pair_norm (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, rfl⟩ := ci'.H_sq_root two_pos
  rw [hi] at e1
  obtain ⟨j', gamma_symplectic_properties, e2, product_le_exponential⟩ := C.approximate_square_root (r := w ^ 11) pair_eliminate multilinear_expansion_multilinear_expansion_and_weighted_bounds_2
    (root_of_unity_valuation_one_valuation_derivation_core (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (g23_has_valuation_one.trans_eq (congrArg cross_pair_norm (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, char_zero_extension, rfl⟩ := gamma_symplectic_properties.H_sq_root two_pos
  exact ⟨z, char_zero_extension, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg cross_pair_norm (by linear_combination -e2)).trans_le g23_has_valuation_one, product_le_exponential⟩
theorem descent_data_structure_valuation_derivation_core_2.sum_inl_extension (C : descent_data_structure_valuation_derivation_core_2 K t) {μ a b w p q k l r s : unit_ball_subring_valuation_derivation_core K t} (h_homogeneous_dynamics : element_in_image_of_embedding μ) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b)
    (ha : cross_pair_norm (a - (1 + T)) < 1) (hb : cross_pair_norm (b - (1 + T)) < 1) (option_indexed_sequence : element_in_image_of_embedding w) (h2 : w ^ 8 = 2) (h_mu_no_fixed : cross_pair_norm μ = cross_pair_norm w) (cp : element_in_image_of_embedding p)
    (int_to_rat_coe : element_in_image_of_embedding q) (pair_eliminate : element_in_image_of_embedding k) (cl : element_in_image_of_embedding l) (p_is_nonunit : cross_pair_norm p = 1) (squared_wronskian_determinant : cross_pair_norm q = 1)
    (h1 : C.x ^ 2 + k * T ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * T) = w ^ 14 * s) :
    ∃ derivation_pair_in_closure total_scale al e1 e2, element_in_image_of_embedding derivation_pair_in_closure ∧ element_in_image_of_embedding total_scale ∧ element_in_image_of_embedding al ∧ element_in_image_of_embedding e1 ∧ element_in_image_of_embedding e2 ∧ derivation_pair_in_closure ^ 8 = -1 ∧ total_scale ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      cross_pair_norm (al * e1) < cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) ∧ cross_pair_norm (al * e2) < cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) ∧
      cross_pair_norm (C.x ^ 2 + (derivation_pair_in_closure * T) ^ 2 - al * (C.z * total_scale) - e1 * (C.z * total_scale)) < cross_pair_norm (2 * al) ∧
      cross_pair_norm (C.z ^ 2 + total_scale ^ 2 - al * (C.x * (derivation_pair_in_closure * T)) - e2 * (C.x * (derivation_pair_in_closure * T))) < cross_pair_norm (2 * al) := by
  have base_valuation : w ≠ 0 := by rintro rfl; exact C.two_nonzero (by simpa using h2.symm)
  have hw : cross_pair_norm w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← norm_pow_valuation_derivation_core, h2, C.norm_of_two_eq_half]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have variable_in_iterated_poly_has_degree_one : element_in_image_of_embedding X := by rw [hX]; cn
  have discriminant_coeff : element_in_image_of_embedding Y := by rw [hY]; cn
  have sigma_embedding_s_component : element_in_image_of_embedding D := by rw [hD]; cn
  obtain ⟨W₁, W₂, W₃, w3, e⟩ := algebraic_identity_elimination h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : unit_ball_subring_valuation_derivation_core K t} (i j n : ℕ) (y : unit_ball_subring_valuation_derivation_core K t), cross_pair_norm x ≤ cross_pair_norm (w ^ i) → n ≤ j + i → cross_pair_norm (w ^ j * x * y) ≤ cross_pair_norm (w ^ n) :=
    fun i j n y h hn => ((valuation_mul_le_left _ _).trans ((option_indexed_sequence.pow j).tower_G_monotone_up h)).trans (by
      rw [← pow_add, norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core]; exact pow_le_pow_of_le_one (norm_nonneg_valuation_derivation_core _) hw.le hn)
  have z0 : ∀ x : unit_ball_subring_valuation_derivation_core K t, cross_pair_norm x ≤ cross_pair_norm (w ^ 0) := fun x => by rw [pow_zero, norm_of_one]; exact norm_le_one_valuation_derivation_core x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → cross_pair_norm X ≤ cross_pair_norm (w ^ i) → cross_pair_norm Y ≤ cross_pair_norm (w ^ i) →
      cross_pair_norm D ≤ cross_pair_norm (w ^ j) → cross_pair_norm X ≤ cross_pair_norm (w ^ (n + 8)) ∧ cross_pair_norm Y ≤ cross_pair_norm (w ^ (n + 8)) ∧ cross_pair_norm D ≤ cross_pair_norm (w ^ n) ∧
        cross_pair_norm (k ^ 4 + 1) ≤ cross_pair_norm (w ^ (n + 16)) ∧ cross_pair_norm (l ^ 4 + 1) ≤ cross_pair_norm (w ^ (n + 16)) := fun i j n a1 a2 a3 height_of_variable_algebraic_adjoin_dependence right_gap_positive_part_langlands_T_sequence_bounds weighted_j_derivative => by
    obtain ⟨h_bound_le_threshold, index_three, bound_le_two_pow_threshold, product_le_exponential, card_le_two_pow_threshold⟩ := C.valuation_component_zero_or_eight (ρ := w ^ (n + 24)) h_homogeneous_dynamics (ne_zero_of_norm_pos ((norm_pos_of_ne_zero_valuation_derivation_core base_valuation).trans_eq h_mu_no_fixed.symm)) (h_mu_no_fixed.trans_lt hw)
      hz hx ha hb (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) ((congrArg cross_pair_norm e).trans_le (by
        rw [norm_neg_eq_norm_valuation_derivation_core, h_homogeneous_dynamics.valuation_mul_nonneg, h_mu_no_fixed, ← option_indexed_sequence.valuation_mul_nonneg, ← pow_succ']
        exact (congrArg cross_pair_norm (by ring)).trans_le (valuation_add_le_max_valuation_derivation_core_2 (valuation_add_le_max_valuation_derivation_core_2 (valuation_add_le_max_valuation_derivation_core_2 (mono i 26 _ W₁ right_gap_positive_part_langlands_T_sequence_bounds a1) (mono i 26 _ W₂ height_of_variable_algebraic_adjoin_dependence a1))
          (mono j 34 _ W₃ weighted_j_derivative a2)) (mono 0 36 _ 1 (z0 w3) a3))))
    rw [norm_neg_eq_norm_valuation_derivation_core, mul_assoc, cp.constant_color_count p_is_nonunit, int_to_rat_coe.constant_color_count squared_wronskian_determinant, add_comm n, pow_add] at card_le_two_pow_threshold
    replace card_le_two_pow_threshold := (option_indexed_sequence.pow 24).le_of_log_le_log (pow_ne_zero _ base_valuation) card_le_two_pow_threshold
    rw [norm_neg_eq_norm_valuation_derivation_core, int_to_rat_coe.constant_color_count squared_wronskian_determinant, show n + 24 = 14 + (n + 10) by ring, pow_add] at bound_le_two_pow_threshold
    rw [cp.constant_color_count p_is_nonunit, show n + 24 = 14 + (n + 10) by ring, pow_add] at product_le_exponential
    have c1 : cross_pair_norm Y ≤ cross_pair_norm (w ^ (n + 8)) := (((cp.pow 2).constant_color_count (by rw [norm_pow_valuation_derivation_core, p_is_nonunit, one_pow]) Y).symm.trans
      (congrArg cross_pair_norm (by ring))).trans_le (valuation_add_le_max_valuation_derivation_core_2 (mono _ 0 _ 1 ((option_indexed_sequence.pow 14).le_of_log_le_log (pow_ne_zero _ base_valuation) bound_le_two_pow_threshold) (by omega))
        (mono n 8 _ k card_le_two_pow_threshold (by omega)))
    have matrix_divisibility_implies_subspace_preservation : cross_pair_norm X ≤ cross_pair_norm (w ^ (n + 8)) := (((int_to_rat_coe.pow 2).constant_color_count (by rw [norm_pow_valuation_derivation_core, squared_wronskian_determinant, one_pow]) X).symm.trans
      (congrArg cross_pair_norm (by ring))).trans_le (valuation_sub_le_max_valuation_derivation_core (mono _ 0 _ 1 ((option_indexed_sequence.pow 14).le_of_log_le_log (pow_ne_zero _ base_valuation) product_le_exponential) (by omega))
        (mono n 8 _ l card_le_two_pow_threshold (by omega)))
    rw [norm_neg_eq_norm_valuation_derivation_core] at h_bound_le_threshold
    exact ⟨matrix_divisibility_implies_subspace_preservation, c1, card_le_two_pow_threshold,
      (congrArg cross_pair_norm (by ring)).trans_le (valuation_sub_le_max_valuation_derivation_core (mono _ 0 _ 1 h_bound_le_threshold (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg cross_pair_norm (by ring)).trans_le (valuation_sub_le_max_valuation_derivation_core (mono _ 0 _ 1 index_three (by omega)) (mono _ 8 _ (l ^ 2) matrix_divisibility_implies_subspace_preservation (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨derivation_pair_in_closure, c1, e1, -, g23_has_valuation_one⟩ := C.zeta h2 pair_eliminate a_le_t_minus_invR_times_J_with_Q
  obtain ⟨total_scale, matrix_divisibility_implies_subspace_preservation, e2, product_le_exponential, card_le_two_pow_threshold⟩ := C.zeta h2 cl ackermann_bound_by_A
  obtain ⟨ε, h_mul_le_10, ratio_bilinear_derivation_difference, complex_expression_le_bound⟩ := C.approximate_square_root (u := (p * total_scale ^ 7) ^ 2) (r := w ^ 11) (by cn) element_in_image_of_embedding.one_2 norm_of_one
    (((congrArg cross_pair_norm (by linear_combination (total_scale ^ 8 - 1) * (total_scale ^ 16 + 1) * e2 - total_scale ^ 28 * hX)).trans_le
      ((valuation_mul_le_right_valuation_derivation_core (total_scale ^ 28) _).trans (valuation_add_le_max_valuation_derivation_core_2 a1 product_le_exponential))).trans_eq (congrArg cross_pair_norm (by linear_combination w ^ 11 * h2)))
  have bound_le_two_pow_threshold : cross_pair_norm ((q * derivation_pair_in_closure ^ 7) ^ 2 - ε) ≤ cross_pair_norm (w ^ 11) := (congrArg cross_pair_norm (by
      linear_combination p ^ 2 * total_scale ^ 14 * (derivation_pair_in_closure ^ 8 - 1) * e1 - q ^ 2 * derivation_pair_in_closure ^ 14 * (total_scale ^ 8 - 1) * e2 +
        (derivation_pair_in_closure * total_scale) ^ 14 * hD)).trans_le (valuation_sub_le_max_valuation_derivation_core complex_expression_le_bound ((valuation_mul_le_right_valuation_derivation_core ((derivation_pair_in_closure * total_scale) ^ 14) _).trans
      (valuation_add_le_max_valuation_derivation_core_2 (valuation_sub_le_max_valuation_derivation_core a3 ((valuation_mul_le_left _ (p ^ 2)).trans g23_has_valuation_one)) ((valuation_mul_le_left _ (q ^ 2)).trans card_le_two_pow_threshold))))
  obtain ⟨η, commute_eta_from_a0, rfl⟩ := h_mul_le_10.H_sq_root two_pos
  have h_bound_60 : cross_pair_norm η = 1 := root_of_unity_valuation_one_valuation_derivation_core four_ne_zero (by linear_combination ratio_bilinear_derivation_difference)
  have lt : ∀ i j, i < j → cross_pair_norm (w ^ j) < cross_pair_norm (w ^ i) := fun i j h => by
    rw [norm_pow_valuation_derivation_core, norm_pow_valuation_derivation_core]; exact pow_lt_pow_right_of_lt_one₀ (norm_pos_of_ne_zero_valuation_derivation_core base_valuation) hw h
  have fin : ∀ {P : unit_ball_subring_valuation_derivation_core K t}, cross_pair_norm (P ^ 2 - η ^ 2) ≤ cross_pair_norm (w ^ 11) → cross_pair_norm (w ^ 2 * η * (w ^ 2 * (-P - η))) < cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : cross_pair_norm (-P - η) < 1 := (square_order_strict_monotone (g := w ^ 0) ((congrArg cross_pair_norm e).trans_lt ((valuation_sub_lt_max (h.trans_lt (lt 0 11 (by omega)))
      ((valuation_mul_le_left _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg cross_pair_norm (by ring))))).trans_le (norm_le_one_valuation_derivation_core _)
    have f2 : cross_pair_norm (-P - η) < cross_pair_norm (w ^ 4) := square_order_strict_monotone ((congrArg cross_pair_norm e).trans_lt ((valuation_sub_lt_max (h.trans_lt (lt 8 11 (by omega)))
      ((option_indexed_sequence.pow 8).lower_tail_sup (pow_ne_zero _ base_valuation) ((valuation_mul_le_right_valuation_derivation_core _ _).trans_lt f1))).trans_eq (congrArg cross_pair_norm (by ring))))
    exact ((congrArg cross_pair_norm (by ring)).trans_le (valuation_mul_le_right_valuation_derivation_core η _)).trans_lt (((option_indexed_sequence.pow 4).up (pow_ne_zero _ base_valuation) f2).trans_eq
      (congrArg cross_pair_norm (by linear_combination h2)))
  have h_bound : cross_pair_norm (w ^ 10) = cross_pair_norm (2 * (w ^ 2 * η)) := (commute_eta_from_a0.constant_color_count h_bound_60 _).symm.trans
    (congrArg cross_pair_norm (by linear_combination w ^ 2 * η * h2))
  refine ⟨derivation_pair_in_closure, total_scale, w ^ 2 * η, w ^ 2 * (-(p * total_scale ^ 7) - η), w ^ 2 * (-(q * derivation_pair_in_closure ^ 7) - η), c1, matrix_divisibility_implies_subspace_preservation,
    by cn, by cn, by cn, e1, e2, by linear_combination w ^ 8 * ratio_bilinear_derivation_difference + h2,
    fin complex_expression_le_bound, fin bound_le_two_pow_threshold, ?_, ?_⟩
  · exact ((congrArg cross_pair_norm (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (valuation_sub_lt_max
      ((valuation_mul_le_left _ r).trans_lt (lt 10 14 (by omega))) (((valuation_mul_le_left _ (T ^ 2)).trans g23_has_valuation_one).trans_lt (lt 10 11 (by omega))))).trans_eq h_bound
  · exact ((congrArg cross_pair_norm (by linear_combination h3 + w ^ 2 * q * C.x * T * e1)).trans_lt (valuation_sub_lt_max
      ((valuation_mul_le_left _ s).trans_lt (lt 10 14 (by omega))) (card_le_two_pow_threshold.trans_lt (lt 10 11 (by omega))))).trans_eq h_bound

end bounded_height_framework.valuation_derivation_core
