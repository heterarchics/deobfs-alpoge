module

public import Proofs.equivariant_matroid_action
public import Proofs.admissible_valuation_limit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → filtration_structure_filtration_weight_decomposition M} {n n' : ℝ} {w w' : linear_recurrence_and_polynomial_bounds p M}

structure pairwise_separated_equal_norm (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (n : ℝ) : Prop where
  weight_inverse_exists : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (z a) (z b)
  norm : ∀ a ∈ N, p_adic_norm_formula (z a) = n
omit [Infinite K] in
theorem pairwise_separated_equal_norm.mono (h : pairwise_separated_equal_norm N z n) (hT : T ⊆ N) : pairwise_separated_equal_norm T z n :=
  ⟨fun a ha b hb hab => h.weight_inverse_exists a (hT ha) b (hT hb) hab, fun a ha => h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem bound_index_nonneg (h : pairwise_separated_equal_norm N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ norm_nonneg_normed_cone_structure_3 _

private theorem defect_decomposition (ξ : linear_recurrence_and_polynomial_bounds p M) : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z ξ = ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (z v) ξ - ξ.digit_weighted_with_piecewise_gamma := rfl

theorem pairwise_bound_by_diagonal {a b : OnePoint K} (hab : a ≠ b) {x y : filtration_structure_filtration_weight_decomposition M} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x y)
    {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) : martingale_type_via_monotone_linear_growth.derivation_image a x ξ + martingale_type_via_monotone_linear_growth.derivation_image b y ξ ≤ ξ.digit_weighted_with_piecewise_gamma := by
  have key := triangle_inequality_circumradius_bound p hab x y hξ
  have h0 : martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction K p) (0 : filtration_structure_filtration_weight_decomposition M) = 0 := by
    rw [← norm_eq_zero_iff_normed_cone_structure, ← martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 _ OnePoint.infty, martingale_type_via_monotone_linear_growth.principal_projection_identity, norm_zero_normed_cone_structure_3]
  rw [show x ⊞₂ y = 0 from h, h0, inner_zero_right_normed_cone_structure_3] at key
  linarith

theorem norm_bound_probabilistic_independence_bounds (s : OnePoint K) (x : filtration_structure_filtration_weight_decomposition M) (ξ : linear_recurrence_and_polynomial_bounds p M) : martingale_type_via_monotone_linear_growth.derivation_image s x ξ ≤ p_adic_norm_formula x * p_adic_norm_formula ξ :=
  (martingale_type_via_monotone_linear_growth.sup_norm_upper_bound ξ s x).trans <| (le_abs_self _).trans <|
    (inner_le_norm_mul_norm_normed_cone_structure_3 x (ξ.box_sum_over_finite_set s)).trans_eq (by rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3])

theorem scaling_commutes_with_operator (a : ℝ≥0) (ξ : linear_recurrence_and_polynomial_bounds p M) : martingale_type_via_monotone_linear_growth.digit_weighted_with_piecewise_gamma (a • ξ) = a * ξ.digit_weighted_with_piecewise_gamma := by
  unfold martingale_type_via_monotone_linear_growth.digit_weighted_with_piecewise_gamma
  rw [martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem pairwise_separated_equal_norm.per_element_bound (h : pairwise_separated_equal_norm N z n) {v} (boolean_component_weight : v ∈ N) (ξ : linear_recurrence_and_polynomial_bounds p M) :
    martingale_type_via_monotone_linear_growth.derivation_image v (z v) ξ ≤ n * p_adic_norm_formula ξ := h.norm v boolean_component_weight ▸ norm_bound_probabilistic_independence_bounds v (z v) ξ

open Classical in
private theorem pairwise_separated_equal_norm.sum_beta_bound (h : pairwise_separated_equal_norm N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    p_adic_norm_formula (omega_comap p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * p_adic_norm_formula (omega_comap p N z) -
      martingale_type_via_monotone_linear_growth.derivation_image v (z v) (omega_comap p N z)) ≤ (N.card - 2) * n * p_adic_norm_formula (omega_comap p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * p_adic_norm_formula (omega_comap p N z) - martingale_type_via_monotone_linear_growth.derivation_image v (z v) (omega_comap p N z) := by
  have H := limit_satisfies_property p N z
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := Finset.add_sum_erase N (fun v => martingale_type_via_monotone_linear_growth.derivation_image v (z v) (omega_comap p N z)) ha
  have h2 := Finset.add_sum_erase (N.erase a) (fun v => martingale_type_via_monotone_linear_growth.derivation_image v (z v) (omega_comap p N z)) hb'
  have h3 := pairwise_bound_by_diagonal hab (h.weight_inverse_exists a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v boolean_component_weight => sub_nonneg.2 (h.per_element_bound (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase boolean_component_weight)) _)⟩
  rw [defect_decomposition] at heq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

theorem pairwise_separated_equal_norm.three_point_perturbation_bound (h : pairwise_separated_equal_norm N z n) (h2 : 2 ≤ N.card) :
    p_adic_norm_formula (omega_comap p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := bound_index_nonneg h ⟨a, ha⟩
  have := h.sum_beta_bound ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

structure extremal_vector_structure (N : Finset (OnePoint K)) (z : OnePoint K → filtration_structure_filtration_weight_decomposition M) (n : ℝ) (w : linear_recurrence_and_polynomial_bounds p M) :
    Prop where
  fin : w.martingale_integrable
  norm : p_adic_norm_formula w = n
  con : ∀ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (z v) w = n ^ 2
  dg : w.digit_weighted_with_piecewise_gamma = 2 * n ^ 2
theorem extremal_vector_structure.mono (h : extremal_vector_structure N z n w) (hT : T ⊆ N) : extremal_vector_structure T z n w :=
  ⟨h.fin, h.norm, fun v boolean_component_weight => h.con v (hT boolean_component_weight), h.dg⟩

theorem extremal_vector_structure.degree_2 (h : extremal_vector_structure N z n w) : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z w = (N.card - 2) * n ^ 2 := by
  rw [defect_decomposition, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem extremal_vector_structure.box_sum_over_finite_set (h : extremal_vector_structure N z n w) {v} (boolean_component_weight : v ∈ N) (hn : p_adic_norm_formula (z v) = n) :
    w.box_sum_over_finite_set v = z v := by
  have h1 : n ^ 2 ≤ fin_sum_inclusion (z v) (w.box_sum_over_finite_set v) := h.con v boolean_component_weight ▸ martingale_type_via_monotone_linear_growth.sup_norm_upper_bound w v (z v)
  have hd := dist_sq_expansion_normed_cone_structure (w.box_sum_over_finite_set v) (z v)
  rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, h.norm, hn, hermitian_trace_form_symmetric] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem nat_sub_cast_real {k : ℕ} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

private theorem pairwise_separated_equal_norm.frame_value_subtraction (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card)
    (hS : p_adic_norm_formula (omega_comap p N z) = (N.card - 2) * n) {v} (boolean_component_weight : v ∈ N) :
    martingale_type_via_monotone_linear_growth.derivation_image v (z v) (omega_comap p N z) = n * p_adic_norm_formula (omega_comap p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem boolean_component_weight]; omega : 1 < (N.erase v).card)
  have h_intro_88 : v ∈ (N.erase a).erase b := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, boolean_component_weight⟩⟩
  obtain ⟨h1, h2⟩ := h.sum_beta_bound (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have e : p_adic_norm_formula (omega_comap p N z) ^ 2 = (N.card - 2) * n * p_adic_norm_formula (omega_comap p N z) := by rw [hS]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith [Finset.sum_nonneg h2]) v h_intro_88
  linarith

theorem pairwise_separated_equal_norm.extremal_existence (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ p_adic_norm_formula (omega_comap p N z)) : ∃ w : linear_recurrence_and_polynomial_bounds p M, extremal_vector_structure N z n w := by
  have H := limit_satisfies_property p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.three_point_perturbation_bound (by omega)) hS
  have eigenvalue_equation_for_P_e : (omega_comap p N z).digit_weighted_with_piecewise_gamma = 2 * (n * p_adic_norm_formula (omega_comap p N z)) := by
    have heq := H.eq
    rw [defect_decomposition, Finset.sum_congr rfl fun v boolean_component_weight => h.frame_value_subtraction h3 hnorm boolean_component_weight, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • omega_comap p N z, H.fin.smul _, ?_, fun v boolean_component_weight => ?_, ?_⟩
  on_goal 1 => rw [norm_smul_nnreal]
  on_goal 2 => rw [martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, h.frame_value_subtraction h3 hnorm boolean_component_weight]
  on_goal 3 => rw [scaling_commutes_with_operator, eigenvalue_equation_for_P_e]
  all_goals rw [hnorm, NNReal.coe_inv, nat_sub_cast_real (by omega)]; field_simp

theorem norm_defect_inequality {ξ : linear_recurrence_and_polynomial_bounds p M} (hξ : ξ.martingale_integrable) (c : ℝ≥0) {r : ℝ} (h₁ : p_adic_norm_formula ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N z ξ) : c ^ 2 * r ≤ p_adic_norm_formula (omega_comap p N z) ^ 2 := by
  have H := (limit_satisfies_property p N z).eval_mod_p_with_shift (hξ.smul c)
  rw [martingale_type_via_monotone_linear_growth.energy_smul, norm_smul_nnreal] at H
  nlinarith [sq_nonneg (dist (c • ξ) (omega_comap p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

theorem extremal_vector_structure.cost_of_constrained_map_eq_scaled_phi (hw : extremal_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h2 : 2 ≤ N.card) :
    omega_comap p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((limit_satisfies_property p N z).antitone_eq_of_le (hw.fin.smul _) ?_).symm
  rw [martingale_type_via_monotone_linear_growth.energy_smul, norm_smul_nnreal, hw.degree_2, hw.norm, nat_sub_cast_real h2]
  nlinarith [pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (h.three_point_perturbation_bound h2) 2]

theorem extremal_vector_structure.zero_t (hw : extremal_vector_structure N z n w) {v} (boolean_component_weight : v ∈ N) (hn : p_adic_norm_formula (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (η : linear_recurrence_and_polynomial_bounds p M) :
    (1 - θ) * fin_sum_inclusion w η ≤ martingale_type_via_monotone_linear_growth.derivation_image v (z v) η - martingale_type_via_monotone_linear_growth.derivation_image v (θ • z v) η := by
  have h_theta_4 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := dist_sq_expansion_normed_cone_structure (θ • z v) (z v)
    rw [norm_smul_nnreal, hn, inner_smul_left_nnreal, norm_sq_eq_sq_norm, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have h_j_bound_2 : martingale_type_via_monotone_linear_growth.derivation_image v (θ • z v) w ≤ θ * n ^ 2 := (martingale_type_via_monotone_linear_growth.sup_norm_upper_bound w v _).trans_eq <| by
    rw [hw.box_sum_over_finite_set boolean_component_weight hn, inner_smul_left_nnreal, norm_sq_eq_sq_norm, hn]
  have ball_bounded_prop := martingale_type_via_monotone_linear_growth.reverse_lipschitz_bound (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v boolean_component_weight]
    nlinarith)
  rw [hdist, hw.norm] at ball_bounded_prop
  exact le_of_mul_le_mul_left (by linarith) h0

theorem extremal_vector_structure.bound_on_sum_of_scaled_vectors (hw : extremal_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : linear_recurrence_and_polynomial_bounds p M} (hη : η.martingale_integrable) :
    martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N (fun v => θ • z v) η ≤ (N.card * θ - 2) * fin_sum_inclusion w η := by
  have hle := (limit_satisfies_property p N z).le η hη
  rw [hw.cost_of_constrained_map_eq_scaled_phi h h2, inner_smul_right_normed_cone_structure, nat_sub_cast_real h2, hermitian_trace_form_symmetric] at hle
  have hsum := Finset.sum_le_sum fun v (boolean_component_weight : v ∈ N) => hw.zero_t boolean_component_weight (h.norm v boolean_component_weight) h0 hθ η
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [defect_decomposition] at hle ⊢
  nlinarith

theorem pairwise_separated_equal_norm.vanishing_sum_when_card_theta_eq_two (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ p_adic_norm_formula (omega_comap p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    p_adic_norm_formula (omega_comap p N fun v => θ • z v) = 0 := by
  have H := limit_satisfies_property p N fun v => θ • z v
  have total_coeff_degree : martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N (fun v => θ • z v) (omega_comap p N fun v => θ • z v) ≤ 0 := by
    rcases (bound_index_nonneg h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | house_zero_eq_zero_house_function_and_theta_polynomials
    · obtain ⟨w, hw⟩ := h.extremal_existence h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.bound_on_sum_of_scaled_vectors h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [defect_decomposition, sub_nonpos]
      exact (Finset.sum_nonpos fun v boolean_component_weight => by
        simpa [norm_smul_nnreal, h.norm v boolean_component_weight, ← house_zero_eq_zero_house_function_and_theta_polynomials] using
          norm_bound_probabilistic_independence_bounds v (θ • z v) (omega_comap p N fun v => θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at total_coeff_degree
  nlinarith [norm_nonneg_normed_cone_structure_3 (omega_comap p N fun v => θ • z v)]

theorem extremal_vector_structure.nonnegativity_of_functional_on_projection (hw : extremal_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card)
    {y : filtration_structure_filtration_weight_decomposition M} (hy : 0 ≤ ∑ v ∈ N, fin_sum_inclusion (z v) y) : 0 ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ y) w := by
  have hle := (limit_satisfies_property p N z).le (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction K p) y) (by simp [martingale_type_via_monotone_linear_growth.martingale_integrable, martingale_type_via_monotone_linear_growth.principal_norm_zero])
  rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, hw.cost_of_constrained_map_eq_scaled_phi h (by omega), inner_smul_right_normed_cone_structure, nat_sub_cast_real (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

private theorem extremal_vector_structure.lower_bound_on_sum_of_pairwise_sum (hw : extremal_vector_structure N z n w) (h : pairwise_separated_equal_norm N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, fin_sum_inclusion (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration N (fun v => z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, martingale_type_via_monotone_linear_growth.derivation_image v (z v ⊞₂ z' v) w :=
    Finset.sum_le_sum fun v boolean_component_weight => by
      linarith [hw.con v boolean_component_weight, martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.nonnegativity_of_functional_on_projection h h3 (Finset.sum_eq_zero fun a ha => h0 a ha v boolean_component_weight).ge]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [defect_decomposition, hw.dg]
  linarith

theorem extremal_vector_structure.squared_lower_bound_on_sum_of_pairwise_sum (hw : extremal_vector_structure N z n w) (hw' : extremal_vector_structure N z' n' w') (h : pairwise_separated_equal_norm N z n)
    (h' : pairwise_separated_equal_norm N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, fin_sum_inclusion (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ p_adic_norm_formula (omega_comap p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.lower_bound_on_sum_of_pairwise_sum h h3 h0
  have hd' := hw'.lower_bound_on_sum_of_pairwise_sum (z' := z) h' h3 fun a ha b hb =>
    (hermitian_trace_form_symmetric _ _).trans (h0 b hb a ha)
  simp only [op_commutativity (z' _)] at hd'
  have hsup := martingale_type_via_monotone_linear_growth.superadditive N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : fin_sum_inclusion w w' ≤ 0 := by
    have := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation w w' a
    rwa [hw.box_sum_over_finite_set ha (h.norm a ha), hw'.box_sum_over_finite_set ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : p_adic_norm_formula (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [norm_sq_expansion, hw.norm, hw'.norm]
    linarith
  have key := norm_defect_inequality (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [nat_sub_cast_real (by omega)]; linarith)
  rwa [nat_sub_cast_real (by omega)] at key

end entropy_decomposition_determinant.probabilistic_independence_bounds
