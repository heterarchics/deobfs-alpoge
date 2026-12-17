module
public import Proofs.hensel_lift_witt_vector_2
public import Proofs.good_polynomial_bounded_coefficients

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2

namespace hensel_witt_truncation

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)

private def variable_assignment_map_poly_degree_and_padic_approximation : V.dependent → computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) (fun _ : ι => 2) :=
  fun j => X (second_variable_pair (j : ι))

omit [Fintype ι] in
private theorem p_adic_approximation_existence_poly_degree_and_padic_approximation [Finite ι] : ∃ N₀ infinite_place_coefficient_data : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (l : ι), ∃ L, support_degree_constraint_hensel_witt_truncation p V 1 (p * N₀) L ∧
      V.dependent_discriminant_mod_p p * X (second_variable_pair l) - eval2_to_doubled_mv_polynomial _ L ∈ bounded_coefficient_set p V infinite_place_coefficient_data := by
  have := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := V.det_divides_delta
  set height_bound_with_degree_condition := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with h_m_le_z
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (height_bound_with_degree_condition.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, E, ?_⟩
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (probabilistic_independence_bounds.alg_closure p) :=
      (frobenius (MvPolynomial ι (probabilistic_independence_bounds.alg_closure p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) g ^ p := fun g => rfl
    have h_degree_bound_65 : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (map_total_degree_leq_original_frobenius_iterate_valuation _ g))
    let ψ : MvPolynomial ι ℤ →+* computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) (fun _ : ι => 2) :=
      (aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.alg_closure p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = d_minus p _ _ (map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) g) := fun g => by
      rw [frobenius_power_identity_hensel_witt_truncation]
      rfl
    choose h h_middle hrel using fun i => partial_derivative_coefficient_decomposition p V i
    let poly_map_3 : V.dependent → MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.alg_closure p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (height_bound_with_degree_condition.adjugate d i)) * poly_map_3 i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hS2 : ∀ i, (height_bound_with_degree_condition.adjugate d i).totalDegree ≤
        ∑ d', ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree := fun i =>
      (Finset.single_le_sum (f := fun i' => (height_bound_with_degree_condition.adjugate d i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun d' => ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
    refine ⟨L, ?_, ?_⟩
    · have hS1 : ∀ i j, (pderiv j (V.eqn i)).totalDegree ≤
          ∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree := fun i j =>
        (Finset.single_le_sum (f := fun j' => (pderiv j' (V.eqn i)).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', (pderiv j' (V.eqn i')).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have det_diophantine : ∀ i, (V.eqn i).totalDegree ≤ ∑ i', (V.eqn i').totalDegree := fun i =>
        Finset.single_le_sum (f := fun i' => (V.eqn i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have rational_fn_degree : ∀ i, support_degree_constraint_hensel_witt_truncation p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (poly_map_3 i) := by
        intro i
        refine support_degree_constraint_hensel_witt_truncation.add p V (support_degree_constraint_hensel_witt_truncation.G_sum p V _ _ fun j hj => ?_) ?_
        · refine support_degree_constraint_hensel_witt_truncation.mono p V (support_degree_constraint_hensel_witt_truncation.mul p V (good_poly_const p V _)
            (good_poly_indep_var p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (h_degree_bound_65 (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine support_degree_constraint_hensel_witt_truncation.mono p V (good_poly_const p V _) (Nat.zero_le _) ?_
          have := (h_middle i).trans (Nat.mul_le_mul_left p (det_diophantine i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have h_sum_mult_log : support_degree_constraint_hensel_witt_truncation p V 1 (p * (∑ d', ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (height_bound_with_degree_condition.adjugate d i)) * poly_map_3 i) := by
        refine support_degree_constraint_hensel_witt_truncation.G_sum p V _ _ fun i _ => ?_
        refine support_degree_constraint_hensel_witt_truncation.mono p V (support_degree_constraint_hensel_witt_truncation.mul p V (good_poly_const p V _) (rational_fn_degree i)) le_rfl ?_
        have := (h_degree_bound_65 (height_bound_with_degree_condition.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine support_degree_constraint_hensel_witt_truncation.mono p V (support_degree_constraint_hensel_witt_truncation.int_neg_primrec p V
        (support_degree_constraint_hensel_witt_truncation.mul p V (good_poly_const p V (φ q)) h_sum_mult_log)) le_rfl ?_
      have hq' := h_degree_bound_65 q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * height_bound_with_degree_condition.adjugate d i), fun i => ?_, ?_⟩
      · refine filtered_module_monotone_in_threshold (frobenius_in_filtration p _ (φ (q * height_bound_with_degree_condition.adjugate d i))) ?_
        have a_le_t_minus_invR_times_J_with_Q : q.totalDegree + (height_bound_with_degree_condition.adjugate d i).totalDegree ≤ E := by
          have := hS2 i
          rw [hE]; omega
        have iterated_double_bound_ackermann_five : (φ (q * height_bound_with_degree_condition.adjugate d i)).totalDegree ≤ p * E :=
          (h_degree_bound_65 _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans a_le_t_minus_invR_times_J_with_Q))
        have iterate_ack_four_le_ack_six : ((φ (q * height_bound_with_degree_condition.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast iterated_double_bound_ackermann_five
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix height_bound_with_degree_condition with h_mat
        have hadj : ∀ i, ψ (height_bound_with_degree_condition.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [h_mat, ← RingHom.map_adjugate]
          rfl
        have det_bound_divisibility : V.dependent_discriminant_mod_p p = Mat.det * ψ q := by
          rw [implicit_function_data_gaussian_theta_transformations.dependent_discriminant_mod_p, ← hψ, hq, map_mul, RingHom.map_det]
        have h_prod_bound : ∀ i, (V.kernel_eval_hom p i).coeff 1 =
            Matrix.mulVec Mat (variable_assignment_map_poly_degree_and_padic_approximation p V) i + eval2_to_doubled_mv_polynomial _ (poly_map_3 i) := fun i => by
          rw [hrel i]
          simp only [poly_map_3, map_add, map_sum, map_mul, eval_const_eq_map, Matrix.mulVec, dotProduct,
            variable_assignment_map_poly_degree_and_padic_approximation, h_mat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h_m_le_z]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [eval2_to_doubled_mv_polynomial, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : eval2_to_doubled_mv_polynomial _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => eval2_to_doubled_mv_polynomial _ (poly_map_3 i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, eval_const_eq_map, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * height_bound_with_degree_condition.adjugate d i) * (V.kernel_eval_hom p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.kernel_eval_hom p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.kernel_eval_hom p i).coeff 1) =
            Matrix.mulVec Mat (variable_assignment_map_poly_degree_and_padic_approximation p V) + (fun i => eval2_to_doubled_mv_polynomial _ (poly_map_3 i))
              from funext h_prod_bound,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, det_bound_divisibility]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, variable_assignment_map_poly_degree_and_padic_approximation, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine support_degree_constraint_hensel_witt_truncation.mono p V (support_degree_constraint_hensel_witt_truncation.mul p V (good_poly_const p V _) (good_poly_indep_var p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (map_total_degree_leq_original_frobenius_iterate_valuation _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.dependent_discriminant_mod_p p * X (second_variable_pair l) -
          eval2_to_doubled_mv_polynomial _ (C (map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, eval_const_eq_map, delta_frobenius_pth_power, map_pow]
        simp [eval2_to_doubled_mv_polynomial]
      rw [e]
      exact zero_in_bounded_set p V _

omit [Fintype ι] in
private theorem p_adic_valuation_estimate (N₀ : ℕ) (infinite_place_coefficient_data : ℝ) (h_second_component_14 : 0 ≤ infinite_place_coefficient_data) (k : ℕ)
    (hL : ∀ l, ∃ L, support_degree_constraint_hensel_witt_truncation p V 1 (p * N₀) L ∧
      V.dependent_discriminant_mod_p p * X (second_variable_pair l) - eval2_to_doubled_mv_polynomial _ L ∈ bounded_coefficient_set p V infinite_place_coefficient_data)
    (a : spanning_communicator_condition (fun _ : ι => 2)) (ha : degree_2 p 1 a ≤ k) :
    approximable_hensel_witt_truncation p V (second_component_weight a) (complement_component_weight a + second_component_weight a * (p * N₀))
      ((complement_component_weight a : ℝ) / p +
        second_component_weight a * (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [complement_component_weight, second_component_weight] using approximable_one p V
  | single_add v e a _ _ ih =>
    have h1 : degree_2 p 1 (Finsupp.single v e + a) = degree_2 p 1 (Finsupp.single v e) + degree_2 p 1 a :=
      map_add _ _ _
    have theorem_aux : 0 ≤ degree_2 p 1 (Finsupp.single v e) := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) _
    have iha := ih (by linarith)
    have hca := valuation_decomposition_hensel_witt_truncation p (Finsupp.single v e + a)
    have e1 : second_component_weight (Finsupp.single v e + a) = e * v.1.2 + second_component_weight a := by
      rw [second_component_weight, second_component_weight, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : complement_component_weight (Finsupp.single v e + a) = e * (1 - v.1.2) + complement_component_weight a := by
      rw [complement_component_weight, complement_component_weight, map_add, Finsupp.weight_single, smul_eq_mul]
    rw [monomial_single_add]
    rw [e1, e2] at hca ⊢
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h2 := approximable_hensel_witt_truncation.monomial_mul_preserves p V iha l e
      simp only [mul_zero, zero_add, Nat.sub_zero, mul_one]
      refine approximable_hensel_witt_truncation.Le_antitone p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
    · obtain ⟨L, h_good_structure_bound, h_l_exists⟩ := hL l
      simp only [mul_one, Nat.sub_self, mul_zero, zero_add] at hca ⊢
      have norm_nonneg_z : (0 : ℝ) ≤ (complement_component_weight a : ℝ) / p := by positivity
      have hR : ((complement_component_weight a + second_component_weight a * (p * N₀) + e * (p * N₀) : ℕ) : ℝ) / p +
          (second_component_weight a + e) ≤ (k + N₀ * k + k : ℕ) := by
        have orthogonal_bracket_yields_scalar : ((e + second_component_weight a : ℕ) : ℝ) ≤ k := by push_cast at hca ⊢; linarith
        have null_space_span_bound_bounded_integral_element : (complement_component_weight a : ℝ) / p ≤ k := by push_cast at hca; linarith
        have hN : ((e + second_component_weight a : ℕ) : ℝ) * N₀ ≤ k * N₀ :=
          mul_le_mul_of_nonneg_right orthogonal_bracket_yields_scalar (by positivity)
        push_cast at orthogonal_bracket_yields_scalar hN ⊢
        rw [add_div, add_div]
        have : ((second_component_weight a : ℝ) * (p * N₀)) / p = second_component_weight a * N₀ := by
          field_simp
        have h' : ((e : ℝ) * (p * N₀)) / p = e * N₀ := by field_simp
        rw [this, h']
        nlinarith
      have hκ : (0 : ℝ) ≤ (complement_component_weight a : ℝ) / p +
          second_component_weight a * (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) := by positivity
      have h2 := approximable_hensel_witt_truncation.iterated_monomial_mul p V iha hκ h_second_component_14 l L h_good_structure_bound h_l_exists e hR
      rw [show e + second_component_weight a = second_component_weight a + e by ring]
      refine approximable_hensel_witt_truncation.Le_antitone p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

omit [Fintype ι] in
private theorem power_series_coefficient_decomposition [Finite ι] (k : ℕ) : ∃ c k₂ : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (A : computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) (fun _ : ι => 2)), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.alg_closure p)))
      (B : V.dependent → computable_with_exp_bound (probabilistic_independence_bounds.alg_closure p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * c) ∧
      (∀ i, B i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k₂) ∧
      V.dependent_discriminant_mod_p p ^ k * A = eval2_to_doubled_mv_polynomial _ Q + ∑ i, B i * (V.kernel_eval_hom p i).coeff 1 := by
  obtain ⟨N₀, infinite_place_coefficient_data, hL⟩ := p_adic_approximation_existence_poly_degree_and_padic_approximation V
  refine ⟨k + N₀ * k + k * V.Δ.totalDegree,
    k + (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree, ?_⟩
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have log_height_bound_2 : ∀ a ∈ A.support, approximable_hensel_witt_truncation p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : degree_2 p 1 a ≤ k := (mem_closed_sublevel_iff.1 hA) a ha
    have hc := valuation_decomposition_hensel_witt_truncation p a
    have norm_nonneg_z : (0 : ℝ) ≤ (complement_component_weight a : ℝ) / p := by positivity
    have hs : (second_component_weight a : ℝ) ≤ k := by linarith
    have null_space_span_bound_bounded_integral_element : (complement_component_weight a : ℝ) / p ≤ k := by
      have : (0 : ℝ) ≤ second_component_weight a := by positivity
      linarith
    have hz' : complement_component_weight a ≤ p * k := by
      have : (complement_component_weight a : ℝ) ≤ p * k := by
        rw [div_le_iff₀ hp0] at null_space_span_bound_bounded_integral_element
        linarith
      exact_mod_cast this
    have hs' : second_component_weight a ≤ k := by exact_mod_cast hs
    have h1 := p_adic_valuation_estimate p V N₀ infinite_place_coefficient_data (by positivity) k (hL p) a hda
    have h2 := approximable_hensel_witt_truncation.iterate_hensel_witt_truncation p V h1 (k - second_component_weight a)
    rw [show second_component_weight a + (k - second_component_weight a) = k by omega] at h2
    have h3 := approximable_hensel_witt_truncation.degree_bound_smul p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine approximable_hensel_witt_truncation.Le_antitone p V h3 ?_ ?_
    · have a1 : second_component_weight a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - second_component_weight a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have homomorphism_lift_via_surjection : ((k - second_component_weight a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have box_power : (second_component_weight a : ℝ) * (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have box_scalar_multiple : ((k - second_component_weight a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right homomorphism_lift_via_surjection (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (spanning_communicator_condition (fun _ : ι => 2)), s ⊆ A.support →
      approximable_hensel_witt_truncation p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
        (∑ a ∈ s, monomial a (A.coeff a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using zero_satisfies_hensel_witt_truncation p V k _ _
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact approximable_hensel_witt_truncation.add p V (log_height_bound_2 a (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  have hfin := hsum A.support subset_rfl
  rw [← A.as_sum] at hfin
  obtain ⟨Q, hQ, B, hB, hBe⟩ := hfin
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => ?_, ?_⟩
  · exact_mod_cast hB i
  · rw [← hBe]
    ring

end hensel_witt_truncation

open hensel_witt_truncation

theorem nullstellensatz_implies_factorization_gaussian_theta_transformations_2 : nullstellensatz_implies_factorization_gaussian_theta_transformations_3 := by
  intro hS ι _ _ V k
  obtain ⟨T₀, K₀, p₁, hT⟩ := hS ι V
  obtain ⟨c, k₂, hE⟩ := power_series_coefficient_decomposition V k
  refine ⟨k + 1, k + k₂ + V.Δ.totalDegree + c + K₀, max p₁ T₀, ?_⟩
  intro p _ hp A hA h_homogeneous_in_set
  obtain ⟨Q, B, hQ, hB, q_exists⟩ := hE p A hA
  have hp₁ : p₁ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hpT : T₀ ≤ p := (le_max_right _ _).trans hp.le
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (probabilistic_independence_bounds.alg_closure p),
      (∀ i, (c' i).totalDegree ≤ (Q.coeff m).totalDegree + K₀) ∧
      map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) V.Δ ^ T₀ * Q.coeff m =
        ∑ i, c' i * map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) (V.eqn i) :=
    fun m => hT p hp₁ (probabilistic_independence_bounds.alg_closure p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      dependent_coefficient_vanishing p V A h_homogeneous_in_set k Q B (fun m hm => (hQ m hm).1) q_exists m S x hx hΔ)
  choose c' h_c_prime_exists c_witness_3 using hm
  set Δ' := map (Int.castRingHom (probabilistic_independence_bounds.alg_closure p)) V.Δ with delta_ne_zero_3
  have key : ∀ m, V.dependent_discriminant_mod_p p * aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.alg_closure p) (Q.coeff m) =
      ∑ i, aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.alg_closure p) (Δ' ^ (p - T₀) * c' m i) * (V.kernel_eval_hom p i).coeff 0 := by
    intro m
    rw [delta_frobenius_pth_power, ← map_pow, ← map_mul]
    have e : Δ' ^ p * Q.coeff m = Δ' ^ (p - T₀) * (Δ' ^ T₀ * Q.coeff m) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hpT]
    rw [e, c_witness_3 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dependent_eqn_coeff_zero_hensel_witt_truncation, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, monomial_to_doubled_polynomial (probabilistic_independence_bounds.alg_closure p) m *
        aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.alg_closure p) (Δ' ^ (p - T₀) * c' m i)
    else V.dependent_discriminant_mod_p p * B i, ?_, ?_⟩
  · intro i j
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m h_m_ne_zero_2 => ?_
      have h1 := witt_monomial_in_filtration p (probabilistic_independence_bounds.alg_closure p) m
      have h2 := frobenius_in_filtration p (probabilistic_independence_bounds.alg_closure p) (Δ' ^ (p - T₀) * c' m i)
      refine filtered_module_monotone_in_threshold (norm_set_mul h1 h2) ?_
      have total_coeff_degree : (Δ' ^ (p - T₀) * c' m i).totalDegree ≤
          p * (V.Δ.totalDegree + c + K₀) := by
        have a1 := totalDegree_mul (Δ' ^ (p - T₀)) (c' m i)
        have a2 : (Δ' ^ (p - T₀)).totalDegree ≤ (p - T₀) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (map_total_degree_leq_original_frobenius_iterate_valuation _ _))
        have a3 := h_c_prime_exists m i
        have a_le_t_minus_invR_times_J_with_Q := (hQ m h_m_ne_zero_2).2.2
        have iterated_double_bound_ackermann_five : (p - T₀) * V.Δ.totalDegree ≤ p * V.Δ.totalDegree :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have iterate_ack_four_le_ack_six : K₀ ≤ p * K₀ := Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
        nlinarith
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m h_m_ne_zero_2).2.1
      have hq : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) / p ≤
          (V.Δ.totalDegree + c + K₀ : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (p - T₀) * c' m i).totalDegree : ℕ) : ℝ) ≤
            (p : ℝ) * ((V.Δ.totalDegree + c + K₀ : ℕ) : ℝ) := by exact_mod_cast total_coeff_degree
        linarith
      push_cast at hq ⊢
      linarith
    · simp only [hj, ite_false]
      have h1 : V.dependent_discriminant_mod_p p ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.alg_closure p) 1 V.Δ.totalDegree := by
        rw [delta_frobenius_pth_power]
        refine filtered_module_monotone_in_threshold (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_in_filtration p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast map_total_degree_leq_original_frobenius_iterate_valuation _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine filtered_module_monotone_in_threshold (norm_set_mul h1 (hB i)) ?_
      push_cast
      have : (0 : ℝ) ≤ k := by positivity
      have : (0 : ℝ) ≤ c := by positivity
      have : (0 : ℝ) ≤ K₀ := by positivity
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [pow_succ', mul_assoc, q_exists, mul_add, frobenius_expand_monomial, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end bounded_height_framework_2.gaussian_theta_transformations
