module
public import Proofs.nullstellensatz_modular_bound
public import Proofs.trivial_bound_proposition
public import Proofs.hensel_lift_witt_vector
public import Proofs.good_polynomial_bounded_coefficients

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework hensel_witt_truncation

namespace poly_degree_and_padic_approximation

private theorem total_degree_pderiv_le {σ : Type} (f : MvPolynomial σ ℤ) (j : σ) :
    (pderiv j f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have hc : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have h1 := le_totalDegree (mem_support_iff.mpr hc)
  have e : (m + Finsupp.single j 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  simp only [e] at h1
  omega

private theorem det_total_degree_bound_gaussian_theta_transformations {σ n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) (D : ℕ) (h : ∀ a b, (M a b).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ a, (M (σ' a) a).totalDegree ≤ ∑ _a : n, D := Finset.sum_le_sum fun a _ => h _ _
    _ = Fintype.card n * D := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)

omit [Fintype ι] in
private theorem jacobian_determinant_factorization_poly_degree_and_padic_approximation :
    ∃ q : MvPolynomial ι ℤ,
      V.Δ = (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det * q ∧
        q.totalDegree ≤ V.Δ.totalDegree := by
  obtain ⟨q, hq⟩ := V.det_divides_delta
  by_cases hM : (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0
  · exact ⟨0, by rw [hq, hM, zero_mul, mul_zero], by simp⟩
  by_cases zero_character_bounded_denominator : q = 0
  · exact ⟨0, by rw [hq, zero_character_bounded_denominator], by simp⟩
  refine ⟨q, hq, ?_⟩
  rw [hq, totalDegree_mul_of_isDomain hM zero_character_bounded_denominator]
  omega

private def variable_assignment_map_poly_degree_and_padic_approximation : V.dependent → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) :=
  fun j => X (second_variable_pair (j : ι))

private theorem p_adic_approximation_existence_poly_degree_and_padic_approximation {s : ℕ} (hs : V.bounded_size_condition s) :
    ∃ E : ℕ, E ≤ bound_2s_fourth s ∧ ∀ (p : ℕ) [Fact p.Prime] (l : ι),
    ∃ L, frame_condition_D p V 1 (p * E) L ∧
      V.dependent_discriminant_mod_p p * X (second_variable_pair l) - eval2_to_doubled_mv_polynomial _ L ∈ witt_vector_ideal_def p V E := by
  obtain ⟨q, hq, hq_bound_2⟩ := jacobian_determinant_factorization_poly_degree_and_padic_approximation V
  set height_bound_with_degree_condition := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with h_m_le_z
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (height_bound_with_degree_condition.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, ?_, ?_⟩
  · have hn : Fintype.card V.dependent ≤ s := by
      rw [Fintype.card_coe]
      exact V.dependent.card_le_univ.trans hs.1
    have hm : Fintype.card ι ≤ s := hs.1
    have h_deg_le_s : V.Δ.totalDegree ≤ s := hs.2.2.1
    have hpd : ∀ i (j : ι), (pderiv j (V.eqn i)).totalDegree ≤ s := fun i j =>
      (total_degree_pderiv_le _ _).trans (hs.2.1 i).1
    have hadj : ∀ d i, (height_bound_with_degree_condition.adjugate d i).totalDegree ≤ Fintype.card V.dependent * s := by
      intro d i
      rw [Matrix.adjugate_apply]
      refine det_total_degree_bound_gaussian_theta_transformations _ _ fun a b => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hb : b = d
        · subst hb
          simp
        · simp [hb]
      · simpa [h_m_le_z] using hpd a b
    have h1 : ∑ d, ∑ i, (height_bound_with_degree_condition.adjugate d i).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card V.dependent * (Fintype.card V.dependent * s)) :=
      calc ∑ d, ∑ i, (height_bound_with_degree_condition.adjugate d i).totalDegree
          ≤ ∑ _d : V.dependent, ∑ _i : V.dependent, Fintype.card V.dependent * s :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => hadj d i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card ι * s) :=
      calc ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree
          ≤ ∑ _i : V.dependent, ∑ _j : ι, s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpd i j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : ∑ i, (V.eqn i).totalDegree ≤ Fintype.card V.dependent * s :=
      calc ∑ i, (V.eqn i).totalDegree ≤ ∑ _i : V.dependent, s :=
            Finset.sum_le_sum fun i _ => (hs.2.1 i).1
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have g1 := Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul_right s hn))
    have g2 := Nat.mul_le_mul hn (Nat.mul_le_mul_right s hm)
    have eta2_over_eta3_cubed := Nat.mul_le_mul_right s hn
    have hqs : q.totalDegree ≤ s := hq_bound_2.trans h_deg_le_s
    have h_k_exists_2 : E ≤ s + s * (s * (s * s)) + s * (s * s) + s * s + s := by
      rw [hE]
      omega
    refine h_k_exists_2.trans ?_
    simp only [bound_2s_fourth]
    nlinarith [Nat.zero_le (s * (s * (s * s))), Nat.zero_le (s * (s * s)), Nat.zero_le (s * s)]
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
      (frobenius (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) g ^ p := fun g => rfl
    have h_degree_bound_51 : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (total_degree_le_map_total_degree _ g))
    let ψ : MvPolynomial ι ℤ →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) :=
      (aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = map_stab p _ _ (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) g) := fun g => by
      rw [frobenius_power_identity_hensel_witt_truncation]
      rfl
    choose h h_middle hrel using fun i => partial_derivative_coefficient_decomposition p V i
    let poly_map_2 : V.dependent → MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (height_bound_with_degree_condition.adjugate d i)) * poly_map_2 i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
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
      have hS2 : ∀ i, (height_bound_with_degree_condition.adjugate d i).totalDegree ≤
          ∑ d', ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree := fun i =>
        (Finset.single_le_sum (f := fun i' => (height_bound_with_degree_condition.adjugate d i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun d' => ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
      have rational_fn_degree : ∀ i, frame_condition_D p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (poly_map_2 i) := by
        intro i
        refine frame_condition_D.add p V (frame_condition_D.finsum_x p V _ _ fun j hj => ?_) ?_
        · refine frame_condition_D.mono p V (frame_condition_D.mul p V (good_poly_const p V _)
            (good_poly_indep_var p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (h_degree_bound_51 (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine frame_condition_D.mono p V (good_poly_const p V _) (Nat.zero_le _) ?_
          have := (h_middle i).trans (Nat.mul_le_mul_left p (det_diophantine i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have h_sum_mult_log : frame_condition_D p V 1 (p * (∑ d', ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (height_bound_with_degree_condition.adjugate d i)) * poly_map_2 i) := by
        refine frame_condition_D.finsum_x p V _ _ fun i _ => ?_
        refine frame_condition_D.mono p V (frame_condition_D.mul p V (good_poly_const p V _) (rational_fn_degree i)) le_rfl ?_
        have := (h_degree_bound_51 (height_bound_with_degree_condition.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine frame_condition_D.mono p V (frame_condition_D.int_neg_primrec p V
        (frame_condition_D.mul p V (good_poly_const p V (φ q)) h_sum_mult_log)) le_rfl ?_
      have hq' := h_degree_bound_51 q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * height_bound_with_degree_condition.adjugate d i), fun i => ?_, ?_⟩
      · refine ball_radius_monotone (frobenius_in_filtration p _ (φ (q * height_bound_with_degree_condition.adjugate d i))) ?_
        have hS2 : (height_bound_with_degree_condition.adjugate d i).totalDegree ≤
            ∑ d', ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree :=
          (Finset.single_le_sum (f := fun i' => (height_bound_with_degree_condition.adjugate d i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun d' => ∑ i', (height_bound_with_degree_condition.adjugate d' i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
        have a_le_t_minus_invR_times_J_with_Q : q.totalDegree + (height_bound_with_degree_condition.adjugate d i).totalDegree ≤ E := by rw [hE]; omega
        have ackermann_bound_by_A : (φ (q * height_bound_with_degree_condition.adjugate d i)).totalDegree ≤ p * E :=
          (h_degree_bound_51 _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans a_le_t_minus_invR_times_J_with_Q))
        have iterate_ack_four_le_ack_six : ((φ (q * height_bound_with_degree_condition.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast ackermann_bound_by_A
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix height_bound_with_degree_condition with h_mat
        have hadj : ∀ i, ψ (height_bound_with_degree_condition.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [h_mat, ← RingHom.map_adjugate]
          rfl
        have det_bound_divisibility : V.dependent_discriminant_mod_p p = Mat.det * ψ q := by
          rw [implicit_function_data_gaussian_theta_transformations.dependent_discriminant_mod_p, ← hψ, hq, map_mul, RingHom.map_det]
        have h_prod_bound_2 : ∀ i, (V.kernel_eval_hom p i).coeff 1 =
            Matrix.mulVec Mat (variable_assignment_map_poly_degree_and_padic_approximation p V) i + eval2_to_doubled_mv_polynomial _ (poly_map_2 i) := fun i => by
          rw [hrel i]
          simp only [poly_map_2, map_add, map_sum, map_mul, eval_const_eq_map, Matrix.mulVec, dotProduct,
            variable_assignment_map_poly_degree_and_padic_approximation, h_mat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h_m_le_z]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [eval2_to_doubled_mv_polynomial, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : eval2_to_doubled_mv_polynomial _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => eval2_to_doubled_mv_polynomial _ (poly_map_2 i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, eval_const_eq_map, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * height_bound_with_degree_condition.adjugate d i) * (V.kernel_eval_hom p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.kernel_eval_hom p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.kernel_eval_hom p i).coeff 1) =
            Matrix.mulVec Mat (variable_assignment_map_poly_degree_and_padic_approximation p V) + (fun i => eval2_to_doubled_mv_polynomial _ (poly_map_2 i))
              from funext h_prod_bound_2,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, det_bound_divisibility]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, variable_assignment_map_poly_degree_and_padic_approximation, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine frame_condition_D.mono p V (frame_condition_D.mul p V (good_poly_const p V _) (good_poly_indep_var p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (total_degree_le_map_total_degree _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.dependent_discriminant_mod_p p * X (second_variable_pair l) -
          eval2_to_doubled_mv_polynomial _ (C (map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, eval_const_eq_map, delta_frobenius_pth_power, map_pow]
        simp [eval2_to_doubled_mv_polynomial]
      rw [e]
      exact zero_in_bounded_set p V _

omit [Fintype ι] in
private theorem p_adic_valuation_estimate (N₀ : ℕ) (infinite_place_coefficient_data : ℝ) (h_second_component_7 : 0 ≤ infinite_place_coefficient_data) (k : ℕ)
    (hL : ∀ l, ∃ L, frame_condition_D p V 1 (p * N₀) L ∧
      V.dependent_discriminant_mod_p p * X (second_variable_pair l) - eval2_to_doubled_mv_polynomial _ L ∈ witt_vector_ideal_def p V infinite_place_coefficient_data)
    (a : grid_index_type (fun _ : ι => 2)) (ha : field_extension_degree p 1 a ≤ k) :
    approximable_hensel_witt_truncation p V (second_component_weight a) (complement_component_weight a + second_component_weight a * (p * N₀))
      ((complement_component_weight a : ℝ) / p +
        second_component_weight a * (infinite_place_coefficient_data + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [complement_component_weight, second_component_weight] using approximable_one p V
  | single_add v e a _ _ ih =>
    have h1 : field_extension_degree p 1 (Finsupp.single v e + a) = field_extension_degree p 1 (Finsupp.single v e) + field_extension_degree p 1 a :=
      map_add _ _ _
    have theorem_aux : 0 ≤ field_extension_degree p 1 (Finsupp.single v e) := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) _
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
      refine approximable_hensel_witt_truncation.weight_dominate p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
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
      have h2 := approximable_hensel_witt_truncation.iterated_monomial_mul p V iha hκ h_second_component_7 l L h_good_structure_bound h_l_exists e hR
      rw [show e + second_component_weight a = second_component_weight a + e by ring]
      refine approximable_hensel_witt_truncation.weight_dominate p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

private theorem power_series_coefficient_decomposition {s : ℕ} (hs : V.bounded_size_condition s) (k : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)), A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
      (B : V.dependent → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * bound_k_times_shifted s k) ∧
      (∀ i, B i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (bound_quadratic_k s k)) ∧
      V.dependent_discriminant_mod_p p ^ k * A = eval2_to_doubled_mv_polynomial _ Q + ∑ i, B i * (V.kernel_eval_hom p i).coeff 1 := by
  obtain ⟨N₀, hN₀, hL⟩ := p_adic_approximation_existence_poly_degree_and_padic_approximation V hs
  have h_deg_le_s : V.Δ.totalDegree ≤ s := hs.2.2.1
  have hc : k + N₀ * k + k * V.Δ.totalDegree ≤ bound_k_times_shifted s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_deg_le_s
    simp only [bound_k_times_shifted]
    nlinarith
  have hk₂ : k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree ≤
      bound_quadratic_k s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k h_deg_le_s
    have inner : N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k) ≤
        bound_2s_fourth s + s + 1 + bound_k_times_shifted s k + k := by
      simp only [bound_k_times_shifted]
      nlinarith
    have c2 := Nat.mul_le_mul_right k inner
    simp only [bound_quadratic_k]
    omega
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have log_height_bound_2 : ∀ a ∈ A.support, approximable_hensel_witt_truncation p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : field_extension_degree p 1 a ≤ k := (mem_closed_sublevel_iff.1 hA) a ha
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
    have h1 := p_adic_valuation_estimate p V N₀ N₀ (by positivity) k (hL p) a hda
    have h2 := approximable_hensel_witt_truncation.iterate_hensel_witt_truncation p V h1 (k - second_component_weight a)
    rw [show second_component_weight a + (k - second_component_weight a) = k by omega] at h2
    have h3 := approximable_hensel_witt_truncation.degree_bound_smul p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine approximable_hensel_witt_truncation.weight_dominate p V h3 ?_ ?_
    · have a1 : second_component_weight a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - second_component_weight a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have homomorphism_lift_via_surjection : ((k - second_component_weight a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have exponential_size_bound : (second_component_weight a : ℝ) * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have product_le_exponential : ((k - second_component_weight a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right homomorphism_lift_via_surjection (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (grid_index_type (fun _ : ι => 2)), s ⊆ A.support →
      approximable_hensel_witt_truncation p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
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
  have h_degree_expr : ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k +
      k * V.Δ.totalDegree : ℕ) : ℝ) ≤ (bound_quadratic_k s k : ℝ) := by exact_mod_cast hk₂
  have h_frobenius_2 := approximable_hensel_witt_truncation.weight_dominate p V hfin (Nat.mul_le_mul_left p hc) h_degree_expr
  obtain ⟨Q, hQ, B, hB, hBe⟩ := h_frobenius_2
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => hB i, ?_⟩
  rw [← hBe]
  ring

end poly_degree_and_padic_approximation

open poly_degree_and_padic_approximation

theorem modular_from_nullstellensatz_main : modular_from_nullstellensatz := by
  intro T C hM ι _ _ V s k hs p _ _ A hA h_homogeneous_in_set
  obtain ⟨Q, B, hQ, hB, q_exists⟩ := power_series_coefficient_decomposition V hs k p A hA
  set c := bound_k_times_shifted s k with hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h_deg_le_s : V.Δ.totalDegree ≤ s := hs.2.2.1
  have h_aeval_bound_2 : ∀ m, (Q.coeff m).totalDegree ≤ p * c := fun m => by
    by_cases hm : m ∈ Q.support
    · exact (hQ m hm).2.2
    · rw [notMem_support_iff.1 hm, totalDegree_zero]
      exact Nat.zero_le _
  have hQp : ∀ m, (Q.coeff m).totalDegree + 1 ≤ p * (c + 1) := fun m => by
    have := h_aeval_bound_2 m
    rw [Nat.mul_succ]
    omega
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      (∀ i, (c' i).totalDegree ≤ C s * ((Q.coeff m).totalDegree + 1)) ∧
      map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ ^ (T s * ((Q.coeff m).totalDegree + 1)) *
          Q.coeff m = ∑ i, c' i * map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (V.eqn i) :=
    fun m => hM ι V s hs (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      dependent_coefficient_vanishing p V A h_homogeneous_in_set k Q B (fun m hm => (hQ m hm).1) q_exists m S x hx hΔ)
  choose c' h_c_prime_exists c_witness_2 using hm
  set Δ' := map (Int.castRingHom (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V.Δ with delta_ne_zero_4
  set N := p * (T s * (c + 1)) with hN
  have exp_nilpotent_intertiner : ∀ m, T s * ((Q.coeff m).totalDegree + 1) ≤ N := fun m => by
    calc T s * ((Q.coeff m).totalDegree + 1) ≤ T s * (p * (c + 1)) :=
          Nat.mul_le_mul_left _ (hQp m)
      _ = N := by rw [hN]; ring
  have key : ∀ m, V.dependent_discriminant_mod_p p ^ (T s * (c + 1)) * aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Q.coeff m) =
      ∑ i, aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i) *
          (V.kernel_eval_hom p i).coeff 0 := by
    intro m
    rw [delta_frobenius_pth_power, ← pow_mul, ← map_pow, ← map_mul]
    have e : Δ' ^ (p * (T s * (c + 1))) * Q.coeff m =
        Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) *
          (Δ' ^ (T s * ((Q.coeff m).totalDegree + 1)) * Q.coeff m) := by
      rw [← mul_assoc (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))), ← pow_add,
        Nat.sub_add_cancel (exp_nilpotent_intertiner m)]
    rw [e, c_witness_2 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dependent_eqn_coeff_zero_hensel_witt_truncation, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, monomial_to_doubled_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m *
        aeval_to_doubled_mv_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
    else V.dependent_discriminant_mod_p p ^ (T s * (c + 1)) * B i, ?_, ?_⟩
  · intro i j
    have hk₂ : (0 : ℝ) ≤ (bound_quadratic_k s k : ℝ) := by positivity
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m h_m_ne_zero_2 => ?_
      have h1 := witt_monomial_in_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m
      have h2 := frobenius_in_filtration p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
      refine ball_radius_monotone (norm_set_mul h1 h2) ?_
      have total_coeff_degree : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree ≤
          p * ((c + 1) * (s * T s + C s)) := by
        have a1 := totalDegree_mul (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))) (c' m i)
        have a2 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))).totalDegree ≤
            (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (total_degree_le_map_total_degree _ _))
        have a3 : (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree ≤ N * s :=
          Nat.mul_le_mul (Nat.sub_le _ _) h_deg_le_s
        have a_le_t_minus_invR_times_J_with_Q : (c' m i).totalDegree ≤ C s * (p * (c + 1)) :=
          (h_c_prime_exists m i).trans (Nat.mul_le_mul_left _ (hQp m))
        have ackermann_bound_by_A : N * s + C s * (p * (c + 1)) = p * ((c + 1) * (s * T s + C s)) := by
          rw [hN]; ring
        omega
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m h_m_ne_zero_2).2.1
      have hq : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
          ℝ) / p ≤ ((c + 1) * (s * T s + C s) : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
            ℝ) ≤ (p : ℝ) * (((c + 1) * (s * T s + C s) : ℕ) : ℝ) := by exact_mod_cast total_coeff_degree
        linarith
      simp only [bound_TC_k, ← hc]
      push_cast at hq ⊢
      have : (0 : ℝ) ≤ s := by positivity
      linarith
    · simp only [hj, ite_false]
      have h1 : V.dependent_discriminant_mod_p p ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 V.Δ.totalDegree := by
        rw [delta_frobenius_pth_power]
        refine ball_radius_monotone (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_in_filtration p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast total_degree_le_map_total_degree _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine ball_radius_monotone (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (T s * (c + 1))) (hB i)) ?_
      have logHeight_nat_bound : T s * (c + 1) * V.Δ.totalDegree + bound_quadratic_k s k ≤
          bound_TC_k T C s k := by
        have a := Nat.mul_le_mul_left (T s * (c + 1)) h_deg_le_s
        simp only [bound_TC_k, ← hc]
        nlinarith
      have hr : (((T s * (c + 1) * V.Δ.totalDegree + bound_quadratic_k s k : ℕ)) : ℝ) ≤
          (bound_TC_k T C s k : ℝ) := by exact_mod_cast logHeight_nat_bound
      push_cast at hr ⊢
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [show bound_T_k T s k = T s * (c + 1) + k by
      simp only [bound_T_k, ← hc]; ring]
    rw [pow_add, mul_assoc, q_exists, mul_add, frobenius_expand_monomial, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end bounded_height_framework.gaussian_theta_transformations

