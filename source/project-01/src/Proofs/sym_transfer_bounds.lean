import Proofs.carlson_transfer_bounds
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem sym_commutes_with_transform (j_cusp_form_discriminant_decay : good_uniformization_hypotheses.s_unit_equation_bound) (γ : multiplicative_submultiplicative g) {v : upper_triangle_function g} (ratio_le_sum_cross : v ∈ transcendence_flatness_framework g) : sym (extend_action γ v) = H_det_one γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (j_cusp_form_discriminant_decay g).2.2.2 γ v ratio_le_sum_cross
  rw [← fromBlocks_toBlocks (gamma_matrix_over_ring ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem sym_function_continuity : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem monotone_increasing_bound_number_theoretic_transfer {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : fraction_ring_embedding K c lam) (hc : c ≤ c') : fraction_ring_embedding K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem predicate_monotone_upper_number_theoretic_transfer {τ : valuation_ring_structure g} {Y Y' : ℝ} (h : choice_admissibility τ Y) (hY : Y ≤ Y') : choice_admissibility τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem prime_avoidance_product_bound {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → p i l)
    (h' : ∀ i, ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → p' i l) :
    ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b box_power box_scalar_multiple card_le_two_pow_threshold using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (box_power i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (box_scalar_multiple i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), card_le_two_pow_threshold i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem holds_commutation_under_algebra_map : hypothesis_chain_for_final_conclusion := by
  intro j_cusp_form_discriminant_decay _ main_theorem_conjunction_fifteen_hypotheses unit_witt_vector hypothesis_chain_for_unipotent_case_group_action_estimates g c₀ d _
  obtain ⟨c1, h1⟩ := main_theorem_conjunction_fifteen_hypotheses g c₀
  obtain ⟨c2, h2⟩ := unit_witt_vector g c₀
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := hypothesis_chain_for_unipotent_case_group_action_estimates g c₀
  refine ⟨(c1 + 2) * (c2 + matrix_divisibility_implies_subspace_preservation) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r => ?_⟩
  obtain ⟨r, y, n, β, affine_transform, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r
  refine ⟨r, y, n, β, affine_transform, T, hP, fun s hs 𝔥 N v K κ box_power box_scalar_multiple card_le_two_pow_threshold => ?_⟩
  by_cases eval_homogeneous_scaling_integral_nullstellensatz : choice_admissibility (sym (extract_bool_block false s.2.1)) (X ^ ((c1 + 2) * (c2 + matrix_divisibility_implies_subspace_preservation) + 2))
  · exact Or.inl eval_homogeneous_scaling_integral_nullstellensatz
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have implies_sum_bounds : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + matrix_divisibility_implies_subspace_preservation, ¬ choice_admissibility (sym (extract_bool_block false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => eval_homogeneous_scaling_integral_nullstellensatz (predicate_monotone_upper_number_theoretic_transfer h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ implies_sum_bounds (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ implies_sum_bounds (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + matrix_divisibility_implies_subspace_preservation, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + matrix_divisibility_implies_subspace_preservation))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ implies_sum_bounds) hc))
  have hN := card_le_two_pow_threshold.trans (Real.exp_le_exp.2 hXY)
  have house_one_le_one_house_function_and_theta_polynomials : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + matrix_divisibility_implies_subspace_preservation))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((prime_avoidance_product_bound (B := (X + K) ^ ((c1 + 2) * (c2 + matrix_divisibility_implies_subspace_preservation))) _ _ (fun i => ?_) fun i => ?_).imp
    fun sc_reaches_class h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, structure_good_function (fun u => extract_bool_block false (β i u).1) b ∧ structure_good_function (fun u => extract_bool_block true (β i u).1) (extend_action (κ i) b)
    swap
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ h => absurd h hb⟩
    by_cases kernel_nonzero : extract_bool_block true s.2.1 = extend_action (κ i) (extract_bool_block false s.2.1)
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ _ h => absurd kernel_nonzero h⟩
    obtain ⟨b, l1, sum_type_cardinality_bound⟩ := hb
    have hk := sym_commutes_with_transform j_cusp_form_discriminant_decay (κ i) l1.1
    obtain ⟨sc_reaches_class, n1, real_combined_power_bound, degree_triple⟩ := (h2 Γ ρ (projected_sym_set S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ box_power box_scalar_multiple hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (extract_bool_block j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (sym_function_continuity.tendsto _).comp l1.2
          · rw [← hk]
            exact (sym_function_continuity.tendsto _).comp sum_type_cardinality_bound.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.single_element i).2 (t * I) (by simpa [upper_half_plane_abc_analytic_foundation] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ sum_type_cardinality_bound)
      fun h => kernel_nonzero (((j_cusp_form_discriminant_decay g).2.1 _).1.symm.trans (congrArg main_result_3_2 h))).resolve_left (hno _ (by omega))
    exact ⟨sc_reaches_class, n1, real_combined_power_bound.trans (hB _ (by omega)), fun l hl hd _ _ v' => monotone_increasing_bound_number_theoretic_transfer (degree_triple l hl hd v') (by nlinarith)⟩
  · by_cases kernel_nonzero : ρ false (T i) = 1
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ h => absurd kernel_nonzero h⟩
    obtain ⟨sc_reaches_class, n1, real_combined_power_bound, degree_triple⟩ := (h3 Γ ρ (projected_sym_set S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ box_power box_scalar_multiple hN (hE i false).1
      kernel_nonzero (hP.teichm_ller_lift i false).1 (hP.teichm_ller_lift i false).2).resolve_left (hno _ (by omega))
    exact ⟨sc_reaches_class, n1, real_combined_power_bound.trans (hB _ (by omega)), fun l hl hd _ => monotone_increasing_bound_number_theoretic_transfer (degree_triple l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + matrix_divisibility_implies_subspace_preservation)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + matrix_divisibility_implies_subspace_preservation))) := by gcongr <;> linarith
      _ = _ := by ring

end matrix_quadratic_form_bounds.number_theoretic_transfer
