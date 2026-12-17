import Proofs.carlson_transfer_bounds
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem sym_commutes_with_transform (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (γ : multiplicative_submultiplicative g) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) : sym (extend_action γ v) = multiplicative_action_instance γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (delta_eq_difference g).2.2.2 γ v boolean_component_weight
  rw [← fromBlocks_toBlocks (coord_is_special ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem sym_function_continuity : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem monotone_increasing_bound_number_theoretic_transfer {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : fraction_ring_embedding K c lam) (hc : c ≤ c') : fraction_ring_embedding K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem predicate_monotone_upper_number_theoretic_transfer {τ : triplet_structure g} {Y Y' : ℝ} (h : choice_admissibility τ Y) (hY : Y ≤ Y') : choice_admissibility τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem prime_avoidance_product_bound {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → p i l)
    (h' : ∀ i, ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → p' i l) :
    ∃ sc_reaches_class : ℕ, 0 < sc_reaches_class ∧ (sc_reaches_class : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ sc_reaches_class → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b bound_iterated k_leq_R_bound card_le_two_pow_T using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (bound_iterated i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (k_leq_R_bound i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), card_le_two_pow_T i l hl fun h => hd ((h.mul_left _).trans this)⟩

theorem to_transfer_data : main_convergence_implication := by
  intro delta_eq_difference _ main_theorem_conjunction_fifteen_hypotheses trivial_intertwining_iff_identity main_valuation_existence g c₀ d _
  obtain ⟨c1, h1⟩ := main_theorem_conjunction_fifteen_hypotheses g c₀
  obtain ⟨c2, h2⟩ := trivial_intertwining_iff_identity g c₀
  obtain ⟨abs_le_one_cases, h3⟩ := main_valuation_existence g c₀
  refine ⟨(c1 + 2) * (c2 + abs_le_one_cases) + 2, fun e _ X h S Γ ρ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r => ?_⟩
  obtain ⟨r, y, n, β, affine_transform, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r
  refine ⟨r, y, n, β, affine_transform, T, hP, fun s hs 𝔥 N v K κ bound_iterated k_leq_R_bound card_le_two_pow_T => ?_⟩
  by_cases P_holds_for_algebra_map : choice_admissibility (sym (extract_bool_block false s.2.1)) (X ^ ((c1 + 2) * (c2 + abs_le_one_cases) + 2))
  · exact Or.inl P_holds_for_algebra_map
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have implies_sum_bounds : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + abs_le_one_cases, ¬ choice_admissibility (sym (extract_bool_block false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => P_holds_for_algebra_map (predicate_monotone_upper_number_theoretic_transfer h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ implies_sum_bounds (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ implies_sum_bounds (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + abs_le_one_cases, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ implies_sum_bounds) hc))
  have hN := card_le_two_pow_T.trans (Real.exp_le_exp.2 hXY)
  have house_one_le_one_house_function_and_theta_polynomials : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((prime_avoidance_product_bound (B := (X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) _ _ (fun i => ?_) fun i => ?_).imp
    fun sc_reaches_class h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, structure_good_function (fun u => extract_bool_block false (β i u).1) b ∧ structure_good_function (fun u => extract_bool_block true (β i u).1) (extend_action (κ i) b)
    swap
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ h => absurd h hb⟩
    by_cases kernel_nonzero : extract_bool_block true s.2.1 = extend_action (κ i) (extract_bool_block false s.2.1)
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ _ h => absurd kernel_nonzero h⟩
    obtain ⟨b, l1, choice_q_H_pi_bound⟩ := hb
    have hk := sym_commutes_with_transform delta_eq_difference (κ i) l1.1
    obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := (h2 Γ ρ (projected_sym_set S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ bound_iterated k_leq_R_bound hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (extract_bool_block j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (sym_function_continuity.tendsto _).comp l1.2
          · rw [← hk]
            exact (sym_function_continuity.tendsto _).comp choice_q_H_pi_bound.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.commutator_x i).2 (t * I) (by simpa [bounded_coefficient_condition_bounded_growth_radical] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ choice_q_H_pi_bound)
      fun h => kernel_nonzero (((delta_eq_difference g).2.1 _).1.symm.trans (congrArg restrict_upper h))).resolve_left (hno _ (by omega))
    exact ⟨sc_reaches_class, n1, shift_two.trans (hB _ (by omega)), fun l hl hd _ _ v' => monotone_increasing_bound_number_theoretic_transfer (degree_triple l hl hd v') (by nlinarith)⟩
  · by_cases kernel_nonzero : ρ false (T i) = 1
    · exact ⟨1, one_pos, house_one_le_one_house_function_and_theta_polynomials, fun _ _ _ h => absurd kernel_nonzero h⟩
    obtain ⟨sc_reaches_class, n1, shift_two, degree_triple⟩ := (h3 Γ ρ (projected_sym_set S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ bound_iterated k_leq_R_bound hN (hE i false).1
      kernel_nonzero (hP.teichm_ller_lift i false).1 (hP.teichm_ller_lift i false).2).resolve_left (hno _ (by omega))
    exact ⟨sc_reaches_class, n1, shift_two.trans (hB _ (by omega)), fun l hl hd _ => monotone_increasing_bound_number_theoretic_transfer (degree_triple l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + abs_le_one_cases))) := by gcongr <;> linarith
      _ = _ := by ring

end matrix_quadratic_form_bounds.number_theoretic_transfer
