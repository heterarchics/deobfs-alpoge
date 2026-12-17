import Proofs.bounded_real_approximation
import Proofs.bounded_height_solutions
import Proofs.diophantine_transfer_bounds
import Proofs.complex_traversal_chain
import Proofs.analytic_continuation_action
import Proofs.rep_symplectic_bounds
import Proofs.poly_integer_point_transfer
import Proofs.exp_dominates_polynomial
set_option autoImplicit false
noncomputable section
section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
theorem finite_traversal_implies_root_height_bound : finite_set_linear_traversal → bounded_height_polynomial_root := by
  intro slice_by_index R₀ hR
  refine ⟨80804, approximation_growth_bounds.le_one_of_le_enum hR (approximation_growth_bounds.Le.Le_antitone (by norm_num) (approximation_growth_bounds.Le.add (approximation_growth_bounds.Le.le_of_le_x le_rfl) (approximation_growth_bounds.Le.le_of_le_x le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY h_sep_4 hρ ht hk => ?_⟩
  have rho_cont_diff : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have bounded_rational_projection_from_linear_map : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have eta_pos : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have a_le_t_minus_invR_times_J_with_Q : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) rho_cont_diff) rho_cont_diff
      have iterated_double_bound_ackermann_five : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have h_norm_bound_28 : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → relation_path_of_length (close_to_complement P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact slice_by_index P a u η _ x k₁ hP hn hu eta_pos (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := slice_by_index P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) eta_pos
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have base_result_concludes_main_package : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → close_to_complement P s s' := fun s s' hs hd => by
    refine close_pair_from_inf_dist_bound hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have four_vector_interleave : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, h_mem_p⟩ := exists_close_index hP (fun p => p.im - t.im) η eta_pos
  obtain ⟨i, hi, perm_avoiding_bound⟩ := exists_close_index hP (fun p => p.re) η eta_pos
  have hy := small j hj
  have hx := small i hi
  have residual_vector : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy residual_vector h_mem_p
  generalize 2 * i * η = x at hx x0 perm_avoiding_bound
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg residual_vector]
  have iterate_99 : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have sc_inv_lam_pow_c := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : close_to_complement P t (t + y * I) := base_result_concludes_main_package _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := h_norm_bound_28 (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using h_mem_p p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have main_theorem_chain_2_main_implication_chains := h_norm_bound_28 x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using perm_avoiding_bound p hp)
    (by linarith) (abs_le.2 ⟨by linarith [sc_inv_lam_pow_c.1], by linarith [sc_inv_lam_pow_c.2]⟩)
  have main_theorem_chain_3_main_implication_chains : close_to_complement P 0 x := base_result_concludes_main_package _ _ four_vector_interleave (by rw [zero_sub, norm_neg, iterate_99]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at main_theorem_chain_2_main_implication_chains
  exact ((((relation_path_length_one_iff.2 s1).trans s2).trans (main_theorem_chain_2_main_implication_chains.symm close_to_complement.symm)).trans (relation_path_length_one_iff.2 (main_theorem_chain_3_main_implication_chains.symm _ _))).pad_prefix hk₂
    (base_result_concludes_main_package _ _ four_vector_interleave (by rw [sub_self, norm_zero]; positivity))
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
theorem chain_implies : good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.projection_is_covering_map → weight_extension_under_galois → bounded_height_polynomial_root → bounded_subspace_existence → analytic_continuation_covering → bounded_height_multivariate_solution := by
  classical
  intro j_cusp_form_discriminant_decay covering_map_on_nonzero_locus_lemma move two sum_is_type_fn fiber_chain_relation_proof R₀ hR
  obtain ⟨C, base_parameter_b, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 1) base_parameter_b)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 1) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY h_sep_4 hρ h_stability ⟨q₀, hq₀⟩ hj => ?_⟩
  have embed_real_vector : iteration_data h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := fiber_chain_relation_proof g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ fiber_over_set S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [fiber_over_set]
  let act := mul_action_instance_number_theoretic_transfer j_cusp_form_discriminant_decay hc hH b o
  let el : fiber_over_set S b o Set.univ → analytic_chart_data_structure g := fun p => ⟨p.1.1, infDist p.1.1 (R_zero_function h b o), fun t => (σ p.1 t).1⟩
  let r : fiber_over_set S b o Set.univ → fiber_over_set S b o Set.univ → Prop := fun p q =>
    close_to_complement (R_zero_function h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : fiber_over_set S b o Set.univ) s, relation_path_of_length (close_to_complement (R_zero_function h b o)) k x.1.1 s →
      ∃ y : fiber_over_set S b o Set.univ, y.1.1 = s ∧ relation_path_of_length r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, relation_base_case_iff_equality.1 hs, relation_base_case_iff_equality.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := relation_path_successor_decomposition.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.scaled_real_in_ball hP hn)⟩, rfl, relation_path_successor_decomposition.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, analytic_approx_2, -, implies_chain_step⟩ := h_stability b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (fiber_over_set S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : fiber_over_set S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) analytic_approx_2, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : fiber_over_set S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := sum_is_type_fn Γ (fiber_over_set S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ perturbed_point (R_zero_function h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_sep_4 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' embed_real_vector hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := implies_chain_step q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨ideal_dimension_formula, G2⟩ := key
  have adj : ∀ x y, r x y → auxiliary_data_transcendence_bounded_freeness (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, relation_path_of_length r k f₀ (γ • x) → relation_path_of_length auxiliary_data_transcendence_bounded_freeness (k + 1) (el f₀) ((el x).map (extend_action γ.1)) :=
    fun k γ x a => relation_path_successor_decomposition.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (ideal_dimension_formula.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : approximation_structure_probabilistic_independence_bounds g e => extend_action γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}
theorem two_hypotheses_imply : inverse_sq_list → inductive_hypothesis → equivariance_and_bound_property := by
  intro l1 sum_type_cardinality_bound g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ symm_implies g, ∀ x, 0 ≤ kigami_limit_function τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : multiplicative_submultiplicative g) (x : fin_g_coproduct g → ℝ), gamma_matrix_over_ring ℝ γ *ᵥ (gamma_matrix_over_ring ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← rep_mul_is_mul, mul_inv_cancel, rep_one_is_one, one_mulVec]
  have morphism_evaluation_at_points : ∀ (γ : multiplicative_submultiplicative g) (B : ℝ), bounded_by_m B (gamma_matrix_over_ring ℝ γ) → bounded_by_m B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hg₀)
    refine approximation_growth_bounds.le_E_up_real (approximation_growth_bounds.ninety_nine_le_E_succ (k := 0) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => rep_action_invariant_pairing sum_type_cardinality_bound γ τ hτ x, quadratic_form_bounded_by_scaled_bound τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => operator_norm_bound_composition_number_theoretic_transfer l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' h_k_exists_2 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨morphism_evaluation_at_points _ _ ?_, morphism_evaluation_at_points _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (h_k_exists_2 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (h_k_exists_2 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change kigami_limit_function _ _ ≤ κ * kigami_limit_function _ _ ∧ kigami_limit_function _ _ ≤ κ * kigami_limit_function _ _
    rw [← hx γ x, rep_action_invariant_pairing sum_type_cardinality_bound γ τ hτ, rep_action_invariant_pairing sum_type_cardinality_bound γ τ' hτ']
    exact hE _
  · have e : cast_to_complex τ' = J (Fin g) ℝ * neg_j_times_tau τ' := by
      unfold neg_j_times_tau
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine right_J_multiplication _ _ (diag_bound_implies _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← quadratic_form_single_basis_eq_diagonal]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (quadratic_form_single_basis_bounded τ B h i) (by linarith))
  · refine operator_norm_bound_composition_number_theoretic_transfer l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : kigami_limit_function τ _ ≤ κ * kigami_limit_function τ' _ := (hE (gamma_matrix_over_ring ℝ γ *ᵥ x)).2
    rw [e, rep_action_invariant_pairing sum_type_cardinality_bound γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine operator_norm_bound_composition_number_theoretic_transfer l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← rep_action_invariant_pairing sum_type_cardinality_bound γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
theorem diophantine_approximation_from_system_properties : fixed_field_degree_bound → polynomial_root_separation_bound_number_theoretic_transfer → all_embeddings_extend → nonvanishing_near_point_number_theoretic_transfer → diophantine_approximation_property_number_theoretic_transfer := by
  classical
  intro field_sum_sq_bound sep res nonvanishing_near_integer_point R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, kernel_nonzero⟩ := nonvanishing_near_integer_point d h X hX hS h0
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, real_combined_power_bound, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := cubic_polynomial_inequalities X Z hX morphism_evaluation_at_points
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have zero_character_bounded_denominator : (0 : ℝ) < q := (Real.exp_pos _).trans_le integral_valued_implies_bounded_denominator
  have ext_implies_cohomological_dimension_growth_bound : 0 < q := by exact_mod_cast zero_character_bounded_denominator
  have h_smooth_bound : (q : ℂ) ≠ 0 := by exact_mod_cast ext_implies_cohomological_dimension_growth_bound.ne'
  have q_le_exp_z : (q : ℝ) ≤ Real.exp Z := norm_inv_two_rat_le_one.trans (Real.exp_le_exp.2 (by linarith))
  have jac_det_field : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have ball_bounded_prop : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ upper_half_plane_abc_analytic_foundation,
      eval (upper_set (Real.exp (2 * Real.pi) / q) y u) (int_to_complex_polynomial h) ≠ 0 := by
    intro y hy u hu
    refine kernel_nonzero y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ zero_character_bounded_denominator]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left integral_valued_implies_bounded_denominator (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : upper_set (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ h_smooth_bound]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using jac_det_field
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos zero_character_bounded_denominator, morphism_evaluation_at_points, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) norm_inv_two_rat_le_one zero_character_bounded_denominator.le (Real.exp_pos _).le
  have corollary_Q := ball_bounded_prop _ (mem_ball_self hε) I (by simp [upper_half_plane_abc_analytic_foundation])
  obtain ⟨hfin, D, hD0, h_norm_bound_10, hD⟩ := field_sum_sq_bound _ _ _ corollary_Q
  have total_coeff_degree : ((int_to_complex_polynomial h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, nonvanishing_integer_point⟩ := exists_nonvanishing_integer_point_number_theoretic_transfer D hD0
  have h_o_bounded_by_exp : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((int_to_complex_polynomial h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans h_norm_bound_10
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, ball_bounded_prop, hD, nonvanishing_integer_point, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) total_coeff_degree, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ nonvanishing_integer_point (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-upper_set (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [R_zero_function, int_to_complex_polynomial]
  · obtain ⟨f, hf1, hf2, degree_bound_result⟩ := res _ h X Z q A (fun i => o i) hS ext_implies_cohomological_dimension_growth_bound q_le_exp_z fun i => ⟨hA i, by simpa using h_o_bounded_by_exp i⟩
    simp only [Int.cast_natCast, ← hb] at degree_bound_result
    have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      have := degree_bound_result 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ h_smooth_bound) corollary_Q this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero rational_in_zmultiples_implies_zero)
      (Polynomial.natDegree_X_mul rational_in_zmultiples_implies_zero).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 degree_triple)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ square_cubic_bound) (by positivity))
      push_cast
      gcongr
    have reduction_coordinate_height_dichotomy : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ R_zero_function (int_to_complex_polynomial h) (upper_set (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, degree_bound_result, show eval _ (int_to_complex_polynomial h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => reduction_coordinate_height_dichotomy p p' (h7 p hp) (h7 p' hp')⟩
    · have := reduction_coordinate_height_dichotomy p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact corollary_Q (by simpa [R_zero_function] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 triple_product_cubic_bound)))
  · have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_coeff_zero_eq : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have h_m_ne_zero_2 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 real_combined_power_bound)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) jac_det_field
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  h_log_height_nonneg_2]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_log_height_nonneg_2.le
    · rw [Real.exp_add, Real.exp_log  h_log_height_nonneg_2]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos h_log_height_nonneg_2, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) h_log_height_nonneg_2.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul q_le_exp_z (h_o_bounded_by_exp i) (by positivity) (by positivity)) h_m_ne_zero_2 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 h_log_height_nonneg_2.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}
theorem exists_exponent_bounding_powers (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem connected_set_equivalence_from_long_chain : good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.strip_domain_existence → good_uniformization_hypotheses.galois_module_decomposition → additive_combinatorics_sieve → fiber_joining_via_polynomial → bounded_height_multivariate_solution → group_action_bounds → arc_relation_property → matrix_analytic_periodic_combined → real_span_of_B → fixed_field_is_algebraic → class_induction_statement → diophantine_approximation_property_number_theoretic_transfer → pairing_axiom → covering_condition_on_projected_set → connected_set_equivalence_property := by
  classical
  intro j_cusp_form_discriminant_decay _ fiber_nonempty_under_nonvanishing construct_submodule_family zeta_eval_triple short aeval_valuation_one_preserved ch c_maps_full_monomial_to_one single_element of_target ind bp h_flat_case_3 fg_implies_finite_span g c₀ R₀ hR hg₀ h_flat_case_2
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := exists_exponent_bounding_powers c₁ C c₀
  obtain ⟨_, -, weighted_finsupp_sum_def⟩ := aeval_valuation_one_preserved g
  obtain ⟨_, -, E2⟩ := aeval_valuation_one_preserved (g + g)
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) b₁)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) b₂)
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 2 h_flat_case_2)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun d e _ _ X h S Γ ρ hX log_height_upper_bound_height_bounds_and_monotonicity hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, real_combined_power_bound⟩ := hc X hX
  have hF := fg_implies_finite_span g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, kernel_nonzero, hD, ho, hfin, hnon, hcard, hsep, log_height_rational_bound⟩ :=
    bp d h X hX log_height_upper_bound_height_bounds_and_monotonicity (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := kernel_nonzero a (mem_ball_self hε) I imaginary_unit_in_upper_half_plane
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_r_bound_le_qy : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_theta_param, hc0, hR, hk, has_deriv_at_smul_single, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_r_bound_le_qy))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (fiber_nonempty_under_nonvanishing _ _ e _ S Γ hS hcon.nonempty _ hb)
    (zeta_eval_triple _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have h_pow_le_pow_three : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have valuation_bound_4 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have h_k_upper : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have poly_inequality : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have poly_degree_bound : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at h_k_upper poly_inequality poly_degree_bound n1
  generalize X ^ c = W at n1 real_combined_power_bound ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have exp_product_bound_2 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have two_pow_k_bound : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have k_at_least_three := (exp_dominates_polynomial k 0 V h_k_upper (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, ratio_le_sum_cross⟩ := h_flat_case_3 g
  have han : ∀ j (D : Set (upper_triangle_function (g + g))), AnalyticOnNhd ℂ (extract_bool_block j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = symmetric_block_matrix fun j => extract_bool_block j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (ratio_le_sum_cross v).1]
  have hm : ∀ p ∈ S, ∀ j, extract_bool_block j p.2.1 ∈ transcendence_flatness_framework g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, extract_bool_block j (extend_action γ.1 p.2.1) = extend_action (ρ j γ) (extract_bool_block j p.2.1) := fun p hp γ j => by
    have := ((ratio_le_sum_cross _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (ratio_le_sum_cross _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (extract_bool_block j p.2.1)) (sym (extract_bool_block j q.2.1)) := fun p hp q hq κ hκ =>
    ((ratio_le_sum_cross _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨poly_family, h₀⟩ := has_deriv_at_smul_single 0 (mem_ball_self h_theta_param.1)
  obtain ⟨ε', hε', box_extension_bound⟩ := of_target _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have kernel_nonzero_y := kernel_nonzero y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : upper_set r y I ∈ ball (upper_set r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_height_error_eq, commutator_in_r⟩ := single_element _ d e _ S Γ X r y hS hH hO kernel_nonzero_y
  obtain ⟨T₀, hT₀, hTS, h_open_cover_3⟩ := hO (upper_set r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, analytic_section_into_set S r y β ∧ β I = fiber_action_on_point γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', phi_preserves_sum_condition⟩ := box_extension_bound _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_height_error_eq I imaginary_unit_in_upper_half_plane _ (hS.E_element_sum_zero γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ h_theta_param).1 a' hst).2.1
    rw [hc0, e0] at e2
    have bounded_rational_projection_from_linear_map := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) phi_preserves_sum_condition).2.2.2.1 γ
    rw [← sym_commutes_with_projection j_cusp_form_discriminant_decay γ _ (hH _ hq'), ← sym_commutes_with_projection j_cusp_form_discriminant_decay γ _ (hH _ hq)] at bounded_rational_projection_from_linear_map
    have bounded_height_and_index_main_implication := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.E_element_sum_zero γ hγ _ hq'))).2 _ two_pow_k_bound e2).2.2.1 3 _ zero_le_three bounded_rational_projection_from_linear_map
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.E_element_sum_zero γ hγ _ hq))).2 _ (by linarith) bounded_height_and_index_main_implication).2.1 _ k_at_least_three
  choose β γ hγ hβ h_mem_dual h_beta_prop using h1
  have h2 := fun i => (commutator_in_r _ (hβ i)).2
  choose affine_transform T hT hp0 hpX hper using h2
  have hM := fun i j => c_maps_full_monomial_to_one g (affine_transform i) (fun u => extract_bool_block j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (analytic_fst_projection (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (extract_bool_block j (a₀.β 0)) ∈ symm_implies g := hm _ h₀
  have hsa : ∀ v ∈ transcendence_flatness_framework g, ∀ δ : multiplicative_submultiplicative g, H_det_one δ.1 (sym v) ∈ symm_implies g := fun v ratio_le_sum_cross δ => by
    rw [← sym_commutes_with_projection j_cusp_form_discriminant_decay δ v ratio_le_sum_cross]
    exact ((j_cusp_form_discriminant_decay g).2.2.2 δ v ratio_le_sum_cross).2.1
  have h_theta_bounds : (a₀.map (extract_bool_block false)).domain_membership :=
    (((ch _ 0 a₀ h_theta_param).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, affine_transform, fun i => ⟨T i, hT i⟩, _, a₀.map (extract_bool_block false), fun j => sym (extract_bool_block j (a₀.β 0)),
    ⟨hind, hr, kernel_nonzero_y, hT₀, hβ, fun β' hβ' => ?_, h_height_error_eq, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨h_theta_bounds, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ h_m_ne_zero_2 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I imaginary_unit_in_upper_half_plane
    obtain ⟨δ, hδ, hmem⟩ := h_open_cover_3 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (commutator_in_r _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_dual, Equiv.symm_apply_apply, ← teichmuller_map_mul j_cusp_form_discriminant_decay _ _ _ (hH _ hq), group_action_inverse_number_theoretic_transfer j_cusp_form_discriminant_decay _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ h_theta_param).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ h_theta_bounds).1 _ s1).1).2.1 ((a₀.map (extract_bool_block false)).map (extend_action (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := has_deriv_at_smul_single t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (construct_submodule_family _ Unit auxiliary_data_transcendence_bounded_freeness (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((construct_submodule_family _ Unit auxiliary_data_transcendence_bounded_freeness (fun _ _ => True) k 1 _ _ (a₀.map (extract_bool_block false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (extend_action δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ h_theta_param).1 _ hδ).2.1
    rw [hc0] at e2
    have phi_preserves_sum_condition : Eqv (2 ^ k) (sym (extract_bool_block j (a₀.β 0))) (sym (extract_bool_block j (extend_action δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.E_element_sum_zero δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, sym_commutes_with_projection j_cusp_form_discriminant_decay _ _ (hm _ h₀ j)] at phi_preserves_sum_condition
    exact (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ two_pow_k_bound phi_preserves_sum_condition).2.1 _
      (le_trans (by linarith) (k_at_least_three.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := has_deriv_at_smul_single ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rational_bound m Q hQ h_m_ne_zero_2)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rational_bound 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← sym_commutes_with_projection j_cusp_form_discriminant_decay α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 real_combined_power_bound)
  · have hI := (hβ i).2 I imaginary_unit_in_upper_half_plane
    have e1 : Eqv (Real.exp V) (sym (extract_bool_block j (a₀.β 0))) (sym (extract_bool_block j (β i I).1)) := hE _ h₀ _ hI _ (h_beta_prop i) j
    have h_sym_in_implies : sym (extract_bool_block j (β i I).1) ∈ symm_implies g := hm _ hI j
    have hp := (exp_dominates_polynomial k (affine_transform i) V h_k_upper (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ affine_transform i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ h_sym_in_implies).2 _ hV1 e1
    have h_exp_v_ge_one : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((weighted_finsupp_sum_def _ h_sym_in_implies).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have phi_preserves_sum_condition := (((weighted_finsupp_sum_def _ h_sym_in_implies).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have bounded_rational_projection_from_linear_map := (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ h_exp_v_ge_one (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le phi_preserves_sum_condition
      exact (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le h_exp_v_ge_one hV1) bounded_rational_projection_from_linear_map).2.1 _ hVW
    · have e2 := (((weighted_finsupp_sum_def _ h_sym_in_implies).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((affine_transform i : ℝ) - 2)]) hp)
      exact (((weighted_finsupp_sum_def _ (hs₀ j)).2.2.2 _ hb.1).2 _ h_exp_v_ge_one (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ exp_product_bound_2
end matrix_quadratic_form_bounds.number_theoretic_transfer
end
