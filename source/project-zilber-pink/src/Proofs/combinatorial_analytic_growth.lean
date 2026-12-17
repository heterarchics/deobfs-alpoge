import Proofs.root_height_bound
import Proofs.exponential_norm_bounds
import Proofs.height_theta_approximation
import Proofs.bounded_representations
import Proofs.matrix_growth_dominance
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical)
open MvPolynomial (eval)

theorem main_bounding_result (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (covering_map_on_nonzero_locus_lemma : good_uniformization_hypotheses.projection_is_covering_map) (uniq : analytic_continuation_uniqueness_number_theoretic_transfer_3) (complement_mul_mu : number_theoretic_transfer.jet_patch_extension) (move : conjugate_symmetry_step) (two : uniform_pair_reduction) (submatrix_2 : Ab_condition_def) (ch : arc_relation_property)
    (R₀ : ℕ) (hR₀ : approximation_growth_bounds.growth_param_conditions R₀) : ∃ C : ℕ, C ≤ approximation_growth_bounds.E 2 R₀ ∧ ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (full_point G d e)) (Γ : Subgroup (multiplicative_submultiplicative G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : upper_triangle_function G → upper_triangle_function G') (π : Γ →* multiplicative_submultiplicative G'),
    good_set_conditions h S Γ → analytic_equivariance_structure S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (weight_ker_subgroup h b o).Finite → (weight_ker_subgroup h b o).Nonempty →
    well_separated_set (weight_ker_subgroup h b o) ρ → 1 ≤ Y → ((weight_ker_subgroup h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → finite_covering_number Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (matrix_compatibility_under_map S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → approximation_structure_probabilistic_independence_bounds G e) (a : bounded_by_iterated G') (k : ℕ), a.integral_at_top ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | relation_path_of_length weight_split_data k a (a.map (extend_action (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', relation_path_of_length weight_split_data k a a' ∧ a'.β a'.c = extend_action (π γ) (f q.1) := by
  classical
  obtain ⟨C, k₁, two⟩ := two R₀ hR₀
  refine ⟨6 * C + 11, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 1) k₁)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY h_sep hρ h_stability ⟨q₀, hq₀⟩ hj => ?_⟩
  clear k₁ hR₀
  have matrix_map_subtype : number_theoretic_transfer.transfer_structure_embedding_tower_proportionality h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := analytic_lift_exists group_action_cocycle hc uniq complement_mul_mu b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ matrix_compatibility_under_map S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [matrix_compatibility_under_map]
  let act := fiber_mul_action_instance_height_bounds_and_theta_series_approximation group_action_cocycle hc b o
  let el : matrix_compatibility_under_map S b o Set.univ → bounded_by_iterated G' := fun p => ⟨p.1.1, infDist p.1.1 (weight_ker_subgroup h b o), fun t => f (σ p.1 t).1⟩
  let r : matrix_compatibility_under_map S b o Set.univ → matrix_compatibility_under_map S b o Set.univ → Prop := fun p q =>
    close_to_complement (weight_ker_subgroup h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : matrix_compatibility_under_map S b o Set.univ) s, relation_path_of_length (close_to_complement (weight_ker_subgroup h b o)) k x.1.1 s →
      ∃ y : matrix_compatibility_under_map S b o Set.univ, y.1.1 = s ∧ relation_path_of_length r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, relation_base_case_iff_equality.1 hs, relation_base_case_iff_equality.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := relation_path_successor_decomposition.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.scaled_real_in_ball hP hn)⟩, rfl, relation_path_successor_decomposition.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, analytic_approx_3, -, implies_chain_step⟩ := h_stability b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (matrix_compatibility_under_map S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : matrix_compatibility_under_map S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) analytic_approx_3, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : matrix_compatibility_under_map S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := submatrix_2 Γ (matrix_compatibility_under_map S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ perturbed_point (weight_ker_subgroup h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY h_sep hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' matrix_map_subtype hP hsep (fun s _ t ht h0 => ?_)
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
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have a_le_t_minus_invR_times_J_with_Q : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨h_main_conjunction, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (weight_ker_subgroup h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have triangular_action_conditions : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (weight_ker_subgroup h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : matrix_compatibility_under_map S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).integral_at_top := fun x hx =>
    ⟨inf_dist_to_finite_set_positive hP hn (H1 _ x.2).1.1.1, hf.analytic.comp (analytic_fst_projection (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, relation_path_of_length r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ relation_path_of_length weight_split_data k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← relation_base_case_iff_equality.1 hy]; exact ⟨by simpa using triangular_action_conditions, relation_base_case_iff_equality.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := relation_path_successor_decomposition.1 hy
      obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := ih (by omega) x a1
      have ackermann_bound_by_A := (lipschitz_infDist_pt (weight_ker_subgroup h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at ackermann_bound_by_A
      have iterate_ack_four_le_ack_six : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have bound_iterated := a2.1.2.2
        have k_leq_R_bound := min_le_left (infDist x.1.1 (weight_ker_subgroup h b o)) (infDist y.1.1 (weight_ker_subgroup h b o))
        have card_le_two_pow_T := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at card_le_two_pow_T
        have block_matrix_assembly : 0 ≤ infDist x.1.1 (weight_ker_subgroup h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 ackermann_bound_by_A).1, norm_nonneg x.1.1]
      exact ⟨iterate_ack_four_le_ack_six, relation_path_successor_decomposition.2 ⟨_, a_le_t_minus_invR_times_J_with_Q, ok x (a3.trans (up k (by omega))), ok y (iterate_ack_four_le_ack_six.trans (up _ hk)), a2.1.2.2, ackermann_bound_by_A,
        fun t ht => congrArg (fun q : approximation_structure_probabilistic_independence_bounds G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, relation_path_of_length r K f₀ (γ • x) → relation_path_of_length weight_split_data (K + 1) (el f₀) ((el x).map (extend_action (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine relation_path_successor_decomposition.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.r_equivariance_under_sl2z γ _ ((H1 _ x.2).2.1 t ht)
    have a_le_t_minus_invR_times_J_with_Q : σ (x.1.1, fiber_action_on_point γ.1 x.1.2) t = fiber_action_on_point γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, fiber_action_on_point γ.1 x.1.2) t).1 = extend_action (π γ) (f (σ x.1 t).1)
    rw [a_le_t_minus_invR_times_J_with_Q]
    exact a3
  have height_bound_implications : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := triangular_action_conditions.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ height_bound_implications, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ height_bound_implications t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (h_main_conjunction.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : approximation_structure_probabilistic_independence_bounds G e => extend_action (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

theorem main_combinatorial_analytic_growth_bound (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (fiber_nonempty_under_nonvanishing : good_uniformization_hypotheses.galois_module_decomposition) (covering_map_on_nonzero_locus_lemma : good_uniformization_hypotheses.projection_is_covering_map) (analytic_section_extension_lemma : good_uniformization_hypotheses.analytic_lift_along_path) (uniq : analytic_continuation_uniqueness_number_theoretic_transfer_3) (complement_mul_mu : number_theoretic_transfer.jet_patch_extension)
    (move : conjugate_symmetry_step) (two : uniform_pair_reduction) (submatrix_2 : Ab_condition_def) (main_implication_transfer : discriminant_joined_transfer) (nonvanishing_dense : nonvanishing_set_preconnected_dense) (joining_from_preconds : analytic_section_joining_number_theoretic_transfer) (main_implication_one_holds_number_theoretic_transfer : equiv_ratio_beta) (equiv_preserves_unit_coordinate : group_action_bounds) (ch : arc_relation_property)
    (ind : interpolation_property) (bp : diophantine_approximation_property_number_theoretic_transfer) : analytic_function_growth_bound_height_bounds_and_theta_series_approximation := by
  classical
  intro R₀ hR₀
  obtain ⟨c₁, k₁, bp⟩ := bp R₀ hR₀
  obtain ⟨C, k₂, short⟩ := main_bounding_result group_action_cocycle covering_map_on_nonzero_locus_lemma uniq complement_mul_mu move two submatrix_2 ch R₀ hR₀
  obtain ⟨c, k₃, hc⟩ := exists_exponent_bounding_powers c₁ C 0
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) k₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) k₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G G' d e _ _ X h S Γ f π hX log_height_upper_bound_height_bounds_and_monotonicity hz hS hcon hO hf => ?_⟩
  clear k₁ k₂ k₃ hR₀
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, kernel_nonzero, hD, ho, hfin, hnon, hcard, hsep, log_height_rational_bound⟩ :=
    bp d h X hX log_height_upper_bound_height_bounds_and_monotonicity (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := kernel_nonzero a (mem_ball_self hε) I imaginary_unit_in_upper_half_plane
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_r_bound_le_qy : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have h_pow_le_pow_three : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have valuation_bound_4 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY h_r_bound_le_qy h_pow_le_pow_three valuation_bound_4 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖zero_t r a I‖ ≤ Real.exp Y := by
    have := norm_exponential_bound (log_height_rational_bound 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 h_r_bound_le_qy)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := norm_exponential_bound (log_height_rational_bound 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (zero_t r a I + o) (zero_t r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 h_r_bound_le_qy]
  have one_le_y_x : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp valuation_bound_4
  have h_zero_set_cover : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have def_delta_weighted_term : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have h_self_of_nhds_2 : ‖zero_t r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, h_theta_param, hc0, hR, hk, h_sigma_beta, has_deriv_at_smul_single, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_r_bound_le_qy))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (fiber_nonempty_under_nonvanishing _ _ e _ S Γ hS hcon.nonempty _ hb)
    (fiber_joined_in_component group_action_cocycle hS covering_map_on_nonzero_locus_lemma main_implication_transfer nonvanishing_dense joining_from_preconds hcon.isPreconnected hD ho)
  have two_pow_k_bound : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have k_at_least_three := (exp_dominates_polynomial k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ transcendence_flatness_framework G' := h_theta_param.2.2 (by rw [hc0]; exact mem_ball_self h_theta_param.1)
  obtain ⟨ε', hε', box_extension_bound⟩ := equiv_analytic_continuation group_action_cocycle hS main_implication_one_holds_number_theoretic_transfer hf hb h_self_of_nhds_2
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have kernel_nonzero_y := kernel_nonzero y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : zero_t r y I ∈ ball (zero_t r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have ball_bounded_prop : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖zero_t r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (zero_t r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, norm_exp_lam_k, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖zero_t r a I‖ := norm_le_pi_norm (zero_t r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨h_height_error_eq, commutator_in_r⟩ := lie_main_result group_action_cocycle analytic_section_extension_lemma uniq hS hO kernel_nonzero_y
  obtain ⟨T₀, hT₀, hTS, h_open_cover_2⟩ := hO (zero_t r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, analytic_section_into_set S r y β ∧ β I = fiber_action_on_point γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : upper_triangle_function G' → upper_triangle_function G''), AnalyticOnNhd ℂ F (transcendence_flatness_framework G') → Set.MapsTo F (transcendence_flatness_framework G') (transcendence_flatness_framework G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', g_inverse_lipschitz⟩ := box_extension_bound _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_height_error_eq I imaginary_unit_in_upper_half_plane _ (hS.u_range_countable γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := equiv_preserves_unit_coordinate G''
    have m1 : f (fiber_action_on_point γ.1 q').1 ∈ transcendence_flatness_framework G' :=
      hf.mem (zero_t r a I, fiber_action_on_point γ.1 q') (hS.u_range_countable γ.1 γ.2 _ hq') (show ‖zero_t r a I‖ ≤ _ by linarith)
    have double_poly_map : f (β I).1 ∈ transcendence_flatness_framework G' := hf.mem _ (hβ.2 I imaginary_unit_in_upper_half_plane) (ball_bounded_prop I imaginary_unit_in_upper_half_plane)
    obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := ((ch _ k a₀ h_theta_param).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ one_le_I_one).1 _ one_le_two_pow_nat).2.1
    have nonzero_weight_existence_main_implication_chains_2 : f (fiber_action_on_point γ.1 q').1 = extend_action (π γ) (f q'.1) := hf.r_equivariance_under_sl2z γ (zero_t r a I, q') hq'
    rw [hc0, e0, ← nonzero_weight_existence_main_implication_chains_2] at e2
    have eventually_property_c_at_top := g_inverse_lipschitz γ.1 γ.2 G'' F hF hF'
    rw [← e1] at eventually_property_c_at_top
    have bounded_height_and_index_main_implication := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ two_pow_k_bound e2).2.2.1 3 _ zero_le_three eventually_property_c_at_top
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' double_poly_map)).2 _ (by linarith) bounded_height_and_index_main_implication).2.1 _ k_at_least_three
  choose β γ hγ hβ h_mem_dual h_beta_prop using h1
  have h2 := fun i => (commutator_in_r _ (hβ i)).2
  choose affine_transform T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, affine_transform, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, kernel_nonzero_y, hT₀, hβ, fun β' hβ' => ?_, h_height_error_eq, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, ball_bounded_prop, by linarith, h_theta_param, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, h_sigma_beta, has_deriv_at_smul_single,
    fun m Q hQ hm => exponential_bound_monotone_height_bounds_and_theta_series_approximation (log_height_rational_bound m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, h_beta_prop⟩
  have hq := hβ'.2 I imaginary_unit_in_upper_half_plane
  obtain ⟨δ, hδ, hmem⟩ := h_open_cover_2 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (commutator_in_r _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [h_mem_dual, Equiv.symm_apply_apply, ← group_action_compatibility_height_bounds_and_theta_series_approximation group_action_cocycle hS _ hδ hq, group_action_inverse_height_bounds_and_theta_series_approximation_3 group_action_cocycle hS (Γ.mul_mem (hγ _) hδ) hq]

open matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (shift_indicator_def main_hypotheses_diophantine_bounded_span analytic_Lie_element_existence)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem energy_bound_double_sum {g r R₀ : ℕ} (hR₀ : approximation_growth_bounds.growth_param_conditions R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) : symplectic_change_of_basis (g + g + (r + r)) (approximation_growth_bounds.E 1 R₀) :=
  ⟨hR₀.E 1, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hg)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hr)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hg)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hr)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done))⟩

set_option maxHeartbeats 1000000 in
theorem main_combinatorial_fiber_conclusion (en : equivariance_and_bound_property) (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (le_H_plus_one_times_pi : gram_matrix_determinant) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (fourier_transform_sum_b_identity : pairing_axiom) (block_sign_matrix : good_uniformization_hypotheses.exists_representations_on_product) (ht : kronecker_product_existence)
    (pair_four_eq_neg_2 : good_uniformization_hypotheses.residue_ring_homomorphism) (mon : good_uniformization_hypotheses.analytic_selection_on_convex_set) (lie_subalg_existence : good_uniformization_hypotheses.lie_subalgebra_existence_and_scalar_extension_symmetric_matrix_foundation_3) (equiv_preserves_unit_coordinate : group_action_bounds) (ch : arc_relation_property) (combined_theorem_implication_instance : nilpotent_periodic_statement) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms)
    (card_bound_2 : pair_product_compatibility_axioms) (main_existence_under_covering_and_analytic_lift : analytic_function_growth_bound_height_bounds_and_theta_series_approximation) (rat_span_cond : lie_algebra_rational_span_condition) (combined_gauge_map : analytic_Lie_element_existence) : mv_polynomial_solution_with_conjugation := by
  intro g r c₀ d _ R₀ hR₀ hg₀ hr₀ k₀ _
  have hF₀ := energy_bound_double_sum hR₀ hg₀ hr₀
  obtain ⟨c₁, k₁, main_existence_under_covering_and_analytic_lift⟩ := main_existence_under_covering_and_analytic_lift R₀ hR₀
  obtain ⟨c₂, k₂, g2⟩ := N.existence_of_bounded_exponent_with_gamma l1 choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed galois_division_valuation g r _ (hF₀.mono (by omega))
  obtain ⟨c₃, k₃, eta2_over_eta3_cubed⟩ := N.existence_of_bounded_exponent_with_gamma l1 choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed galois_division_valuation (g + g) (r + r) _ hF₀
  obtain ⟨c₄, k₄, combined_gauge_map⟩ := combined_gauge_map (g + g) (r + r) c₀ _ hF₀ (approximation_growth_bounds.le_R_implies_le_E 1 k₀)
  obtain ⟨C, h5_witness, hC, make_tuple⟩ := N.existence_of_constant_for_equivalence_bound choice_q_H_pi_bound en (g + r) _ (hF₀.mono (by omega))
  rw [approximation_growth_bounds.E_add_cancel] at h5_witness
  obtain ⟨c, h_coord_height, hc⟩ := N.existence_of_exponent_for_polynomial_inequality c₀ c₁ (c₂ + c₃ + 1) c₄ C (approximation_growth_bounds.E 31 R₀) (hR₀.E 31) (approximation_growth_bounds.le_R_implies_le_E 31 k₀) (approximation_growth_bounds.up k₁) (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) (unitary_embedding k₂))
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) (unitary_embedding k₃))
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done))
    (approximation_growth_bounds.up (unitary_embedding k₄)) (zero_le_one.trans hC) (approximation_growth_bounds.le_E_up_real h5_witness)
  refine ⟨c, approximation_growth_bounds.up (unitary_embedding h_coord_height), fun X e _ h S Γ ρ hX hz matrix_map_subtype => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ h5_witness h_coord_height hF₀ hg₀ hr₀ hR₀
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, h_nat_degree_bound_3⟩ := componentwise_approximation matrix_map_subtype choice_q_H_pi_bound le_H_plus_one_times_pi delta_eq_difference h_main_implication group_action_cocycle fourier_transform_sum_b_identity block_sign_matrix ht pair_four_eq_neg_2 mon lie_subalg_existence double_poly_map ad_J_is_idempotent_cubed card_bound_2 rat_span_cond
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, is_homogeneous_2⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have bound_monotone_exponent := fun p (hp : p ∈ S) => scaled_sym_membership matrix_map_subtype ad_J_is_idempotent_cubed card_bound_2 hp hW
  obtain ⟨s, y, n, β, affine_transform, T, A, b, o, σ, a, k, P0, ball_bounded_prop, h_ratio_le, h_theta_param, hc0, hR, h_sigma_beta, has_deriv_at_smul_single, log_height_rational_bound, hgen, hk, hch, hE⟩ :=
    main_existence_under_covering_and_analytic_lift _ _ d e X h S Γ (lmap_domain_finsupp (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' matrix_map_subtype.size hz matrix_map_subtype.block_to_move_alt matrix_map_subtype.conn matrix_map_subtype.bounded_cover
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ symm_implies _ by
        rw [sym_imaginary_shift, is_homogeneous_2]; exact up_succ_positive_definite (matrix_map_subtype.fromBlocks_2 p hp).1 (pos_semi_def_of_up_from_positive_definite (bound_monotone_exponent p hp h2).1), fun γ p hp => by
        show _ = restrict_upper (multiplicative_action_instance γ.1.1 (sym (lmap_domain_finsupp (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [sym_imaginary_shift, up, (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (gamma_component_satisfies_condition matrix_map_subtype card_bound_2 γ) (matrix_map_subtype.fromBlocks_2 p hp).1).2.2 _ (embed_identity_symmetric _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← is_homogeneous_2] at bound_monotone_exponent hY
  have p_adic_prime_nonzero : 0 ≤ lam := by rw [is_homogeneous_2]; positivity
  clear is_homogeneous_2
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have y0_in_domain_X : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have k_leq_R_bound : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have reindex_family_via_equiv_structure_transfer_via_reindexing : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have matrix_right_inverse : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have kappa_injective : 0 ≤ K := by linarith
  have matrix_left_inverse : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le matrix_right_inverse matrix_right_inverse
  have h_key_result_5 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le matrix_left_inverse matrix_left_inverse
  have mul_W_is_zero : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (exp_le_two_pow (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → upper_triangle_function (exists_renaming_subgroup g r) → upper_triangle_function (g + r) := fun j v => sym_submatrix_restrict (fintype_index j) (lmap_domain_finsupp (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (coordinate_growth_bound j v) := fun j v => by
    simp only [F]; rw [sym_of_sym_submatrix_restrict, sym_imaginary_shift, up_submatrix_block_diag]; rfl
  have cF : ∀ j v, F j v = restrict_upper (up (lam + 1) (coordinate_growth_bound j v)) := fun j v => by rw [← sF, ((delta_eq_difference _).2.1 _).1]
  have bound_A_by_F : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (sym_submatrix_restrict_analytic _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (coordinate_growth_bound j p.2.1) ∈ symm_implies (g + r) := fun p hp h2 j =>
    up_succ_positive_definite (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp j) (pos_semi_def_of_up_from_positive_definite ((bound_monotone_exponent p hp h2).2 j))
  have lift_upper_half_plane : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (coordinate_growth_bound j (extend_action γ.1 p.2.1)) = multiplicative_action_instance (ρ j γ).1 (up (lam + 1) (coordinate_growth_bound j p.2.1)) :=
    fun p hp γ j => by
      rw [boolean_action_commutes_with_twist matrix_map_subtype group_action_cocycle card_bound_2 γ hp, up, up, (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed ((matrix_map_subtype.grp γ).2.2 j) (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp j)).2.2 _ (embed_identity_symmetric _)]
  have analytic_section_result : ∀ i, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, (zero_t s y u, β i u) ∈ S := fun i => (P0.commutator_x i).2
  have hM := fun i j => combined_theorem_implication_instance (g + r) (affine_transform i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (bound_A_by_F j _).comp (analytic_fst_projection (P0.commutator_x i).1 u hu))
    (fun u hu => show sym _ ∈ symm_implies _ by rw [sF]; exact mF _ (analytic_section_result i u hu) (ball_bounded_prop u hu) j) (P0.affine_transform i).1 (rho_action_nonvanishing matrix_map_subtype j _)
    fun u hu => by
      rw [(P0.affine_transform i).2.2 u hu, extend_action, sF, cF]
      exact congrArg restrict_upper (lift_upper_half_plane _ (analytic_section_result i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := has_deriv_at_smul_single 0 (mem_ball_self h_theta_param.1)
  have r₀ := log_height_rational_bound 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα card_le_g_pow using (matrix_map_subtype.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension W (by linarith) _ h₀ r₀).2
  replace card_le_g_pow : ∀ j, shift_le_out (Real.exp V₀) (to_onnf_abbrev (multiplicative_action_instance (α j).1 (coordinate_growth_bound j (σ 0).1))) := fun j =>
    bound_mono_real (card_le_g_pow j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, coordinate_growth_bound j (σ 0).1 ∈ extended_siegel_domain g r := boolean_action_preserves_set matrix_map_subtype card_bound_2 h₀
  have s₀ : ∀ j, up (lam + 1) (coordinate_growth_bound j (σ 0).1) ∈ symm_implies (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) k_leq_R_bound reindex_family_via_equiv_structure_transfer_via_reindexing ((bound_monotone_exponent _ h₀ n₀).2 j) (card_le_g_pow j)
  have h_truncation_remainder : ∀ i j (κ : multiplicative_submultiplicative (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (coordinate_growth_bound j (σ 0).1))
      (multiplicative_action_instance κ.1 (up (lam + 1) (coordinate_growth_bound i (σ 0).1))) → shift_le_out (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    bound_mono_real (make_tuple _ (s₀ i) _ (s₀ j) _ _ κ _ _ h_key_result_5 (f₀ i) (f₀ j) a) fin
  have h_proj_onto_lie : ∀ i j, up (lam + 1) (coordinate_growth_bound j (β i I).1) ∈ symm_implies (g + r) := fun i => mF _ (analytic_section_result i I imaginary_unit_in_upper_half_plane) (ball_bounded_prop I imaginary_unit_in_upper_half_plane)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (coordinate_growth_bound j (σ 0).1)) (up (lam + 1) (coordinate_growth_bound j (β i I).1)) := fun i j => by
    have := hE i _ (sym_submatrix_restrict (fintype_index j)) (fun v _ => sym_submatrix_restrict_analytic _ v) (sym_submatrix_restrict_maps_to (bool_map_injective j))
    rw [h_sigma_beta] at this
    refine eqv_monotone ?_ (s₀ j) (h_proj_onto_lie i j) mul_W_is_zero
    rw [← sF, ← sF]; exact this
  have iterate_f_bound : ∀ i, (affine_transform i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (exp_dominates_polynomial 0 (affine_transform i) _ (by push_cast; linarith) (by linarith [(P0.affine_transform i).2.1])).2
  have e2 : ∀ i j b, has_limit_in_set (fun u => coordinate_growth_bound j (β i u).1) b → up (lam + 1) b ∈ symm_implies (g + r) ∧
      Eqv (K * K) (up (lam + 1) (coordinate_growth_bound j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := shift_membership_and_limit lam hb fun u hu => (bound_monotone_exponent _ (analytic_section_result i u hu) (ball_bounded_prop u hu)).2 j
    have := (hM i j).2.2.2.2.2 (restrict_upper (up (lam + 1) b)) ⟨show sym _ ∈ symm_implies _ by rwa [sym_is_symm_inv a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, sym_is_symm_inv a1.1] at this
    exact ⟨a1, equiv_trans_inner_product_convergence (e1 i j) (eqv_monotone this (h_proj_onto_lie i j) a1
      (le_trans (by nlinarith [sq_nonneg ((affine_transform i : ℝ) - 2)]) (iterate_f_bound i))) kappa_injective kappa_injective⟩
  obtain ⟨δ, hδ, -, delta_pow_ne_zero⟩ := (card_bound_2 g r g r).2.1 _ _ (hα false) (hα true)
  have product_distribution_via_fin : ∀ p ∈ S, multiplicative_action_instance δ.1 (sym p.2.1) = combine_integrals (multiplicative_action_instance (α false).1 (coordinate_growth_bound false p.2.1)) (multiplicative_action_instance (α true).1 (coordinate_growth_bound true p.2.1)) :=
    fun p hp => by rw [← delta_pow_ne_zero _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp false) _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 hp true), ← (matrix_map_subtype.fromBlocks_2 p hp).2]
  have sh : ∀ t, shift_indicator_def (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [h_sigma_beta, shift_indicator_def, sym_imaginary_shift, lcomap_domain_left_inverse]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := combined_gauge_map Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, reindex_family_via_equiv_structure_transfer_via_reindexing.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (matrix_map_subtype.fromBlocks_2 p hp).1,
      fun γ => ⟨gamma_component_satisfies_condition matrix_map_subtype card_bound_2 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, matrix_map_subtype.block_to_move_alt.u_range_countable γ.1 γ.2 p hp, sym_commutes_with_action matrix_map_subtype group_action_cocycle γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := h_nat_degree_bound_3 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨h_theta_param, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := has_deriv_at_smul_single ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (matrix_map_subtype.arithmetic_condition_from_level_orbit_closure_and_subspace_codimension _ (by linarith) _ hξ (log_height_rational_bound m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hδ (matrix_map_subtype.fromBlocks_2 _ h₀).1).1
      have a2 := eta2_over_eta3_cubed _ (matrix_map_subtype.fromBlocks_2 _ h₀).1 lam _ δ hδ k_leq_R_bound reindex_family_via_equiv_structure_transfer_via_reindexing (bound_monotone_exponent _ h₀ n₀).1 (by
        rw [product_distribution_via_fin _ h₀] at a1 ⊢
        rw [((card_bound_2 g r g r).1 _ _).2.2 a1]
        exact block_diag_norm_bound (Real.exp_pos _).le (card_le_g_pow false) (card_le_g_pow true))
      show shift_le_out _ (cast_to_complex (sym (extend_action δ (a.β 0))))
      rw [sym_commutes_with_projection delta_eq_difference δ _ (h_theta_param.2.2 (by rw [hc0]; exact mem_ball_self h_theta_param.1)), h_sigma_beta, sym_imaginary_shift]
      refine bound_mono_real a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, affine_transform, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.commutator_x, P0.all, P0.bounded_iff_threshold, P0.affine_transform,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => h_truncation_remainder _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, bound_iterated, card_le_two_pow_T⟩ := key
      refine ⟨shift_indicator_def (lam + 1) b, add_embed_stays_in_set (implies_height_bounds_and_theta_series_approximation bound_iterated) (embed_identity_symmetric _), ?_⟩
      refine (((sym_continuous.add continuous_const).tendsto b).comp card_le_two_pow_T).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, lcomap_domain_left_inverse]
    · have hu : (t : ℂ) * I ∈ bounded_coefficient_condition_bounded_growth_radical := by simpa [bounded_coefficient_condition_bounded_growth_radical] using ht
      show shift_le_out _ (cast_to_complex (sym (extend_action γ (F j (β i (t * I)).1))))
      rw [sym_commutes_with_projection delta_eq_difference γ _ (show sym _ ∈  symm_implies _ by rw [sF]; exact mF _ (analytic_section_result i _ hu) (ball_bounded_prop _ hu) j), sF]
      exact g2 _ (boolean_action_preserves_set matrix_map_subtype card_bound_2 (analytic_section_result i _ hu) j) lam _ γ hγ (le_max_of_le_right k_leq_R_bound) (le_max_of_le_right reindex_family_via_equiv_structure_transfer_via_reindexing)
        ((bound_monotone_exponent _ (analytic_section_result i _ hu) (ball_bounded_prop _ hu)).2 j) (bound_mono_real a1 (le_max_left _ _))
  · have right_block_submatrix : ∀ v : upper_triangle_function (exists_renaming_subgroup g r), sym (sym_submatrix_restrict (fintype_index j ∘ Fin.castAdd r) v) = delta_i (coordinate_growth_bound j v) := fun v => sym_of_sym_submatrix_restrict _ v
    obtain ⟨b, bound_iterated, card_le_two_pow_T⟩ := (combined_theorem_implication_instance g (affine_transform i) (fun u => sym_submatrix_restrict (fintype_index j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (sym_submatrix_restrict_analytic _ _).comp (analytic_fst_projection (P0.commutator_x i).1 u hu))
      (fun u hu => show sym _ ∈ symm_implies _ by rw [right_block_submatrix]; exact (boolean_action_preserves_set matrix_map_subtype card_bound_2 (analytic_section_result i u hu) j).2) (P0.affine_transform i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg delta_i (boolean_action_commutes_with_twist matrix_map_subtype group_action_cocycle card_bound_2 (T i) (analytic_section_result i u hu) j)
        rw [(galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed ((matrix_map_subtype.grp _).2.2 j) (boolean_action_preserves_set matrix_map_subtype card_bound_2 (analytic_section_result i u hu) j)).2.1, h1] at a1
        rw [(P0.affine_transform i).2.2 u hu, extend_action, right_block_submatrix]
        exact congrArg restrict_upper a1).2.2.1 rfl
    exact ⟨sym b, bound_iterated, ((sym_continuous.tendsto b).comp card_le_two_pow_T).congr fun t => right_block_submatrix _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (coordinate_growth_bound j (σ 0).1)) (multiplicative_action_instance (ρ j γ).1 (up (lam + 1) (coordinate_growth_bound j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨one_le_I_one, one_le_two_pow_nat⟩ := ((ch _ k a h_theta_param).1 _ (hch γ hγ)).2.2 _ (sym_submatrix_restrict (fintype_index j)) (fun v _ => sym_submatrix_restrict_analytic _ v)
          (sym_submatrix_restrict_maps_to (bool_map_injective j))
        have a2 : Eqv (2 ^ k) (sym (sym_submatrix_restrict (fintype_index j) (a.β a.c))) (sym (sym_submatrix_restrict (fintype_index j) (extend_action γ.1 (a.β a.c)))) :=
          ((ch _ k _ one_le_I_one).1 _ one_le_two_pow_nat).2.1
        rw [sym_of_sym_submatrix_restrict, sym_of_sym_submatrix_restrict, sym_commutes_with_projection delta_eq_difference _ _ (h_theta_param.2.2 (mem_ball_self h_theta_param.1)), hc0, h_sigma_beta, sym_imaginary_shift, up_submatrix_block_diag] at a2
        have a3 : multiplicative_action_instance γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (extend_action γ.1 (σ 0).1)) := by
          rw [sym_commutes_with_action matrix_map_subtype group_action_cocycle γ h₀]
          exact (galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed (gamma_component_satisfies_condition matrix_map_subtype card_bound_2 γ) (matrix_map_subtype.fromBlocks_2 _ h₀).1).2.2 _ (embed_identity_symmetric _)
        rw [a3, up_submatrix_block_diag] at a2
        have a_le_t_minus_invR_times_J_with_Q := (exp_dominates_polynomial k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have ackermann_bound_by_A : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine eqv_monotone (κ := 2 ^ k) ?_ (s₀ j) (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (s₀ j)).1 (by nlinarith)
        rw [← lift_upper_half_plane _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact equiv_trans_inner_product_convergence (equiv_trans_inner_product_convergence (e1 i j) (eqv_monotone a2 (h_proj_onto_lie i j) (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (h_proj_onto_lie i j)).1 (iterate_f_bound i)) kappa_injective kappa_injective)
          (eqv_group_action equiv_preserves_unit_coordinate (eqv_monotone (equiv_symm_inner_product_convergence (e1 i j)) (h_proj_onto_lie i j) (s₀ j) (by nlinarith)) (h_proj_onto_lie i j) (s₀ j) matrix_left_inverse _)
          (by linarith) (by linarith)
    refine ⟨h_truncation_remainder j j _ a1, h_truncation_remainder j j _ (equiv_symm_inner_product_convergence ?_)⟩
    have a2 := eqv_group_action equiv_preserves_unit_coordinate a1 (s₀ j) (group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (s₀ j)).1 h_key_result_5 (ρ j γ)⁻¹
    rwa [(group_action_inverse_height_bounds_and_theta_series_approximation_2 choice_q_H_pi_bound _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (multiplicative_action_instance κ.1 b) = multiplicative_action_instance κ.1 (up (lam + 1) b) from
      ((galois_action_on choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed hκ h1.1).2.2 _ (embed_identity_symmetric _)).symm] at a3
    exact equiv_trans_inner_product_convergence a3 (eqv_group_action equiv_preserves_unit_coordinate (equiv_symm_inner_product_convergence a2) a1 (s₀ false) matrix_left_inverse κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := degree_triple
    simp only [← (matrix_map_subtype.fromBlocks_2 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ =>
      ⟨a3, B, fun i j => (a_le_t_minus_invR_times_J_with_Q i j).trans (Nat.cast_le.2 this), ackermann_bound_by_A⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast shift_two.trans (exp_le_two_pow (n := X ^ c) (by push_cast; linarith))
    simp only [← product_distribution_via_fin p hp]
    exact le_trans square_cubic_bound (Submodule.span_mono fun _ ⟨a3, B, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ =>
      ⟨a3, B, fun i j => (a_le_t_minus_invR_times_J_with_Q i j).trans (Nat.cast_le.2 this), ackermann_bound_by_A⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (matrix_map_subtype.fromBlocks_2 p hp).2, ← (matrix_map_subtype.fromBlocks_2 q hq).2]
    exact triple_product_cubic_bound _ ⟨q, hq, rfl⟩

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
