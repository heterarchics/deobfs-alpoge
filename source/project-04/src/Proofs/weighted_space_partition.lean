import Proofs.cone_decomposition_fundamental

noncomputable section

open Metric Set Topology
open scoped NNReal

namespace bounded_height_framework.transcendence_height_bounds

open height_bound_conjectures_2 height_bound_conjectures_2.Cone height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

theorem cover_has_partition_of_unity {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n) : U.degree_d_covering id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

variable {X : Type} [TopologicalSpace X] {n N : ℕ} {U : structure_with_polynomial_data X n}

theorem inverse_bounded (bound : main_pointwise_bound_discriminant_height_main_2) {T : local_data_structure_discriminant_height_main X n} {κ Λ : X → ℝ} {a : Fin n → ℕ} (hU : U.connected_branch_chart)
    (hT : T.is_valid_path U) (hΛ : ContinuousOn Λ U.Ω) (principal : T.has_log_norm_bound Λ)
    (hκ : T.filtration_isomorphic κ fun ζ => T.J (T.ι ζ) / grid_point a ζ) {f : X → ℂ} (hf : f ∈ U.adjoin_element_reduction_mod_p Λ) :
    ∃ C ≥ (0 : ℝ), ∀ ζ ∈ T.base_preimage, ζ ∈ ball T.c T.r → ‖f (T.ι ζ)‖ ^ 2 ≤ C * Real.exp ((κ + Λ) (T.ι ζ)) := by
  obtain ⟨C, C₀, hC⟩ := bound n X U T Λ hU hT hΛ principal
  obtain ⟨E, hE⟩ := hκ
  have hr := hT.2.1
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, U.top_val (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x))) ≤ M :=
    ⟨_, (ENNReal.coe_toNNReal hf.2.2.ne).ge⟩
  refine ⟨C * M * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 / (T.r ^ 2) ^ n, by positivity, fun ζ hζ of_target => ?_⟩
  have coeff_in_w_iff : product_ball ζ (fun _ => T.r) = ball ζ T.r := by
    ext ξ
    rw [mem_ball, dist_pi_lt_iff hr]
    simp only [product_ball, mem_setOf_eq, dist_eq_norm]
  have key := hC X id 1 f M ζ (fun _ => T.r) T.ι (cover_has_partition_of_unity U) hf.1 hM (fun _ => hr) hζ
    (coeff_in_w_iff.trans_subset (ball_subset_ball' (by linarith [mem_ball.1 of_target])))
    ⟨.inter (by rw [coeff_in_w_iff]; exact isOpen_ball) hT.2.2.1, hT.2.2.2.1.mono inter_subset_right,
      fun ξ h => hT.2.2.2.2 ξ h.2⟩ fun _ _ => rfl
  obtain ⟨ne, close⟩ := hE ζ hζ
  have w₀ : grid_point a ζ ≠ 0 := (div_ne_zero_iff.1 ne).2
  have one : 1 ≤ ‖T.c‖ + T.r + 1 := by linarith [norm_nonneg T.c]
  have hw : ‖grid_point a ζ‖ ≤ (‖T.c‖ + T.r + 1) ^ n := by
    have : ∀ i, ‖ζ i‖ ≤ ‖T.c‖ + T.r + 1 := fun i =>
      (norm_le_pi_norm ζ i).trans (by linarith [norm_sub_norm_le ζ T.c, mem_ball_iff_norm.1 of_target])
    rw [grid_point, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => this i).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ one ((Finset.card_le_univ _).trans (by simp))
  have left_kernel_of_one_minus_eps : ‖T.J (T.ι ζ)‖ ^ 2 ≤ Real.exp (κ (T.ι ζ)) * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 := by
    have h := (Real.log_le_iff_le_exp (pow_pos (norm_pos_iff.2 ne) 2)).1
      (show _ ≤ κ (T.ι ζ) + E by linarith [(abs_le.1 close).1])
    rw [norm_div, div_pow, div_le_iff₀ (by positivity), Real.exp_add] at h
    exact h.trans (by gcongr)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Pi.add_apply, Real.exp_add]
  exact key.trans ((mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps (by positivity)).trans_eq (by ring))

theorem weighted_space_inclusion_family (h : cone_hypotheses) {T : Fin N → local_data_structure_discriminant_height_main X n} {κ Λ : X → ℝ} {a : Fin N → Fin n → ℕ} (hU : U.connected_branch_chart)
    (block_to_move_alt : locally_factorable U T) (hκ : ContinuousOn κ U.Ω) (hΛ : ContinuousOn Λ U.Ω)
    (hT : ∀ γ, (T γ).has_log_norm_bound Λ ∧ (T γ).filtration_isomorphic κ fun ζ => (T γ).J ((T γ).ι ζ) / grid_point (a γ) ζ) :
    U.adjoin_element_reduction_mod_p Λ ⊆ U.cauchy_bounded_distance (κ + Λ) := by
  intro f hf
  choose C C₀ hC using fun γ => inverse_bounded h.lintegral_tsum_ite_eq_change_of_vars hU (block_to_move_alt.1 γ) hΛ (hT γ).1 (hT γ).2 hf
  refine ⟨hf.1, hf.2.1, ∑ γ, C γ, fun z hz => ?_⟩
  have hfc : ContinuousOn f U.Ω := (h.f_is_additive.lintegral_tsum_ite_eq_change_of_vars n _ U hU.1).2.2.2.2.2.1 f hf.1
  have alg_elem_in_bot_over_alg_closed : ContinuousOn (fun z => (∑ γ, C γ) * Real.exp ((κ + Λ) z)) U.Ω := continuousOn_const.mul (hκ.add hΛ).rexp
  have dense := (h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (block_to_move_alt.1 γ).1).2.2 _ id _
    (cover_has_partition_of_unity U)
  refine ContinuousWithinAt.closure_le (dense hz) (((hfc.norm.pow 2) z hz).mono fun _ h => h.1)
    ((alg_elem_in_bot_over_alg_closed z hz).mono fun _ h => h.1) fun x hx => ?_
  obtain ⟨γ, of_target, e⟩ := block_to_move_alt.2 x hx.1 hx.2
  have := hC γ _ ⟨ball_subset_ball (by linarith [(block_to_move_alt.1 γ).2.1]) of_target, (block_to_move_alt.1 γ).1.1.2.1 x (hx.2 γ)⟩ of_target
  rw [e] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => C₀ γ) (Finset.mem_univ γ))
    (Real.exp_pos _).le)

theorem iterative_weighted_space_containment (h : cone_hypotheses) (principal : cone_le_relation_axioms) (weighted_tree_extension : cone_main_closure_property) :
    cone_property_scheme fun A P a U c => ∀ M j r, ContinuousOn (target A P a U c M j 0 r) U.Ω ∧
      U.adjoin_element_reduction_mod_p (target A P a U c M j 0 r) ⊆ U.cauchy_bounded_distance (target A P a U c (M + 1) j 0 r) := by
  intro k K _ _ _ _ n c P A a l R U implies_sieve_eventually glue atom_2 lead structure_property_gamma unit real hm M j r
  obtain ⟨free, sigma_tendsto_at_top, N, b, T, infinite_place_coefficient_data, ψ, σ, a₀, -, atlas, -, -, -, -, hκ, hT⟩ :=
    weighted_tree_extension k K n c P A a l R U implies_sieve_eventually glue atom_2 lead structure_property_gamma unit real hm
  obtain ⟨-, -, -, -, -, -, hα, -, quotient_property⟩ := h.f_is_additive.weakly_differentiable_of_norm_bounded n (complex_points_of_subalgebra R) U real.prime_homogeneous_ideal_from_evaluation.1
  have cont : ∀ {B}, U.vertical_independent B → ContinuousOn B U.Ω := fun hB => (quotient_property _ (Submodule.subset_span hB)).1
  have scaled_element : ContinuousOn (cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a)) U.Ω :=
    ((cont hκ).sub ((cont hα).const_smul (c : ℝ))).congr fun x _ => by simp
  have eq : target A P a U c M j 0 r = 0 + ((M : ℤ) : ℝ) • cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a) + ((-j : ℤ) : ℝ) • P.trdeg_eq_via_adjoin_embedding 0 +
      ((j : ℤ) : ℝ) • P.trdeg_eq_via_adjoin_embedding 1 + ((r : ℤ) : ℝ) • P.sigma_tendsto_at_top := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    ring
  have succ : target A P a U c (M + 1) j 0 r = cone_log_valuation_cone_fundamental_theory A U c (cone_weight_ratio A a) + target A P a U c M j 0 r := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have matrix_product_identity_implication : ContinuousOn (target A P a U c M j 0 r) U.Ω := by
    rw [eq]
    exact (((continuousOn_const.add (scaled_element.const_smul _)).add ((cont (free 0)).const_smul _)).add
      ((cont (free 1)).const_smul _)).add ((cont sigma_tendsto_at_top).const_smul _)
  have add := fun γ φ φ' e => ((principal n _ U φ φ').2.1 (T γ) e).2
  refine ⟨matrix_product_identity_implication, ?_⟩
  rw [succ]
  refine weighted_space_inclusion_family h real.prime_homogeneous_ideal_from_evaluation atlas.covers scaled_element matrix_product_identity_implication fun γ => ⟨?_, (hT γ).2.1⟩
  rw [eq]
  exact add γ _ _ _ (add γ _ _ _ (add γ _ _ _ (add γ _ _ _ ((principal n _ U 0 0).2.1 (T γ) 0).1 (hT γ).2.2.2.2.1)
    ((hT γ).2.2.2.2.2.2 0)) ((hT γ).2.2.2.2.2.2 1)) (hT γ).2.2.2.2.2.1

end bounded_height_framework.transcendence_height_bounds
