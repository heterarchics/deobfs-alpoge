module
public import Proofs.integral_lift_descent_bounds
import Proofs.height_growth_bounds
import Proofs.coeff_degree_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data
open height_growth_bounds

theorem lift_preserves_prop_b_main : height_growth_bounds := by
  intro complex_sign_to_zmod2 h_deformation G G' hlift hrep h_condition hcover h_claim N Q err last_component_2 F K _ _ _ _ P t₀ y₀ g g' hK hgen infimum_related_value total_coeff_degree
    hgg' hQ
  classical
  have hG := hlift.1
  set H := max_coeff_nat_abs P with h_height_def
  have h_alg_indep_apply : 0 ≤ H := nonneg_approximation_height_valuation P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, log_height_upper_bound_height_bounds_and_monotonicity, h_log_height, h_last_component_12⟩ := h_condition F K P t₀ y₀ g H hK infimum_related_value total_coeff_degree le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, h_stabilizer_3, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ log_height_upper_bound_height_bounds_and_monotonicity
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set block_count_with_ceil := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := le_mul_one_add hH₁ (one_le_G_b hG g₁)
  have h_def_4 : H₂ ≤ H₃ := le_mul_one_add (hH₁.trans hH₂) (one_le_G_b hG g₂)
  have h_h4_exists : H₃ ≤ H₄ := le_mul_one_add ((hH₁.trans hH₂).trans h_def_4) (one_le_G_b hG g₃)
  have h_approx_bound_2 : g₁ ≤ g₂ := le_G_b hG g₁
  have g2_le_g3 : g₂ ≤ g₃ := le_G_b hG g₂
  have h_g3_le_g4 : g₃ ≤ g₄ := le_G_b hG g₃
  have h_poly_growth := log_height_upper_bound_height_bounds_and_monotonicity.model
  have h_diff_det_2 : 𝓑.D 𝓑.t = 1 := 𝓑.det_t_eq_one
  obtain ⟨-, h_rep_2⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ h_poly_growth h_diff_det_2 (natDegree_le_of_le log_height_upper_bound_height_bounds_and_monotonicity.degree h_approx_bound_2)
    (log_height_upper_bound_height_bounds_and_monotonicity.height_le.trans hH₂)
  obtain ⟨-, rep_result⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ h_poly_growth h_diff_det_2
    (natDegree_le_of_le log_height_upper_bound_height_bounds_and_monotonicity.degree (h_approx_bound_2.trans g2_le_g3)) ((log_height_upper_bound_height_bounds_and_monotonicity.height_le.trans hH₂).trans h_def_4)
  obtain ⟨h_rep_result, h_rep⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ h_poly_growth h_diff_det_2
    (natDegree_le_of_le log_height_upper_bound_height_bounds_and_monotonicity.degree ((h_approx_bound_2.trans g2_le_g3).trans h_g3_le_g4)) (((log_height_upper_bound_height_bounds_and_monotonicity.height_le.trans hH₂).trans h_def_4).trans h_h4_exists)
  obtain ⟨hli, -, h_valuation_bound_2, -, -⟩ := h_deformation F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans h_valuation_bound_2))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have ball_in_set : 𝓑.D r ≠ 0 := derivation_nonzero_on_transcendental_height_growth_bounds_3 hK 𝓑.D h_diff_det_2 (ratio_of_linear_independent_is_transcendental hK hli ha)
  have h_g1_le_g2 : 2 * g₁ ≤ g₂ := (two_b_plus_one_le_G_b hG g₁).trans' (Nat.le_succ _)
  have homogeneous_eval_relation_2 : ∀ a, homogeneous_eval_membership_relation F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := log_height_upper_bound_height_bounds_and_monotonicity.degree_index_bound a.1
    have := preserved_under_mul_pow (hH₁) (log_height_upper_bound_height_bounds_and_monotonicity.basis a.1).2 (a.2 : ℕ)
    exact condition_monotone_in_parameters this (by omega) hH₂
  have h_homogeneous_eval_relation : homogeneous_eval_membership_relation F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (h_rep_2 s₀ s₀ (homogeneous_eval_relation_2 a₀) (homogeneous_eval_relation_2 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have eval_membership_2 : homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ r :=
    (rep_result s₁ s₀⁻¹ (condition_monotone_in_parameters (homogeneous_eval_relation_2 a₁) g2_le_g3 h_def_4) h_homogeneous_eval_relation).1 _ (Or.inr (Or.inl rfl))
  have g4_at_least_one : 1 ≤ g₄ := one_le_G_b hG g₃
  have h4_nonneg : 0 ≤ H₄ := ((hH₁.trans hH₂).trans h_def_4).trans h_h4_exists
  have h_pos_zero_two : ∀ f, homogeneous_eval_membership_relation F 𝓑.t y₁ g₁ H₁ f → homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    condition_monotone_in_parameters hf ((h_approx_bound_2.trans g2_le_g3).trans h_g3_le_g4) ((hH₂.trans h_def_4).trans h_h4_exists)
  set good_function_structure_probabilistic_independence_bounds : Set (upper_range_set F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, valuation_apply_x O (𝓑.ω l) ≠ 0 ∧ valuation_apply_x O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (valuation_apply_x O 𝓑.t) ≠ 0 ∧ valuation_apply_x O s₀ ≠ 0 ∧
    ht (valuation_apply_x O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (valuation_apply_x O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (valuation_apply_x O b) ≤ G g₄ * (1 + H₄ + ht (valuation_apply_x O 𝓑.t))} with h_bounded
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have ht_result : good_function_structure_probabilistic_independence_boundsᶜ.encard ≤ β := by
    have norm_inv_two_complex_le_one : ∀ a, homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : upper_range_set F K | valuation_apply_x O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((h_rep a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ a → homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : upper_range_set F K | (G g₄ : ℝ) * (1 + H₄ + ht (valuation_apply_x O a)) < ht (valuation_apply_x O b)}.encard ≤ G g₄ :=
      fun a b ha hb algebra_map_prod => (h_rep a b ha hb).2.2 algebra_map_prod
    have h_eval_relation : ∀ a, homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      condition_monotone_in_parameters (homogeneous_eval_relation_2 a) (g2_le_g3.trans h_g3_le_g4) (h_def_4.trans h_h4_exists)
    have monic_root_height_bound : homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ 𝓑.t := t_2 g4_at_least_one h4_nonneg
    have hhy_2 : homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ y₁ := y_height_growth_bounds_3 g4_at_least_one h4_nonneg
    have h_di_zero : 𝓑.D 𝓑.t ≠ 0 := by rw [h_diff_det_2]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← h_poly_growth.natDegree_eq]
      exact log_height_upper_bound_height_bounds_and_monotonicity.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := table_zero_det_nonzero 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (bounded_height_framework.valuation_transcendence_main.primitive_polynomial_existence.nat_degree_matrix_det_bound _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact bounded_height_framework.valuation_transcendence_main.primitive_polynomial_existence.table_entry_degree_bound_polynomial_degree_bounds_discriminant 𝓑 log_height_upper_bound_height_bounds_and_monotonicity.degree_index_bound l l' 0
    have hroots : {O : upper_range_set F K | p.eval (valuation_apply_x O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : upper_range_set F K | p.eval (valuation_apply_x O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : upper_range_set F K | valuation_apply_x O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (complex_sign_to_zmod2 F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ homogeneous_eval_membership_relation F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨h_pos_zero_two _ (log_height_upper_bound_height_bounds_and_monotonicity.basis l).1, h_pos_zero_two _ (log_height_upper_bound_height_bounds_and_monotonicity.basis l).2⟩
    have h_orthogonal_nilpotent : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have dual_nonzero : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.dual_basis_trace_identity l l
      simp [h] at this
    have extension_defect : (⋃ l, {O : upper_range_set F K | valuation_apply_x O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => norm_inv_two_complex_le_one _ (hbasis l).1 (h_orthogonal_nilpotent l)).trans ?_
      simp
    have threshold_bound_indexing_construction : (⋃ l, {O : upper_range_set F K | valuation_apply_x O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => norm_inv_two_complex_le_one _ (hbasis l).2 (dual_nonzero l)).trans ?_
      simp
    set sl2_triple_module_conversion := {O : upper_range_set F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set complex_p_adic_instances := {O : upper_range_set F K | p.eval (valuation_apply_x O 𝓑.t) = 0}
    set integrality_adjoint_kernel := {O : upper_range_set F K | valuation_apply_x O s₀ = 0}
    set completion_graph_closure := {O : upper_range_set F K | (G g₄ : ℝ) * (1 + H₄ + ht (valuation_apply_x O r)) < ht (valuation_apply_x O 𝓑.t)}
    set C : K → Set (upper_range_set F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (valuation_apply_x O 𝓑.t)) < ht (valuation_apply_x O b)}
    have hsub : good_function_structure_probabilistic_independence_boundsᶜ ⊆ sl2_triple_module_conversion ∪ (⋃ l, {O : upper_range_set F K | valuation_apply_x O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : upper_range_set F K | valuation_apply_x O (𝓑.dual l) = 0}) ∪ complex_p_adic_instances ∪ integrality_adjoint_kernel ∪ completion_graph_closure ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, reduction_coordinate_height_dichotomy⟩, h7⟩, z_sub_x_ne_zero⟩, h_sub_ne_zero⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 reduction_coordinate_height_dichotomy, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 z_sub_x_ne_zero
      · exact not_lt.1 h_sub_ne_zero
    have key : ∀ (s t : Set (upper_range_set F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have bounded_rational_projection_from_linear_map := norm_inv_two_complex_le_one s₀ (h_eval_relation a₀) hs₀
    have bounded_height_and_index_main_implication := hc3 r 𝓑.t eval_membership_2 monic_root_height_bound ball_in_set
    have h_weight_2 := hc3 𝓑.t y₁ monic_root_height_bound hhy_2 h_di_zero
    have opaque_ten_hypothesis_implication_chain := hc3 𝓑.t t₀ monic_root_height_bound (h_pos_zero_two _ h_log_height) h_di_zero
    have bilinear_vanishing_main_implication := hc3 𝓑.t y₀ monic_root_height_bound (h_pos_zero_two _ h_last_component_12) h_di_zero
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ h_rep_result extension_defect) threshold_bound_indexing_construction) hroots) bounded_rational_projection_from_linear_map) bounded_height_and_index_main_implication) h_weight_2) opaque_ten_hypothesis_implication_chain) bilinear_vanishing_main_implication).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have hd_one_one : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, hd_one_one]
      omega
    exact_mod_cast hβ'
  set good_state_structure : Set (upper_range_set F K) := {O | G' g * (1 + H + e) < ht (valuation_apply_x O t₀) + ht (valuation_apply_x O y₀)} with h_intro_vars_2
  by_contra h_det_norm_lower_bound
  rw [not_le] at h_det_norm_lower_bound
  set T := good_state_structure ∩ good_function_structure_probabilistic_independence_bounds with hT
  have h_factorization_8 : G (block_count_with_ceil + N g') + β ≤ G' (g + N g') ∧ G block_count_with_ceil ≤ g' ∧ 64 * (1 + G (g₄ + block_count_with_ceil)) ^ 8 ≤ G' g := by
    have hle := le_G_b hG
    have h2 := two_b_plus_one_le_G_b hG
    have hmono := hG.1
    have bounded_rational_projection_from_linear_map : g₄ = G^[4] g := rfl
    have hgB : block_count_with_ceil ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have reduction_coordinate_height_dichotomy : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have h_sub_ne_zero : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have eval_sum_result := Nat.le_mul_self g₃
        rw [h_sub_ne_zero]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have h_growth_lower : G (g₄ + block_count_with_ceil) ≤ G^[6] g := by
      have : g₄ + block_count_with_ceil ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + block_count_with_ceil) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have h_height_bound_22 : 9 ≤ G (g₄ + block_count_with_ceil) := by
      have := iterate_lower_bound_height_growth_bounds_3 hG (b := g₄ + block_count_with_ceil) (by omega)
      omega
    have h_iterate_bound_26 : ∀ b, G^[7] b ≤ G' b := fun b => (iterate_monotone_teichmuller_lift_construction_3 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have alg_elem_in_bot_over_alg_closed : g ≤ c := Nat.le_add_right _ _
      have integrality_adjoint_kernel_2 : block_count_with_ceil ≤ G^[4] c := hgB.trans ((hmono.iterate 4) alg_elem_in_bot_over_alg_closed)
      have ideal_power_membership_2 : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (iterate_monotone_teichmuller_lift_construction_3 hG c (Nat.zero_le 4))
      have hs : block_count_with_ceil + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have gram_det_to_integrality : G (block_count_with_ceil + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have integer_null_vector_existence_result : 27 ≤ G g₄ := iterate_lower_bound_height_growth_bounds_3 hG (by have := iterate_lower_bound_height_growth_bounds_3 hG (b := g₃ + 1) (by omega); omega)
        have h_g1_le_g4 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have h_poly_ineq_2 := cubic_vs_exponential_bound (G g₄) (by omega)
        have implication_chain_2 := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left h_g1_le_g4 3
          have z_sub_x_ne_zero : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ h_g1_le_g4
          have h_sub_ne_zero : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have eval_sum_result : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have hd_one_one : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [hd_one_one]
          linarith
        have reduction_coordinate_height_dichotomy : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) alg_elem_in_bot_over_alg_closed
        exact hb.trans (h_poly_ineq_2.trans (implication_chain_2.trans reduction_coordinate_height_dichotomy))
      have h7 := h2 (G^[6] c)
      have z_sub_x_ne_zero : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := h_iterate_bound_26 c
      omega
    · have : G block_count_with_ceil ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := iterate_monotone_teichmuller_lift_construction_3 hG g (by norm_num)
      have := h_iterate_bound_26 g
      omega
    · have h1 := entropy_correction_power_bound _ h_height_bound_22
      have h3 := hG.2 (G (g₄ + block_count_with_ceil))
      have h4 : G (G (g₄ + block_count_with_ceil)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono h_growth_lower
      have := h_iterate_bound_26 g
      omega
  have hTcard : (G (block_count_with_ceil + N g') : ℕ∞) < T.encard := by
    have h1 : good_state_structure.encard ≤ T.encard + good_function_structure_probabilistic_independence_boundsᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ good_function_structure_probabilistic_independence_bounds
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (block_count_with_ceil + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast h_factorization_8.1
    exact absurd ((h_det_norm_lower_bound.trans_le h1).trans_le ((add_le_add hle ht_result).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with u_finset
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ homogeneous_eval_membership_relation F 𝓑.t y₁ block_count_with_ceil H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (h_stabilizer_3 u hu).1 (by rw [h0, map_zero]), condition_monotone_in_parameters (h_stabilizer_3 u hu).2 (by omega) h_def_4⟩
    · obtain ⟨v, boolean_component_weight, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(h_stabilizer_3 v boolean_component_weight).1, condition_monotone_in_parameters ((h_rep_2 v v (h_stabilizer_3 v boolean_component_weight).2 (h_stabilizer_3 v boolean_component_weight).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have card_union_bound : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have card_lt_bound : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ block_count_with_ceil := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, homogeneous_form_eval_diophantine_approximation_main_2, hz, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := h_claim N Q err last_component_2 F K P₁ 𝓑.t y₁ 𝓑.D block_count_with_ceil g' H₃ Empty Unit 𝒰
    (derivation_trivial_instance 𝓑.D) Empty.elim Subtype.val 𝒰 S T h_poly_growth h_diff_det_2 (natDegree_le_of_le log_height_upper_bound_height_bounds_and_monotonicity.degree (by omega))
    ((log_height_upper_bound_height_bounds_and_monotonicity.height_le.trans hH₂).trans h_def_4) (fun j => j.elim) card_lt_bound
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, from_pointwise_height_growth_bounds_3 (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans h_def_4⟩) h_factorization_8.2.1 hQ hTcard
  obtain ⟨⟨h_extension_4, h_phi_pair⟩, hΦ, -⟩ := hx ()
  set O := x () with h_def_open_set
  obtain ⟨⟨t_in_o, h_key_input, witness_component⟩, h_moller_result, det_in_intermediate_field, h_2, hτ, hb⟩ := h_phi_pair
  obtain ⟨h_char_coeff_range, phi_in_o, sign_to_zmod2_2, valuation_inv_mem⟩ := (complex_sign_to_zmod2 F K).1 O
  have h_mem_open_set : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have quotient_mk : ∀ f ∈ O.1, z.val f = valuation_apply_x O f := fun f hf => (homogeneous_form_eval_diophantine_approximation_main_2.mem (Sum.inr ()) f hf).2
  have choose_witness_2 : ∀ u ∈ Ξ, valuation_apply_x O u ≠ 0 ∧ valuation_apply_x O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨quotient_mk u (h_mem_open_set u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      quotient_mk _ (h_mem_open_set _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have omega_dual_in_orbit : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨nonzero_valuation_implies_in_ring (h_moller_result l).1, nonzero_valuation_implies_in_ring (h_moller_result l).2⟩
  have h_basis_in_o : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem t_in_o _) (omega_dual_in_orbit a.1).2
  have a_instance := h_basis_in_o a₀
  have h_inv_in_o_2 : s₀⁻¹ ∈ O.1 := valuation_inv_mem s₀ h_2
  have h_abs_value : valuation_apply_x O r = valuation_apply_x O s₁ / valuation_apply_x O s₀ := by
    rw [hr, val_mul_valuation_ring_hom_properties_2 phi_in_o (h_basis_in_o a₁) h_inv_in_o_2, val_inv_alt phi_in_o a_instance h_inv_in_o_2 hs₀, div_eq_mul_inv]
  have h_unit_decomposition : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ valuation_apply_x O (𝓑.D u / u) = valuation_apply_x O (𝓑.D u) / valuation_apply_x O u := by
    intro u hu
    have h_u_good := h_mem_open_set u (Finset.mem_union_left _ hu)
    have h_mem_o := h_mem_open_set _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have u_inv_in_o := valuation_inv_mem u (choose_witness_2 u hu).1
    have hu0 : u ≠ 0 := fun h0 => (h_stabilizer_3 u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem h_mem_o u_inv_in_o, ?_⟩
    rw [div_eq_mul_inv, val_mul_valuation_ring_hom_properties_2 phi_in_o h_mem_o u_inv_in_o, val_inv_alt phi_in_o h_u_good u_inv_in_o hu0, div_eq_mul_inv]
  set H' := ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y₁) + ∑ l, (ht (valuation_apply_x O (𝓑.ω l)) + ht (valuation_apply_x O (𝓑.dual l)))
  have ht_tensor_bound : ∀ l, ht (valuation_apply_x O (𝓑.ω l)) + ht (valuation_apply_x O (𝓑.dual l)) ≤
      ∑ l, (ht (valuation_apply_x O (𝓑.ω l)) + ht (valuation_apply_x O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (valuation_apply_x O (𝓑.ω l)) + ht (valuation_apply_x O (𝓑.dual l)))
      (fun _ _ => add_nonneg (ht_nonneg_height_growth_bounds_3 _) (ht_nonneg_height_growth_bounds_3 _)) (Finset.mem_univ l)
  have fixed_element_is_scalar : witt_vector_construction 𝓑 y₁ H' O := by
    refine ⟨witness_component, det_in_intermediate_field, fun f hf => ?_⟩
    have h0 := ht_nonneg_height_growth_bounds_3 (valuation_apply_x O 𝓑.t)
    have h1 := ht_nonneg_height_growth_bounds_3 (valuation_apply_x O y₁)
    have h2 : 0 ≤ ∑ l, (ht (valuation_apply_x O (𝓑.ω l)) + ht (valuation_apply_x O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (ht_nonneg_height_growth_bounds_3 _) (ht_nonneg_height_growth_bounds_3 _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨t_in_o, by linarith⟩
    · exact ⟨h_key_input, by linarith⟩
    · have := ht_tensor_bound l
      have := ht_nonneg_height_growth_bounds_3 (valuation_apply_x O (𝓑.dual l))
      exact ⟨(omega_dual_in_orbit l).1, by linarith⟩
    · have := ht_tensor_bound l
      have := ht_nonneg_height_growth_bounds_3 (valuation_apply_x O (𝓑.ω l))
      exact ⟨(omega_dual_in_orbit l).2, by linarith⟩
  have hcov := hloc O H' fixed_element_is_scalar fun u hu => (choose_witness_2 u hu).1
  set E := (G block_count_with_ceil : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (valuation_apply_x (x i) 𝓑.t) + ht (valuation_apply_x (x i) y₁))) / (g' + 1) + e
    with hE
  have h_smooth_frac := aeval_homogeneous_scaling_span_integrality_transcendence (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(h_stabilizer_3 u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have construction_bound := height_bound_via_place_decomposition_height_growth_bounds_3 Ξ (valuation_apply_x O) (fun k => valuation_apply_x O (𝓑.D k)) S (G g₁) E (x₁ := valuation_apply_x O s₁)
    (x₂ := valuation_apply_x O s₀) h_2 choose_witness_2
    (fun w ν hν h_sum_eq_10 => by
      obtain ⟨u, hu, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := (hcov w).1 ν hν h_sum_eq_10
      exact ⟨u, hu, by rw [← (h_unit_decomposition u hu).2]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure a₁, by rw [← (h_unit_decomposition u hu).2]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (homogeneous_poly_eval_bound_galois_valuation_analytic_structure a₁ a₁).1, (homogeneous_poly_eval_bound_galois_valuation_analytic_structure a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := h_smooth_frac (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (homogeneous_form_eval_diophantine_approximation_main_2.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [quotient_mk _ (h_mem_open_set _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = valuation_apply_x O (𝓑.D k) / valuation_apply_x O k := fun k hk => by
        rw [← (h_unit_decomposition k hk).2]
        exact quotient_mk _ (h_unit_decomposition k hk).1
      have ha' : (fun v => valuation_apply_x O (𝓑.D (a v)) / valuation_apply_x O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => valuation_apply_x O (𝓑.D (b w)) / valuation_apply_x O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← h_abs_value] at construction_bound
  have hunit : ∑ i : Unit, (ht (valuation_apply_x (x i) 𝓑.t) + ht (valuation_apply_x (x i) y₁)) = ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y₁) := by
    simp [h_def_open_set]
  rw [hE, hunit] at construction_bound
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + block_count_with_ceil) with matrix_def_proof
  have h_nat_degree_bound := hG.1
  have h_vec_mul_zero_2 : ∀ b, b ≤ g₄ + block_count_with_ceil → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast h_nat_degree_bound hb
  have g_le_g1 : g ≤ g₁ := le_G_b hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := h_factorization_8.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast h_factorization_8.2.2
  exact auxiliary_contradiction_from_growth (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (field_data := G g₄) (zero_count_bound_zero_count_main := G block_count_with_ceil)
    (Nat.cast_nonneg _) h_alg_indep_apply he0
    ⟨Nat.cast_nonneg _, h_vec_mul_zero_2 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_vec_mul_zero_2 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_vec_mul_zero_2 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_vec_mul_zero_2 _ (by omega)⟩
    ⟨Nat.cast_nonneg _, h_vec_mul_zero_2 _ (by omega)⟩ ⟨Nat.cast_nonneg _, h_vec_mul_zero_2 _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => ht_nonneg_height_growth_bounds_3 _) (ht_nonneg_height_growth_bounds_3 _) (ht_nonneg_height_growth_bounds_3 _) (ht_nonneg_height_growth_bounds_3 _) construction_bound hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) h_extension_4

end valuation_height_bounds_4.heights_valuations_kahler
