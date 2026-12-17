module

public import Proofs.independence_bound
public import Proofs.approx_denominator_lifting
public import Proofs.rat_point_height_bound
public import Proofs.bounded_length_decomposition
public import Proofs.bilinear_form_norm_bound
public import Proofs.log_quadratic_bounds
public import Proofs.log_exp_growth_bounds
public import Proofs.analytic_inequality
public import Proofs.analytic_inequality_bounds
public import Proofs.rat_integral_functional

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_bounded_approximation_element : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ), entropy_admissibility h supported_by_K_only m0 →
    ∀ (p : place_type_measure_minkowski_constructions L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, norm_from_origin (proj_onto_set (ℓ i).1) ≤ o ∧ norm_from_origin (proj_onto_set (ℓ i).2) ≤ o) →
      (∀ i, norm_from_origin (ℓ i).1 ≤ ρ / 2 ∧ norm_from_origin (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → supported_by_K_only ≤ Real.exp E →
      ∃ U : mirror_pair_structure h p ℓ A ρ o, U.s.edge_length ≤ Real.exp (E ^ c₀ * c₀) ∧ U.weak_weight_structure (c₀ * supported_by_K_only * ρ ^ 2 * o) := by
  classical
  obtain ⟨galois_ring_of_integers, implication_chain, hbc⟩ := analytic_inequality_bounds.exists_constant_for_rat_point_bound (L := L)
  obtain ⟨c, hc, h_factorization_6⟩ := analytic_inequality_bounds.exp_growth_bound_analytic_inequality_bounds 152 (10 ^ 30 * galois_ring_of_integers) 69 (by norm_num) (by nlinarith)
  refine ⟨max c 300, le_trans hc (le_max_left _ _), ?_⟩
  intro h supported_by_K_only m0 hL p ι _ ℓ A R B ρ o E hA hρ ho log_height_bound_4 log_height_rational_bound hpr hℓ hE hι hR hB h_le_sup_left jacobian_criterion_eq_ghost h_elim_le_n supported_hypothesis
  obtain ⟨K, hK, h_bounded_height_2⟩ := h_factorization_6 E hE
  set G : ℝ := Real.exp E with h_zero_2
  have h_derivation_bounds : 7 ≤ G := analytic_inequality_bounds.exp_lower_bound_at_two hE
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have supported_by_k_3 : 100 ≤ supported_by_K_only := hL.hundred
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h_inv_le_o : G⁻¹ ≤ o := (inv_le_comm₀ ho h_min_spec).mp h_elim_le_n
  have h_pow_bound_13 : ρ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  set r' : ℝ := 4 * G ^ 7 with hr'
  have h_scaling_bound : 1 ≤ r' := by have : 1 ≤ G ^ 7 := one_le_pow₀ wronskian_valuation_bounds_2; linarith
  set growth_bound_schwarz : ℝ := 2 * K * r' with h_support_finite_3
  set intermediate_field_witness : ℝ := (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ with hδ1
  set w : ℝ := h.normalized_log_norm_field_ext_galois_submodule p with hw
  have hw0 : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_integrality_bounded : 0 ≤ growth_bound_schwarz := mul_nonneg (by positivity) (by linarith)
  have hden : 1 ≤ 1 + w * growth_bound_schwarz := le_add_of_nonneg_right (mul_nonneg hw0 h_integrality_bounded)
  set δ : ℝ := intermediate_field_witness / (1 + w * growth_bound_schwarz) with hδ
  set κ : ℝ := (A : ℝ) * δ * r' with hκ
  have h_inv_pos_2 : 0 < intermediate_field_witness := inv_pos.mpr (mul_pos (by positivity) (pow_pos h_min_spec 80))
  have h_delta_2 : 0 < δ := div_pos h_inv_pos_2 (by linarith)
  have h_delta_le : δ ≤ intermediate_field_witness := div_le_self h_inv_pos_2.le hden
  obtain ⟨h_nonneg_expression, h_kappa_4, h_j_bound_2, h_eventually_2, h_fourth_5, -⟩ :=
    analytic_inequality_bounds.kappa_and_delta_bounds (K := K) h_derivation_bounds hA' h_le_sup_left hδ1 h_delta_2.le h_delta_le hκ
  have h_val_int_delta : δ ≤ o := h_delta_le.trans (h_eventually_2.trans h_inv_le_o)
  have delta_le_one_2 : δ ≤ 1 := h_delta_le.trans h_fourth_5
  set R₁ : ℝ := max R 1 with h_r1_def_2
  set positive_dot_set : ℝ := max B 0 with d_pow_d_pos
  set R' : ℝ := supported_by_K_only * R₁ with r'_def_2
  set germ_at_zero : ℝ := positive_dot_set + R' * Real.log (2 * R' * (1 + w * growth_bound_schwarz) / intermediate_field_witness) with h_m_bound
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le (by linarith) hR₁
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * R' * (1 + w * growth_bound_schwarz) / intermediate_field_witness) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_inv_pos_2]
    have h2 : 1 ≤ 2 * R' * (1 + w * growth_bound_schwarz) :=
      one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 * R' by linarith) hden
    linarith
  have h_nonneg : 0 ≤ germ_at_zero := by
    have : 0 ≤ positive_dot_set := le_max_right _ _
    exact add_nonneg this (mul_nonneg (by linarith) h_log_nonneg_59)
  obtain ⟨mirror_pair_fn, I₀, θ, h_siegel_exists, h_theta_rho_pos, h_n_component, weighted_monomial_function⟩ : ∃ (mirror_pair_fn : ι → h.W.M.F × h.W.M.F) (I₀ : Finset pair_index_type_entropy_decomposition_determinant) (θ : ℝ),
      0 < θ ∧ θ ≤ ρ ∧ θ ≤ 4 * supported_by_K_only * o ∧ ∀ i,
        (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ (mirror_pair_fn i).1 ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ (mirror_pair_fn i).2) ∧
        (h.IsRat (mirror_pair_fn i).1 R' germ_at_zero ∧ h.IsRat (mirror_pair_fn i).2 R' germ_at_zero) ∧
        (o + dist (mirror_pair_fn i).1 (ℓ i).1 ≤ θ ∧ o + dist (mirror_pair_fn i).2 (ℓ i).2 ≤ θ) ∧
        (norm_from_origin (mirror_pair_fn i).1 ≤ ρ ∧ norm_from_origin (mirror_pair_fn i).2 ≤ ρ) ∧
        (norm_from_origin (proj_onto_set (mirror_pair_fn i).1) ≤ δ ∧ norm_from_origin (proj_onto_set (mirror_pair_fn i).2) ≤ δ) := by
    have hn : ∀ x y : h.W.M.F, norm_from_origin x ≤ dist x y + norm_from_origin y := fun x y => dist_triangle x y 0
    have co_intertwining : 100 * o ≤ supported_by_K_only * o := mul_le_mul_of_nonneg_right supported_by_k_3 ho.le
    by_cases cone_satisfaction : 2 * (supported_by_K_only + 2) * o ≤ ρ
    · obtain ⟨mirror_pair_fn, I₀, hrec⟩ := rational_approximation_existence_approximation_and_galois_module_lifting hL ℓ (R := R₁) (B := positive_dot_set) (o := o) hR₁ h_delta_2 delta_le_one_2
        (fun i => ⟨(log_height_rational_bound i).1.mono (le_max_left _ _) (le_max_left _ _),
          (log_height_rational_bound i).2.mono (le_max_left _ _) (le_max_left _ _)⟩) hpr
      have nonvanishing_log_representation : supported_by_K_only * R₁ * Real.log (2 * R₁ / δ) ≤ R' * Real.log (2 * R' * (1 + w * growth_bound_schwarz) / intermediate_field_witness) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.log_le_log (div_pos (by linarith) h_delta_2)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ h_inv_pos_2.le
        have : R₁ ≤ R' := le_mul_of_one_le_left (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨mirror_pair_fn, I₀, (supported_by_K_only + 2) * o, mul_pos (by linarith only [supported_by_k_3]) ho, by linarith only [cone_satisfaction, co_intertwining, ho],
        by linarith only [co_intertwining, ho], fun i => ?_⟩
      obtain ⟨hlv, ⟨hr1, norm_inv_two_real_le_one⟩, ⟨moller_column_decomposition, modular_difference_expression_derivative⟩, ⟨hp1, hp2⟩⟩ := hrec i
      have hB1 : positive_dot_set + supported_by_K_only * R₁ * Real.log (2 * R₁ / δ) ≤ germ_at_zero := by rw [h_m_bound]; linarith only [nonvanishing_log_representation]
      have h_matrix_eq : supported_by_K_only * R₁ ≤ R' := le_of_eq r'_def_2.symm
      refine ⟨hlv, ⟨hr1.mono h_matrix_eq hB1, norm_inv_two_real_le_one.mono h_matrix_eq hB1⟩,
        ⟨by linarith only [moller_column_decomposition, h_val_int_delta], by linarith only [modular_difference_expression_derivative, h_val_int_delta]⟩, ⟨?_, ?_⟩, ⟨hp1, hp2⟩⟩
      · have := hn (mirror_pair_fn i).1 (ℓ i).1
        linarith only [this, moller_column_decomposition, (hℓ i).1, h_val_int_delta, cone_satisfaction, ho, co_intertwining]
      · have := hn (mirror_pair_fn i).2 (ℓ i).2
        linarith only [this, modular_difference_expression_derivative, (hℓ i).2, h_val_int_delta, cone_satisfaction, ho, co_intertwining]
    · push_neg at cone_satisfaction
      have h0 : h.IsRat (0 : h.W.M.F) R' germ_at_zero := Ext.IsRat.zero_2.mono (by linarith only [hR']) h_nonneg
      have h_last_bound_3 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (∅ : Finset pair_index_type_entropy_decomposition_determinant) (0 : h.W.M.F) := fun g _ _ _ => h.W.action_fixes_zero g
      have rho_zero_eq : o ≤ ρ / 2 := by
        have : ρ⁻¹ ≤ ρ / 2 := by linarith only [h_pow_bound_13, hρ]
        linarith only [this, log_height_bound_4]
      refine ⟨fun _ => (0, 0), ∅, o + ρ / 2, by linarith only [ho, hρ], by linarith only [rho_zero_eq],
        by linarith only [cone_satisfaction, co_intertwining, ho], fun i => ?_⟩
      have hd : ∀ y : h.W.M.F, dist 0 y = norm_from_origin y := fun y => dist_comm 0 y
      refine ⟨⟨h_last_bound_3, h_last_bound_3⟩, ⟨h0, h0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [hd]; linarith only [(hℓ i).1]
      · simp only [hd]; linarith only [(hℓ i).2]
      · simp only [norm_zero_normed_cone_structure_3]; linarith only [hρ]
      · simp only [norm_zero_normed_cone_structure_3]; linarith only [hρ]
      · rw [analytic_inequality_bounds.norm_of_zero_is_zero_analytic_inequality_bounds]; exact h_delta_2.le
      · rw [analytic_inequality_bounds.norm_of_zero_is_zero_analytic_inequality_bounds]; exact h_delta_2.le
  have h_weighted_monomial := fun i => (weighted_monomial_function i).1
  have monic_root_height_bound := fun i => (weighted_monomial_function i).2.1
  have box_extension_bound := fun i => (weighted_monomial_function i).2.2.1
  have hnm := fun i => (weighted_monomial_function i).2.2.2.1
  have hp0 := fun i => (weighted_monomial_function i).2.2.2.2
  set φ := (construct_from_ext h.toExt).φ with hφ
  obtain ⟨g, hg⟩ := (construct_from_ext h.toExt).spec I₀
  have hφ1 : ∀ i, φ (mirror_pair_fn i).1 = g • (mirror_pair_fn i).1 := fun i => hg _ (h_weighted_monomial i).1
  have hφ2 : ∀ i, φ (mirror_pair_fn i).2 = g • (mirror_pair_fn i).2 := fun i => hg _ (h_weighted_monomial i).2
  have hgn : ∀ x : h.W.M.F, norm_from_origin (g • x) = norm_from_origin x := fun x => by
    have h1 := _root_.dist_smul g x (0 : h.W.M.F)
    have h2 : g • (0 : h.W.M.F) = 0 := h.W.action_fixes_zero g
    rw [h2] at h1
    exact h1
  have hc1 : ∀ i, is_zero_element (φ (mirror_pair_fn i).1) := fun i => by rw [hφ1]; exact ((monic_root_height_bound i).1.cyclic_permutation g).mean
  have norm_inv_two_complex_le_one : ∀ i, is_zero_element (φ (mirror_pair_fn i).2) := fun i => by rw [hφ2]; exact ((monic_root_height_bound i).2.cyclic_permutation g).mean
  have hn1 : ∀ i, norm_from_origin (φ (mirror_pair_fn i).1) ≤ ρ := fun i => by rw [hφ1, hgn]; exact (hnm i).1
  have hn2 : ∀ i, norm_from_origin (φ (mirror_pair_fn i).2) ≤ ρ := fun i => by rw [hφ2, hgn]; exact (hnm i).2
  have hb2 : ∀ i, is_regular_point (A • φ (mirror_pair_fn i).2) := fun i => by
    rw [hφ2]; exact ⟨A * R', ((monic_root_height_bound i).2.cyclic_permutation g).range.smul A⟩
  set Y : Finset h.W.M.F := (Finset.univ.image fun i => φ (mirror_pair_fn i).1) ∪
    (Finset.univ.image fun i => A • φ (mirror_pair_fn i).2) ∪ {0} with h_y_def_4
  set well_typed_assignment : Finset (h.W.M.F × h.W.M.F) :=
    (Finset.univ.image fun i => (φ (mirror_pair_fn i).1, A • φ (mirror_pair_fn i).2)) ∪
      (Finset.univ.image fun i => (φ (mirror_pair_fn i).1, (0 : h.W.M.F))) with h_image
  have h_y_exists_3 : ∀ y ∈ Y, (∃ i, y = φ (mirror_pair_fn i).1) ∨ (∃ i, y = A • φ (mirror_pair_fn i).2) ∨ y = 0 := by
    intro y hy
    rw [h_y_def_4] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have p_mem_prime : ∀ q ∈ well_typed_assignment, ∃ i, q = (φ (mirror_pair_fn i).1, A • φ (mirror_pair_fn i).2) ∨ q = (φ (mirror_pair_fn i).1, 0) := by
    intro q hq
    rw [h_image] at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have h_r_bound_le_qy : ∀ i, φ (mirror_pair_fn i).1 ∈ Y := fun i => by
    rw [h_y_def_4]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => φ (mirror_pair_fn i).1) (Finset.mem_univ i)))
  have h_bound_plus_kappa : ∀ i, A • φ (mirror_pair_fn i).2 ∈ Y := fun i => by
    rw [h_y_def_4]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => A • φ (mirror_pair_fn i).2) (Finset.mem_univ i)))
  have log_height_nonneg : (0 : h.W.M.F) ∈ Y := by
    rw [h_y_def_4]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hP1 : ∀ i, (φ (mirror_pair_fn i).1, A • φ (mirror_pair_fn i).2) ∈ well_typed_assignment := fun i => by
    rw [h_image]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (φ (mirror_pair_fn i).1, A • φ (mirror_pair_fn i).2)) (Finset.mem_univ i))
  have hP2 : ∀ i, (φ (mirror_pair_fn i).1, (0 : h.W.M.F)) ∈ well_typed_assignment := fun i => by
    rw [h_image]
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (φ (mirror_pair_fn i).1, (0 : h.W.M.F))) (Finset.mem_univ i))
  have h_continuous_ext : (Y.card : ℝ) ≤ 4 * G := by
    have h1 : Y.card ≤ Fintype.card ι + Fintype.card ι + 1 := by
      rw [h_y_def_4]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans Finset.card_univ.le)
          (Finset.card_image_le.trans Finset.card_univ.le))) (Finset.card_singleton _).le)
    have h2 : (Y.card : ℝ) ≤ Fintype.card ι + Fintype.card ι + 1 := by exact_mod_cast h1
    linarith only [h2, hι, wronskian_valuation_bounds_2]
  have hPc : (well_typed_assignment.card : ℝ) ≤ 4 * G := by
    have h1 : well_typed_assignment.card ≤ Fintype.card ι + Fintype.card ι := by
      rw [h_image]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans Finset.card_univ.le))
    have h2 : (well_typed_assignment.card : ℝ) ≤ Fintype.card ι + Fintype.card ι := by exact_mod_cast h1
    linarith only [h2, hι, wronskian_valuation_bounds_2]
  have h_iso : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_choice_8 : (A : ℝ) * ρ ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul h_le_sup_left jacobian_criterion_eq_ghost (by linarith only [hρ]) h_min_spec.le
  have computable_enom_result : good_pair_set_condition Y well_typed_assignment (2 * G ^ 2) := by
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · rcases h_y_exists_3 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · exact ⟨hc1 i, by linarith only [hn1 i, jacobian_criterion_eq_ghost, h_iso, h_min_spec]⟩
      · refine ⟨retraction_structure.scalar_mul_preserves_regular (norm_inv_two_complex_le_one i) A, ?_⟩
        rw [norm_smul_nnreal]
        have := mul_le_mul_of_nonneg_left (hn2 i) A.coe_nonneg
        linarith only [this, h_choice_8, h_iso, h_min_spec]
      · exact ⟨step_function_structure_entropy_decomposition_determinant.F_map_mean_zero, by rw [norm_zero_normed_cone_structure_3]; positivity⟩
    · obtain ⟨i, rfl | rfl⟩ := p_mem_prime q hq
      · exact ⟨h_r_bound_le_qy i, h_bound_plus_kappa i, hb2 i⟩
      · exact ⟨h_r_bound_le_qy i, log_height_nonneg, ⟨0, (Ext.IsRat.zero_2 (h := h.toExt)).range⟩⟩
  have hadm : approximation_set_condition Y r' κ (bounded_admissible_set h.toExt r') := by
    intro z hz
    obtain ⟨coeff_complex_height_bound, hzb, h_z_eq_neg_sum, J, left_kernel_of_one_minus_eps, hzJ⟩ := hz
    refine ⟨coeff_complex_height_bound, hzb, h_z_eq_neg_sum, fun y hy => ?_⟩
    have norm_nonneg_z : 0 ≤ norm_from_origin z := norm_nonneg_normed_cone_structure_3 z
    have hip : ∀ x : h.W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ x → norm_from_origin (proj_onto_set x) ≤ δ → |inner_product_form (φ x) z| ≤ δ * r' :=
      fun x hx hpx => (analytic_inequality_bounds.bilinear_form_bound_analytic_inequality_bounds h.toExt hx left_kernel_of_one_minus_eps hzJ).trans
        (mul_le_mul hpx h_z_eq_neg_sum norm_nonneg_z h_delta_2.le)
    have hκ' : δ * r' ≤ κ := by
      rw [hκ, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h_delta_2.le (by linarith only [h_scaling_bound])) hA'
    rcases h_y_exists_3 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hip _ (h_weighted_monomial i).1 (hp0 i).1).trans hκ'
    · rw [inner_smul_left_nnreal, abs_mul, abs_of_nonneg A.coe_nonneg, hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hip _ (h_weighted_monomial i).2 (hp0 i).2) A.coe_nonneg
    · rw [zero_cone_shift_subtraction_properties, abs_zero]; exact h_nonneg_expression
  set H₀ : ℝ := 10 ^ 4 * galois_ring_of_integers * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_mem_ideal
  set H : ℝ := 10 ^ 4 * galois_ring_of_integers * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with h_height_def
  have valuation_compat_3 : 0 ≤ 10 ^ 4 * galois_ring_of_integers := mul_nonneg (by norm_num) (by linarith only [implication_chain])
  have h_h0_nonneg : 0 ≤ H₀ := mul_nonneg (mul_nonneg valuation_compat_3 (pow_nonneg h_min_spec.le 6)) (sq_nonneg _)
  have h_zero_le_h : H₀ ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) valuation_compat_3)
      (sq_nonneg _)
  have h_alg_indep_apply : 0 ≤ H := h_h0_nonneg.trans h_zero_le_h
  have h_subgroup_le : (A : ℝ) * H₀ ≤ H := by
    have h1 : G * H₀ = H := by rw [h_mem_ideal, h_height_def]; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_right h_le_sup_left h_h0_nonneg
  have r_le_g_sq : R' ≤ G ^ 2 := by
    rw [r'_def_2, pow_two]; exact mul_le_mul supported_hypothesis (max_le hR wronskian_valuation_bounds_2) (by linarith only [hR₁]) h_min_spec.le
  have positive_dot_set_nonneg : (0 : ℝ) ≤ positive_dot_set := le_max_right B 0
  have h_dot_set_le : positive_dot_set ≤ G := max_le hB h_min_spec.le
  have h_second_component_8 : ∀ s : galois_descent_data_galois_descent_heights h p, s.edge_length ≤ growth_bound_schwarz → ∀ x : h.W.M.F, h.IsRat x R' germ_at_zero → norm_from_origin (proj_onto_set x) ≤ δ →
      (h.pair_equiv_fin_mul p).b (φ x) s.def_height_bounds_and_constructions_3 ≤ H₀ := by
    intro s hs x hx hpx
    have h_state : norm_from_origin (proj_onto_set x) * (1 + w * growth_bound_schwarz) ≤ intermediate_field_witness := by
      rw [hδ, le_div_iff₀ (by linarith only [hden])] at hpx; exact hpx
    have h1 := hbc h supported_by_K_only m0 hL p s x R' positive_dot_set growth_bound_schwarz intermediate_field_witness hR' h_inv_pos_2 h_fourth_5 hs hx h_state
    rw [max_eq_left positive_dot_set_nonneg] at h1
    exact h1.trans (analytic_inequality_bounds.main_polynomial_inequality h_zero_2.symm hE implication_chain (by linarith only [supported_by_k_3]) supported_hypothesis hR' r_le_g_sq positive_dot_set_nonneg h_dot_set_le)
  have h_ne_zero_4 : 0 ≤ r' := by linarith only [h_scaling_bound]
  have hbound : ∀ n ∈ (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).reachable_set_iterate (bounded_admissible_set h.toExt r') filtration_data_field_galois_approximation.o (2 * K),
      ∀ y ∈ Y, (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).b y n ≤ H := by
    intro n hn y hy
    obtain ⟨s, hsn, -, group_action_jet_smoothness, -⟩ := galois_descent_data_galois_descent_heights.exists_bounded_length_decomposition h_ne_zero_4 (fun z hz => hz) hn
    subst hsn
    have hsL : s.edge_length ≤ growth_bound_schwarz := by
      have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [this] at group_action_jet_smoothness; exact group_action_jet_smoothness
    have hvol : s.def_height_bounds_and_constructions_3 ∈ zero_locus_set (h.block_diagonal_matrix_house_bound_infrastructure p) := s.grid_endpoint_in_set.1
    show (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.b y s.def_height_bounds_and_constructions_3 ≤ H
    rcases h_y_exists_3 y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (h_second_component_8 s hsL _ (monic_root_height_bound i).1 (hp0 i).1).trans h_zero_le_h
    · rw [busemann_positive_homogeneity hvol A (norm_inv_two_complex_le_one i)]
      exact (mul_le_mul_of_nonneg_left (h_second_component_8 s hsL _ (monic_root_height_bound i).2 (hp0 i).2) A.coe_nonneg).trans h_subgroup_le
    · rw [busemann_at_zero hvol]; exact h_alg_indep_apply
  have corollary_Q : ∀ y ∈ Y, (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).b y filtration_data_field_galois_approximation.o = 0 :=
    fun y _ => theory_with_continuous_lub.b_at_origin_is_zero (v := (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul) y
  obtain ⟨h_log_height_nonneg_4, h_scaled_bounds⟩ := analytic_inequality_bounds.scaled_expression_bounds (K := K) h_derivation_bounds implication_chain h_height_def
  have hK2 : (152 : ℝ) * (4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4) ^
      (152 : ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h_log_height_nonneg_4 h_scaled_bounds (by norm_num)) (by norm_num)).trans hK
  have hK1 := analytic_inequality_bounds.kappa_power_product_bound h_log_height_nonneg_4 h_nonneg_expression h_kappa_4 hK2
  have term_pfijol : 1 ≤ G ^ 2 := one_le_pow₀ wronskian_valuation_bounds_2
  have hε0 : 0 < (100 * G ^ 3)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos h_min_spec 3))
  have epsilon_minus_one_mem : (100 * G ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have := one_le_pow₀ (n := 3) wronskian_valuation_bounds_2
    linarith only [this]
  have he0 : 0 < (10 ^ 6 * G ^ 13)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos h_min_spec 13))) 4
  obtain ⟨Λ, hΛ, hst⟩ := retraction_structure.descent_convergence_with_explicit_constant (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)) filtration_data_field_galois_approximation.o Y well_typed_assignment
    (bounded_admissible_set h.toExt r') (4 * G) (2 * G ^ 2) r' H (100 * G ^ 3)⁻¹ ((10 ^ 6 * G ^ 13)⁻¹ ^ 4) κ K
    origin_in_set_B computable_enom_result h_continuous_ext hPc hadm hbound corollary_Q (by linarith only [wronskian_valuation_bounds_2]) (by linarith only [term_pfijol])
    h_scaling_bound h_alg_indep_apply hε0 epsilon_minus_one_mem he0 (analytic_inequality_bounds.linear_log_cubic_bound h_derivation_bounds) h_nonneg_expression hK1 hK2
  obtain ⟨s, h_exists_mem, -, group_action_jet_smoothness, -⟩ := galois_descent_data_galois_descent_heights.exists_bounded_length_decomposition h_ne_zero_4 (fun z hz => hz) hΛ
  have hsL : s.edge_length ≤ growth_bound_schwarz := by
    have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    rw [this] at group_action_jet_smoothness; exact group_action_jet_smoothness
  have h_theta_bound_3 : ρ + θ ≤ 2 * G := by linarith only [h_theta_rho_pos, jacobian_criterion_eq_ghost]
  have h_pow_le_pow_57 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  refine ⟨{
      mirror_pair_fn := mirror_pair_fn, I₀ := I₀, line_condition := h_weighted_monomial, θ := θ, h_theta_pos := h_siegel_exists, Z_satisfies_relation := box_extension_bound, norm_le := hnm,
      s := s, Y := Y, well_typed_assignment := well_typed_assignment, mem := fun i => ⟨h_r_bound_le_qy i, h_bound_plus_kappa i, hP1 i, hP2 i⟩,
      e := (10 ^ 6 * G ^ 13)⁻¹ ^ 4, ε := (100 * G ^ 3)⁻¹, κ := κ, r := 2 * G ^ 2, r' := r',
      t := ⟨G ^ 6, by positivity⟩, tree_weight_function := computable_enom_result, adm := hadm,
      u_range_countable := by rw [h_exists_mem]; exact hst, kappa_nonneg := h_nonneg_expression, linear_log_cubic_bound := ?_, good_regime_t_positive := ?_, neighborhood_ordering_transitivity := ?_,
      bound_A_jR_ge_R := hA, ack_bound_by_iterate_bounded_complex_field_properties := ?_, one_le := h_scaling_bound
    }, ?_, ?_⟩
  · refine h_j_bound_2.trans (pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ ?_))
    have := one_le_pow₀ (n := 9) wronskian_valuation_bounds_2
    linarith only [this]
  · exact NNReal.coe_pos.mp (pow_pos h_min_spec 6)
  · show G ^ 6 * (ρ + θ) ≤ r'
    have h1 := mul_le_mul_of_nonneg_left h_theta_bound_3 (pow_nonneg h_min_spec.le 6)
    have h2 : G ^ 6 * (2 * G) = 2 * G ^ 7 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg h_min_spec.le 7
    rw [hr']; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul h_le_sup_left h_theta_bound_3 (by linarith only [h_siegel_exists, hρ]) h_min_spec.le
    have h2 : G * (2 * G) = 2 * G ^ 2 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg h_min_spec.le 7
    rw [hr']; linarith only [h1, h2, h_pow_le_pow_57, h3]
  · exact analytic_inequality_bounds.support_exponent_le_of_norm_le_pow h_zero_2.symm hE implication_chain hc (le_max_left _ _) hsL h_bounded_height_2
  · obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, choice_complex_product_le, le_two_pow_T, poly_struct_invariance⟩ := analytic_inequality_bounds.analytic_inequality_under_constraints (c := max c 300) h_derivation_bounds hA' h_le_sup_left hρ jacobian_criterion_eq_ghost ho h_inv_le_o log_height_bound_4
      supported_by_k_3 h_siegel_exists h_theta_rho_pos h_n_component he0.le h_nonneg_expression h_j_bound_2 (le_max_right _ _)
    exact ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T, choice_complex_product_le, le_two_pow_T, poly_struct_invariance⟩

end spectral_character_approximation.matroid_extension
