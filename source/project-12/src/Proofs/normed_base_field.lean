import Proofs.eighth_power_conjecture_variants
import Proofs.diophantine_valuation_decomp

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

theorem element_in_image_of_embedding.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t] {c : unit_ball_subring_valuation_derivation_core K t} (h : element_in_image_of_embedding c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ cross_pair_norm c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [cross_pair_norm, e, approximation_norm_of_embedding]⟩

theorem one_instance_exists : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  haveI := hR.field_is
  obtain ⟨C, hx, hz, -⟩ := hR.exists_constants_matching_data h2
  have s1 : element_a2_minus_one a = (C.z - 1 : unit_ball_subring_valuation_derivation_core K (a 1)) := by rw [element_a2_minus_one, ← hz]; rfl
  have s2 : element_a0_minus_a1 a = (C.x - twentieth_root_of_J K (a 1) : unit_ball_subring_valuation_derivation_core K (a 1)) := by rw [element_a0_minus_a1, ← hx]; rfl
  obtain ⟨μ, h_homogeneous_dynamics, hμ⟩ := exists_unit_with_max_valuation (C.z - 1) (C.x - twentieth_root_of_J K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have max_val_second_pair := (le_max_right _ _).trans hμ.ge
  have implication_chain_2 : cross_pair_norm (2 : unit_ball_subring_valuation_derivation_core K (a 1)) < cross_pair_norm (μ ^ 4) := by
    rw [C.norm_of_two_eq_half, norm_pow_valuation_derivation_core, ← pow_one (1 / 2 : ℝ), ← power_identity_half (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (function_positivity _).le four_ne_zero
    · rw [s1]; exact Le_implies_valuation_le (m1.trans b)
    · rw [s2]; exact Le_implies_valuation_le (max_val_second_pair.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.index_shift_fn h_homogeneous_dynamics implication_chain_2.le m1 max_val_second_pair
  have homogeneous_dynamical_system := N.homogeneous_dynamical_system
  have hφ : cross_pair_norm φ < 1 := by
    have := (h_homogeneous_dynamics.pow 4).valuation_lt_of_unit_mul ((congrArg cross_pair_norm N.two.symm).trans_lt implication_chain_2)
    rw [norm_pow_valuation_derivation_core] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have derivation_pair_in_closure : C.z - 1 = μ * b := by linear_combination N.hz
  have total_scale : C.x - twentieth_root_of_J K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [derivation_pair_in_closure] at s1 hμ
  rw [total_scale] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, element_in_image_of_embedding n ∧ cross_pair_norm (μ * b - n * (1 + twentieth_root_of_J K (a 1))) < 1 ∧
      (n = 0 ∧ cross_pair_norm μ < 1 ∨ cross_pair_norm n = 1 ∧ cross_pair_norm (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨unit_ball_embedding v v1.le, unit_ball_embedding_is_integral _ _, v3.valuation_lt_r h2 one_pos, Or.inr ⟨(norm_of_unit_ball_embedding _ _).trans v1, ?_⟩⟩
      have e : cross_pair_norm (unit_ball_embedding v v1.le - 1 : unit_ball_subring_valuation_derivation_core K (a 1)) = 1 := by
        rw [← approximation_norm_of_embedding (t := a 1), map_sub, map_one] at v2; exact v2
      refine (valuation_eq_of_sub_lt ?_).trans e
      rw [e, show 1 + unit_ball_embedding v v1.le - (unit_ball_embedding v v1.le - 1) = (2 : unit_ball_subring_valuation_derivation_core K (a 1)) by ring, C.norm_of_two_eq_half]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, element_in_image_of_embedding.zero_2, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.valuation_lt_r h2 one_pos) (d2.valuation_lt_r h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.valuation_lt_r h2 one_pos
  obtain ⟨hm, v, c, g, s, color_branch_selection, cc, cg, normed_field_to_absolute_value_eq_norm, matrix_dim, hs⟩ := N.one_2 hφ (fun h => (max_lt (h_homogeneous_dynamics.lower_tail_sup N.mu_is_nonzero h)
    (h_homogeneous_dynamics.lower_tail_sup N.mu_is_nonzero (valuation_add_lt_max h ((valuation_mul_le_left _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, moment_generating_function⟩ := (show element_in_image_of_embedding ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by cn).H_sq_root two_pos
  have hj : cross_pair_norm (j ^ 2 - v) < 1 := (congrArg cross_pair_norm (by rw [moment_generating_function]; ring)).trans_lt
    (valuation_sub_lt_max ((valuation_mul_le_left μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((valuation_mul_le_left φ (c + g)).trans_lt hφ))
  have excluded_index : cross_pair_norm j = 1 := by
    have := (valuation_eq_of_sub_lt (hj.trans_eq normed_field_to_absolute_value_eq_norm.symm)).trans normed_field_to_absolute_value_eq_norm
    rw [norm_pow_valuation_derivation_core] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg_valuation_derivation_core _) two_ne_zero).1 this
  obtain ⟨i, block_index_injection, -⟩ := multilinear_expansion_multilinear_expansion_and_weighted_bounds_2.factor_unit_valuation_le (g := 1) (norm_of_one.trans excluded_index.symm).le
  have perturbation_weight : cross_pair_norm (v - φ * (c + g)) = 1 := (valuation_eq_of_sub_lt (by
    rw [normed_field_to_absolute_value_eq_norm, sub_sub_cancel_left, norm_neg_eq_norm_valuation_derivation_core]; exact (valuation_mul_le_left _ _).trans_lt hφ)).trans normed_field_to_absolute_value_eq_norm
  have n1 : cross_pair_norm (μ * (v - φ * (c + g))) = cross_pair_norm μ := by rw [h_homogeneous_dynamics.valuation_mul_nonneg, perturbation_weight, mul_one]
  have norm_of_two_eq_half : cross_pair_norm (μ * φ * j) = cross_pair_norm (μ * φ) := by rw [(h_homogeneous_dynamics.mul homogeneous_dynamical_system).valuation_mul_nonneg, excluded_index, mul_one]
  obtain ⟨α, a1, a2⟩ := (show element_in_image_of_embedding (μ * φ ^ 2) by cn).val
  obtain ⟨v₁, g23_has_valuation_one, product_le_exponential⟩ := (show element_in_image_of_embedding (μ * (v - φ * (c + g))) by cn).val
  obtain ⟨v₂, c1, -⟩ := (show element_in_image_of_embedding (μ * (v - φ * g)) by cn).val
  obtain ⟨ρ, d1, d2⟩ := (show element_in_image_of_embedding (μ * φ * j) by cn).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : unit_ball_subring_valuation_derivation_core K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, implies_valuation_lt ?_, Le_implies_valuation_le ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (unit_ball_subring_valuation_derivation_core K (a 1)).subtype 2)
  · rw [← a2, ← product_le_exponential, n1]; exact h_homogeneous_dynamics.lower_tail_sup N.mu_is_nonzero ((congrArg cross_pair_norm (pow_two φ)).trans_lt ((valuation_mul_le_left _ _).trans_lt hφ))
  · rw [← product_le_exponential, n1]; exact hm
  · rw [← d2, norm_of_two_eq_half, ← approximation_norm_of_embedding (t := a 1), map_sub, ← g23_has_valuation_one, ← c1]
    exact (congrArg cross_pair_norm (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (valuation_mul_le_left _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← g23_has_valuation_one, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * moment_generating_function)
  · rw [s1, ← g23_has_valuation_one, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * twentieth_root_of_J K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * matrix_dim + μ * φ * s * block_index_injection)
  · exact (congrArg cross_pair_norm (show (i * s) ^ 2 - twentieth_root_of_J K (a 1) = i ^ 2 * (s ^ 2 - v * twentieth_root_of_J K (a 1) - (j ^ 2 - v) * twentieth_root_of_J K (a 1)) by
      linear_combination -(1 + j * i) * twentieth_root_of_J K (a 1) * block_index_injection)).trans_lt
      ((valuation_mul_le_right_valuation_derivation_core _ _).trans_lt (valuation_sub_lt_max hs ((valuation_mul_le_left _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, norm_of_two_eq_half]
    exact (congrArg cross_pair_norm (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (valuation_mul_le_left _ _)

end bounded_height_framework.valuation_derivation_core
