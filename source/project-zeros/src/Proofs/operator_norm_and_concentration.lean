module

public import Proofs.support_decomposition_orth
public import Proofs.bilinear_distance_bounds
public import Proofs.equivariant_lattice_pairing
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data.prime_element_operator_properties
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.dense_embedding_data.support_decomposition_orthogonality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem operator_homogeneity (t : ℝ≥0) (x : h.W.M.F) : S.residual_map (t • x) = t • S.residual_map x := S.res.commutes_with_smul t x

theorem norm_of_s_eq_norm (x : h.W.M.F) : norm_from_origin (S.residual_map x) = norm_from_origin x := (S.res.restriction_preserves_invariants x).2

theorem operator_nonexpansive (x x' : h.W.M.F) : dist (S.residual_map x) (S.residual_map x') ≤ dist x x' := S.res.dist_nonexpanding_under x x'

theorem operator_additive_error_bound (x x' : h.W.M.F) :
    dist (S.residual_map (x ⊞₂ x')) (S.residual_map x ⊞₂ S.residual_map x') ^ 2 ≤ 2 * (inner_product_form (S.residual_map x) (S.residual_map x') - inner_product_form x x') := by
  have := map_addition_error_bound S.res x x'
  rwa [step_function_structure_entropy_decomposition_determinant.proj_mul_sub (finite_strict_complete_distance.val_eq_M_val.trans S.res.top_val_eq_one_2), step_function_structure_entropy_decomposition_determinant.proj_mul_sub (finite_strict_complete_distance.val_eq_M_val.trans h.W.mass),
    (S.res.restriction_preserves_invariants x).1, (S.res.restriction_preserves_invariants x').1, sub_sub_sub_cancel_right] at this

theorem subadditivity_of_seminorm (x y : h.W.M.F) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have := op_lipschitz x y 0 0
  rwa [op_zero_right] at this

theorem invariant_vector_pairing {v : S.R.F} {g : equiv_relabeling_as_monodromy_matrix} (boolean_component_weight : g • v = v) (x : h.W.M.F) :
    inner_product_form v (S.residual_map (g • x)) = inner_product_form v (S.residual_map x) := by
  rw [projection_commutes_with_group_action S, ← smul_preserves_distance g v (S.residual_map x), boolean_component_weight]

theorem independent_concentration_bound {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (h_y_le_u_sq : (y, u) ∈ 𝒢) (h_13 : is_nonpositive_on_special_set y) {I I' : Finset pair_index_type_entropy_decomposition_determinant} (hd : Disjoint I I') (h_eq_integral_divisor : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y)
    (h_ideal_leq : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' z) (v : S.R.F) (h_matrix_inverse : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' v) (hz : z.step_mean = 0)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (sieve_card_bound : 2 * N * (norm_from_origin y + norm_from_origin z) ≤ ρ)
    (r_eq_aeval_ratio : approximable_within_error h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (h_witness_12 : approximable_within_error h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    inner_product_form (S.residual_map (y ⊞₂ z)) v ≤ inner_product_form (S.residual_map z) v + norm_from_origin v * (norm_from_origin y / √N + 4 * N * √(N * γ)) := by
  haveI := h.toExt.is_dense_field_ext
  obtain ⟨F⟩ := exists_power_r_divisors hd h_eq_integral_divisor
  set o := γ / (4 * N * ρ) with h_submodule_base_change
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ norm_from_origin y := dist_nonneg
  have norm_nonneg_z : 0 ≤ norm_from_origin z := dist_nonneg
  have cons_le_sum_pairs : 0 ≤ norm_from_origin v := dist_nonneg
  have hρ : 0 ≤ ρ := le_trans (by positivity) sieve_card_bound
  have ho : 0 ≤ o := by positivity
  have rho_zero_eq : ρ * o ≤ γ / 4 := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · rw [h_submodule_base_change, show ρ * (γ / (4 * N * ρ)) = γ / (4 * N) by field_simp [hpos.ne'] <;> ring]
      exact div_le_div_of_nonneg_left hγ (by norm_num) (by linarith)
  have norm_yt_bound : N * norm_from_origin y ≤ ρ / 2 := by nlinarith [mul_nonneg valuation_bound_submodule_2.le norm_nonneg_z]
  have hzρ : N * norm_from_origin z ≤ ρ / 2 := by nlinarith [mul_nonneg valuation_bound_submodule_2.le hy0]
  have h_intro_43 : choice_admissibility h.toExt ρ z := ⟨hz, by nlinarith [mul_le_mul_of_nonneg_right hN1 norm_nonneg_z]⟩
  have hr : ρ / (2 * N) ≤ ρ := div_le_self hρ (by linarith)
  have h_good_ring_4 : approximable_within_error h.toExt ρ o z := by
    obtain ⟨z₀, h1, h2⟩ := h_witness_12
    exact ⟨z₀, h1.mono hr, h2⟩
  have h_find_spec : ∀ n : ℕ, norm_from_origin (F.P n) ≤ n * norm_from_origin y := by
    intro n
    induction n with
    | zero => simp [decomposition_data_support_decomposition_orthogonality.P_zero_eq_zero, norm_from_origin]
    | succ n ih =>
      rw [decomposition_data_support_decomposition_orthogonality.P_succ_recurrence]
      calc norm_from_origin (F.P n ⊞₂ F.c n) ≤ norm_from_origin (F.P n) + norm_from_origin (F.c n) := subadditivity_of_seminorm _ _
        _ ≤ n * norm_from_origin y + norm_from_origin y := by rw [F.c_norm_eq_y_norm]; linarith
        _ = ((n + 1 : ℕ) : ℝ) * norm_from_origin y := by push_cast; ring
  have h_sieve_weight_2 : ∀ (n : ℕ) (t : ℝ≥0), (F.P n ⊞₂ t • z).step_mean = 0 := by
    intro n t
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (F.cone_construction_forms_cone h_13 n).1.step_mean, hz]; simp
  have h_j_bound_2 : ∀ (n : ℕ) (t : ℝ≥0), n ≤ N → (t : ℝ) ≤ N → choice_admissibility h.toExt ρ (F.P n ⊞₂ t • z) := by
    intro n t hn ht
    refine ⟨h_sieve_weight_2 n t, ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc norm_from_origin (F.P n ⊞₂ t • z) ≤ norm_from_origin (F.P n) + norm_from_origin (t • z) := subadditivity_of_seminorm _ _
      _ ≤ n * norm_from_origin y + t * norm_from_origin z := by rw [norm_smul_nnreal]; linarith [h_find_spec n]
      _ ≤ N * norm_from_origin y + N * norm_from_origin z := by
          nlinarith [mul_le_mul_of_nonneg_right hnN hy0, mul_le_mul_of_nonneg_right ht norm_nonneg_z]
      _ ≤ ρ := by linarith
  have h_taylor_bound : ∀ n : ℕ, n ≤ N → ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      inner_product_form (S.residual_map (F.P n ⊞₂ t • z)) (S.residual_map z) ≤ t * norm_from_origin z ^ 2 + n * (γ + 3 * ρ * o) := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      rw [decomposition_data_support_decomposition_orthogonality.P_zero_eq_zero, zero_add_left, operator_homogeneity, inner_smul_left_nnreal, norm_sq_eq_sq_norm, norm_of_s_eq_norm]
      simp
    | succ n ih =>
      intro hn t ht
      rw [F.peel h_13 h_ideal_leq n t]
      have hap : approximable_by_cones h.toExt {F.c n} {F.P n ⊞₂ t • z, z} := by
        refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.K_disjoint_J n).symm, F.off n⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.line_condition n
        · rw [one_smul]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact F.filter_membership_union_scaled h_13 h_ideal_leq n t
          · rw [Set.mem_singleton_iff] at hx; subst hx; exact h_ideal_leq.mono Finset.subset_union_right
      have := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_y_le_u_sq) (F.P n ⊞₂ t • z) z
        (h_j_bound_2 n t (by omega) ht) h_intro_43 hap o ho h_good_ring_4
      have := ih (by omega) t ht
      push_cast
      linarith
  set ε := 2 * γ + 9 * (ρ * o) with hε
  have hε0 : 0 ≤ ε := by positivity
  have log_bound_8 : ∀ n : ℕ, 1 ≤ n → n < N →
      inner_product_form (S.residual_map (F.s z n)) (S.residual_map (F.a z n)) ≤ n * (norm_from_origin z ^ 2 + ε) := by
    intro n hn1 hnN
    have quadratic_form_real_part_nonnegativity : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set m := ((n : ℝ≥0)⁻¹) • F.s z n with hm
    have local_smoothness : choice_admissibility h.toExt ρ m := by
      refine ⟨?_, ?_⟩
      · rw [hm, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]; unfold decomposition_data_support_decomposition_orthogonality.s; rw [h_sieve_weight_2]; simp
      · rw [hm, norm_smul_nnreal]
        unfold decomposition_data_support_decomposition_orthogonality.s
        calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * norm_from_origin (F.P n ⊞₂ (n : ℝ≥0) • z)
            ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * norm_from_origin y + n * norm_from_origin z) := by
              gcongr
              calc _ ≤ norm_from_origin (F.P n) + norm_from_origin ((n : ℝ≥0) • z) := subadditivity_of_seminorm _ _
                _ ≤ _ := by rw [norm_smul_nnreal]; push_cast; linarith [h_find_spec n]
          _ = norm_from_origin y + norm_from_origin z := by
              push_cast; rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
          _ ≤ ρ := by nlinarith
    have h_good_ring_3 : approximable_within_error h.toExt ρ (2 * o) m := by
      obtain ⟨m₀, h1, h2⟩ := F.scaled_s_membership r_eq_aeval_ratio h_witness_12 hn1
      refine ⟨m₀, h1.mono ?_, h2⟩
      rw [show 2 * (ρ / (2 * N)) = ρ / N by field_simp <;> ring]
      exact div_le_self hρ hN1
    have hap : approximable_by_cones h.toExt {F.c n} {z, m} := by
      refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.K_disjoint_J n).symm, F.off n⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.line_condition n
      · rw [one_smul]
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact h_ideal_leq.mono Finset.subset_union_right
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact (indexed_fixed_set_nonempty_closed _).1.smul _ _ (F.filter_membership_union_scaled h_13 h_ideal_leq n n)
    have h1 := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ h_y_le_u_sq) z m h_intro_43 local_smoothness hap (2 * o) (by positivity) h_good_ring_3
    have h2 := h_taylor_bound n hnN.le n (by exact_mod_cast hnN.le)
    rw [hm, operator_homogeneity, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure (S.residual_map z)] at h1
    change inner_product_form (S.residual_map (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.residual_map z) ≤ _ at h2
    unfold decomposition_data_support_decomposition_orthogonality.a decomposition_data_support_decomposition_orthogonality.s
    rw [inner_symm_normed_cone_structure]
    have e : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [e] at h1
    unfold decomposition_data_support_decomposition_orthogonality.s at h1
    push_cast at h2
    have h3 : (n : ℝ)⁻¹ * inner_product_form (S.residual_map (F.c n ⊞₂ z)) (S.residual_map (F.P n ⊞₂ (n : ℝ≥0) • z)) ≤ norm_from_origin z ^ 2 + ε := by
      have : (n : ℝ)⁻¹ * inner_product_form (S.residual_map (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.residual_map z) ≤ norm_from_origin z ^ 2 + (γ + 3 * ρ * o) := by
        calc _ ≤ (n : ℝ)⁻¹ * (n * norm_from_origin z ^ 2 + n * (γ + 3 * ρ * o)) := by gcongr
          _ = _ := by rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne',    one_mul]
      rw [hε]; linarith
    calc inner_product_form (S.residual_map (F.c n ⊞₂ z)) (S.residual_map (F.P n ⊞₂ (n : ℝ≥0) • z))
        = n * ((n : ℝ)⁻¹ * inner_product_form (S.residual_map (F.c n ⊞₂ z)) (S.residual_map (F.P n ⊞₂ (n : ℝ≥0) • z))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
      _ ≤ n * (norm_from_origin z ^ 2 + ε) := by gcongr
  set pair_zero_eq_encode_decode_state := inner_product_form v (S.residual_map (y ⊞₂ z)) with rational_in_zmultiples_implies_zero
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ n : ℕ, inner_product_form v (S.residual_map (F.a z n)) = pair_zero_eq_encode_decode_state := by
    intro n
    rw [F.a_equals_sigma_shifted h_ideal_leq n, invariant_vector_pairing S (F.span_implies h_matrix_inverse n)]
  set κ := norm_from_origin v * √(ε / 2) with hκ
  have h_nonneg_expression : 0 ≤ κ := by positivity
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ (q : ℝ≥0) (x : h.W.M.F), inner_product_form v (S.residual_map (q • x)) = q * inner_product_form v (S.residual_map x) := by
    intro q x
    rw [operator_homogeneity, inner_smul_right_normed_cone_structure]
  have reduce_polynomial_identity_to_S : ∀ n : ℕ, 1 ≤ n → n < N →
      inner_product_form v (S.residual_map (F.s z n)) + pair_zero_eq_encode_decode_state - (n + 1) * κ ≤ inner_product_form v (S.residual_map (F.s z (n + 1))) := by
    intro n hn1 hnN
    set q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹ with hq
    have hqv : (q : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hq]; push_cast; ring
    have integral_valued_implies_bounded_denominator : (q : ℝ) * (n + 1) = 1 := by rw [hqv]; field_simp
    have zero_character_bounded_denominator : 0 ≤ (q : ℝ) := q.2
    have h_n_ge_four : (q : ℝ) * q * n ≤ 1 / 4 := by
      have e : (q : ℝ) * q * n = n / (((n : ℝ) + 1) ^ 2) := by rw [hqv]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsplit : q • F.s z (n + 1) = q • F.s z n ⊞₂ q • F.a z n := by
      rw [F.s_succ_recurrence h_13 h_ideal_leq n, smul_dist_add]
    have hD : dist (S.residual_map (q • F.s z n ⊞₂ q • F.a z n)) (S.residual_map (q • F.s z n) ⊞₂ S.residual_map (q • F.a z n)) ≤
        √(ε / 2) := by
      have h1 := operator_additive_error_bound S (q • F.s z n) (q • F.a z n)
      rw [operator_homogeneity, operator_homogeneity, smul_invariant_dist, smul_invariant_dist, F.s_a_inner_product h_13 h_ideal_leq n] at h1
      have h2 := log_bound_8 n hn1 hnN
      rw [operator_homogeneity S q (F.s z n), operator_homogeneity S q (F.a z n)]
      have h3 : dist (S.residual_map (q • F.s z n ⊞₂ q • F.a z n)) (q • S.residual_map (F.s z n) ⊞₂ q • S.residual_map (F.a z n)) ^ 2 ≤
          ε / 2 := by
        calc _ ≤ 2 * (q * q * inner_product_form (S.residual_map (F.s z n)) (S.residual_map (F.a z n)) - q * q * (n * norm_from_origin z ^ 2)) := h1
          _ ≤ 2 * (q * q * (n * (norm_from_origin z ^ 2 + ε)) - q * q * (n * norm_from_origin z ^ 2)) := by gcongr
          _ = 2 * ((q : ℝ) * q * n) * ε := by ring
          _ ≤ 2 * (1 / 4) * ε := by gcongr
          _ = ε / 2 := by ring
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hA : inner_product_form v (S.residual_map (q • F.s z n) ⊞₂ S.residual_map (q • F.a z n)) - κ ≤ inner_product_form v (S.residual_map (q • F.s z (n + 1))) := by
      rw [hsplit]
      have h1 := abs_le.1 (cross_inner_product_approx v (S.residual_map (q • F.s z n ⊞₂ q • F.a z n))
        (S.residual_map (q • F.s z n) ⊞₂ S.residual_map (q • F.a z n)))
      have h2 : norm_from_origin v * dist (S.residual_map (q • F.s z n ⊞₂ q • F.a z n)) (S.residual_map (q • F.s z n) ⊞₂ S.residual_map (q • F.a z n)) ≤ κ :=
        mul_le_mul_of_nonneg_left hD cons_le_sum_pairs
      linarith [h1.1]
    have hB := additive_pairing v (S.residual_map (q • F.s z n)) (S.residual_map (q • F.a z n))
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, eval2_homogeneous_scaling_compatible_embedding_lifting, bilinear_form_add_left_pointwise_product_bilinear_shift] at hB
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at hA
    have H : (q : ℝ) * inner_product_form v (S.residual_map (F.s z n)) + q * pair_zero_eq_encode_decode_state - κ ≤ q * inner_product_form v (S.residual_map (F.s z (n + 1))) := by linarith
    have H2 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have e1 : ((n : ℝ) + 1) * (q * inner_product_form v (S.residual_map (F.s z (n + 1)))) = inner_product_form v (S.residual_map (F.s z (n + 1))) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) + 1), integral_valued_implies_bounded_denominator, one_mul]
    have e2 : ((n : ℝ) + 1) * (q * inner_product_form v (S.residual_map (F.s z n)) + q * pair_zero_eq_encode_decode_state - κ) =
        inner_product_form v (S.residual_map (F.s z n)) + pair_zero_eq_encode_decode_state - (n + 1) * κ := by
      linear_combination (inner_product_form v (S.residual_map (F.s z n)) + pair_zero_eq_encode_decode_state) * integral_valued_implies_bounded_denominator
    linarith
  have size_bound_5 : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n : ℝ) * pair_zero_eq_encode_decode_state - (n : ℝ) ^ 2 * κ ≤ inner_product_form v (S.residual_map (F.s z n)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [F.s_one_equals_a_zero z, bilinear_form_add_left_pointwise_product_bilinear_shift]; push_cast; linarith
    | succ n hn1 ih =>
      intro hn
      have h1 := reduce_polynomial_identity_to_S n hn1 (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ n * κ := mul_nonneg (Nat.cast_nonneg n) h_nonneg_expression
      push_cast
      nlinarith
  have nf_exists := size_bound_5 N hN le_rfl
  have h_n_pos : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have h_reduction_bound : (N : ℝ) ≠ 0 := valuation_bound_submodule_2.ne'
  set nilpotent_part_in_domain := ((N : ℝ≥0)⁻¹) • F.s z N with hmN
  have h_kappa_in_set : ((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ h_n_pos, one_smul]
  have hdist : dist nilpotent_part_in_domain z ≤ norm_from_origin y / √N := le_of_eq <| by
    have e := F.dist_scaled_squared_formula h_13 h_ideal_leq N
    have e2 : dist (F.s z N) ((N : ℝ≥0) • z) = √N * norm_from_origin y := by
      rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hy0]
    calc dist nilpotent_part_in_domain z = dist (((N : ℝ≥0)⁻¹) • F.s z N) (((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z)) := by rw [h_kappa_in_set]
      _ = (N : ℝ)⁻¹ * (√N * norm_from_origin y) := by rw [normed_smul_metric_space.dist_smul_nnreal, e2]; simp
      _ = √N / N * norm_from_origin y := by ring
      _ = norm_from_origin y / √N := by rw [Real.sqrt_div_self']; ring
  have bound_monotone_exponent : inner_product_form v (S.residual_map nilpotent_part_in_domain) ≤ inner_product_form v (S.residual_map z) + norm_from_origin v * (norm_from_origin y / √N) := by
    have h1 := inner_lipschitz_in_second_arg v (S.residual_map nilpotent_part_in_domain) (S.residual_map z)
    have h2 : norm_from_origin v * dist (S.residual_map nilpotent_part_in_domain) (S.residual_map z) ≤ norm_from_origin v * (norm_from_origin y / √N) :=
      mul_le_mul_of_nonneg_left ((operator_nonexpansive S nilpotent_part_in_domain z).trans hdist) cons_le_sum_pairs
    linarith
  have ideal_restriction_norm_bound : pair_zero_eq_encode_decode_state - N * κ ≤ inner_product_form v (S.residual_map nilpotent_part_in_domain) := by
    rw [hmN, eval2_homogeneous_scaling_compatible_embedding_lifting]
    have e : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N : ℝ)⁻¹ := by simp
    rw [e]
    calc pair_zero_eq_encode_decode_state - N * κ = (N : ℝ)⁻¹ * (N * pair_zero_eq_encode_decode_state - N ^ 2 * κ) := by field_simp <;> ring
      _ ≤ (N : ℝ)⁻¹ * inner_product_form v (S.residual_map (F.s z N)) := by gcongr
  have h_kappa_prop_2 : N * κ ≤ norm_from_origin v * (4 * N * √(N * γ)) := by
    have hs : √(ε / 2) ≤ 4 * √(N * γ) := by
      have h1 : ε / 2 ≤ 16 * (N * γ) := by rw [hε]; nlinarith
      calc √(ε / 2) ≤ √(16 * (N * γ)) := Real.sqrt_le_sqrt h1
        _ = 4 * √(N * γ) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hκ]
    calc (N : ℝ) * (norm_from_origin v * √(ε / 2)) ≤ N * (norm_from_origin v * (4 * √(N * γ))) := by gcongr
      _ = norm_from_origin v * (4 * N * √(N * γ)) := by ring
  rw [inner_symm_normed_cone_structure, inner_symm_normed_cone_structure (S.residual_map z)]
  linarith

end spectral_character_approximation.dense_embedding_data.prime_element_operator_properties
