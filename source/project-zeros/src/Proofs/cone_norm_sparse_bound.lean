module

public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.cone_construction_properties
public import Proofs.binomial_triangular_matrix
public import Proofs.good_matrix_transvection
public import Proofs.cone_measure_telescoping
public import Proofs.cone_sum_decomposition
public import Proofs.identity_matrix_row_update
public import Proofs.cone_torsion_free_lattice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_norm_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem cone_norm_bound_with_sparse_coefficients (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) (x : witt_vector_over_Zp p) {k : ℕ} {Y : product_finite_type → Fin k}
    (hY : Indep (fun ω α => Z α ω) Y) {i : Fin (r + 1)} (height_bound_bilinear : ∀ l, l ≠ i → c l = 0) :
    inner_product_form (kernel_quotient_path_construction W (shifted_pair (fun ω α => Z α ω) Y)) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) ≤ cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) := by
  classical
  obtain ⟨cp, hcp⟩ : ∃ cp : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cp l = c i := ⟨fun _ => c i, fun _ => rfl⟩
  obtain ⟨cm, preservation⟩ : ∃ cm : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cm l = if l = i then 0 else c i :=
    ⟨fun l => if l = i then 0 else c i, fun _ => rfl⟩
  have antitone_finitely_supported_2 : antitone_finitely_supported (m + 1) cp :=
    ⟨fun l => by rw [hcp l]; exact hc.1 i, fun l j hj => by rw [hcp l]; exact hc.2 i j hj⟩
  have h_antitone_3 : antitone_finitely_supported (m + 1) cm := by
    refine ⟨fun l => ?_, fun l j hj => ?_⟩
    · rw [preservation l]
      split_ifs
      exacts [antitone_const, hc.1 i]
    · rw [preservation l]
      split_ifs
      exacts [rfl, hc.2 i j hj]
  have h_tau_eq : core_morphism_map (m + 1) cp = core_morphism_map (m + 1) c + core_morphism_map (m + 1) cm := by
    funext q
    obtain ⟨l, j⟩ := q
    simp only [core_morphism_map, Pi.add_apply, hcp, preservation]
    by_cases h : l = i
    · rw [h]; simp
    · simp [h, height_bound_bilinear l h]
  have pair_shift_succ : matrix_linear_independent (binomial_lower_triangular_matrix r x) :=
    spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies (by rw [elementary_matrix_det_eq_one]; exact isUnit_one)
  have house_one_le_one_house_function_and_theta_polynomials : matrix_linear_independent (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) :=
    spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies (by rw [det_one]; exact isUnit_one)
  have boolean_component_weight : binomial_lower_triangular_matrix r x i i = 1 := by simp [binomial_lower_triangular_matrix]
  obtain ⟨h_approx_cond_14, hw'⟩ := identity_matrix_row_update.update_row_eval_eq_identity S hξ one_point_weighted_sum_probabilistic_independence_bounds i (binomial_lower_triangular_matrix r x i) boolean_component_weight (core_morphism_map (m + 1) cp)
    (fun l j => by simp only [core_morphism_map, hcp])
  have hrows : ∀ w₁ w₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p), matrix_linear_independent w₁ → matrix_linear_independent w₂ →
      ∀ s : Finset (Fin (r + 1)), (∀ l ∈ s, w₁ l = w₂ l) → ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0,
        (∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ s → a q = 0) → ξ Z w₁ a = ξ Z w₂ a := by
    intro w₁ w₂ h₁ h₂ s hs a ha
    have hoff : ∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ Set.range (Function.Embedding.subtype (· ∈ s)) → a q = 0 :=
      fun q hq => ha q fun hs' => hq ⟨⟨q.1, hs'⟩, rfl⟩
    have e : w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id = w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id := by
      funext l k
      exact congrFun (hs l.1 l.2) k
    have e₁ : ξ Z w₁ a = ξ Z (w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₁ (Function.Embedding.subtype (· ∈ s)) a one_point_weighted_sum_probabilistic_independence_bounds h₁ hoff
    have e₂ : ξ Z w₂ a = ξ Z (w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₂ (Function.Embedding.subtype (· ∈ s)) a one_point_weighted_sum_probabilistic_independence_bounds h₂ hoff
    rw [e₁, e₂, e]
  have fourier_parity : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i (binomial_lower_triangular_matrix r x i)) (core_morphism_map (m + 1) c) =
      ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) :=
    hrows _ _ hw' pair_shift_succ {i} (fun l hl => by rw [Finset.mem_singleton.1 hl, updateRow_self]) _ fun q hq => by
      have h := height_bound_bilinear q.1 fun h' => hq (Finset.mem_singleton.2 h')
      simp [core_morphism_map, h]
  have implies_euclidean_plane : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i (binomial_lower_triangular_matrix r x i)) (core_morphism_map (m + 1) cm) =
      ξ Z 1 (core_morphism_map (m + 1) cm) :=
    hrows _ _ hw' house_one_le_one_house_function_and_theta_polynomials (Finset.univ.erase i) (fun l hl => updateRow_ne (Finset.ne_of_mem_erase hl)) _ fun q hq => by
      have h : q.1 = i := by
        by_contra h'
        exact hq (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
      simp [core_morphism_map, preservation, h]
  have bound_add_diophantine_approximation_bounds_7 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i (binomial_lower_triangular_matrix r x i))
      (core_morphism_map (m + 1) c + core_morphism_map (m + 1) cm) =
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i (binomial_lower_triangular_matrix r x i)) (core_morphism_map (m + 1) c) ⊞₂
        ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)).updateRow i (binomial_lower_triangular_matrix r x i)) (core_morphism_map (m + 1) cm) :=
    hξ.2.add Z _ (core_morphism_map (m + 1) c) (core_morphism_map (m + 1) cm) one_point_weighted_sum_probabilistic_independence_bounds hw'
  have hbase : ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0, ξ Z 1 a = S.truncation_defect (combined_subspace U) (m + 1) Z a :=
    fun a => hξ.2.base Z a one_point_weighted_sum_probabilistic_independence_bounds
  have det_function_exists : ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) ⊞₂ ξ Z 1 (core_morphism_map (m + 1) cm) =
      additive_combinatorics_sieve.Cone.cone_module_from_family S (m + 1) (scalar_multiple_of_set_sequence cp U) (fun ω α => Z α ω) := by
    rw [← fourier_parity, ← implies_euclidean_plane, ← bound_add_diophantine_approximation_bounds_7, ← h_tau_eq, h_approx_cond_14, hbase, cone_equality_with_scaled_measure S antitone_finitely_supported_2 hU hUI one_point_weighted_sum_probabilistic_independence_bounds]
  have h_weyl_neg_inv : ξ Z 1 (core_morphism_map (m + 1) cm) = additive_combinatorics_sieve.Cone.cone_module_from_family S (m + 1) (scalar_multiple_of_set_sequence cm U) (fun ω α => Z α ω) := by
    rw [hbase, cone_equality_with_scaled_measure S h_antitone_3 hU hUI one_point_weighted_sum_probabilistic_independence_bounds]
  have hmp := cone_sum_decomposition_2.cone_pairing_formula S
    (fun l => cone_membership_coefficients.cone_membership_from_open_set antitone_finitely_supported_2 hU hUI l) one_point_weighted_sum_probabilistic_independence_bounds hY
  have hmm := cone_sum_decomposition_2.cone_pairing_formula S
    (fun l => cone_membership_coefficients.cone_membership_from_open_set h_antitone_3 hU hUI l) one_point_weighted_sum_probabilistic_independence_bounds hY
  have height_product_bound_height_invariance_and_dependence := additive_pairing (kernel_quotient_path_construction W (shifted_pair (fun ω α => Z α ω) Y)) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) (ξ Z 1 (core_morphism_map (m + 1) cm))
  rw [det_function_exists, hmp, h_weyl_neg_inv, hmm] at height_product_bound_height_invariance_and_dependence
  have top_val_eq : ∑ l, additive_combinatorics_sieve.Cone.top_val p (m + 1) (scalar_multiple_of_set_sequence cp U l) =
      cone_self_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) + ∑ l, additive_combinatorics_sieve.Cone.top_val p (m + 1) (scalar_multiple_of_set_sequence cm U l) := by
    unfold cone_self_pairing_sum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · rw [h]
      have h0 : scalar_multiple_of_set_sequence cm U i = fun _ _ => 0 := by
        funext j μ
        simp [scalar_multiple_of_set_sequence, preservation]
      have h1 : scalar_multiple_of_set_sequence cp U i = scalar_multiple_of_set_sequence c U i := by
        funext j μ
        simp [scalar_multiple_of_set_sequence, hcp]
      rw [h0, h1, cone_membership_coefficients.cone_zero_coefficient, add_zero]
    · have h0 : scalar_multiple_of_set_sequence c U l = fun _ _ => 0 := by
        funext j μ
        simp [scalar_multiple_of_set_sequence, height_bound_bilinear l h]
      have h1 : scalar_multiple_of_set_sequence cp U l = scalar_multiple_of_set_sequence cm U l := by
        funext j μ
        simp [scalar_multiple_of_set_sequence, hcp, preservation, h]
      rw [h0, h1, cone_membership_coefficients.cone_zero_coefficient, zero_add]
  linarith

end spectral_character_approximation.cone_evaluation_bounds.cone_norm_bounds
