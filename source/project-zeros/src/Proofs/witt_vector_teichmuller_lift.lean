module
public import Proofs.roots_of_unity_algebraic_integer
public import Proofs.cone_eval_mod_p
public import Proofs.witt_vector_frobenius
public import Proofs.witt_vector_unit_product
public import Proofs.transition_coefficient_identity
public import Proofs.triangular_matrix_invertibility
public import Proofs.torus_twist_convergence
public import Proofs.filtration_basis_expansion
public import Proofs.finsupp_transfer_identities
public import Proofs.orthogonality_open_set
public import Proofs.finitely_generated_submodule

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ)

def lift_to_zmod_power (r : ℕ) : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1)) := fun l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)

def uniform_weight_vector_cone_evaluation_bounds_3 (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) 1

def graded_weight_vector (r : ℕ) : ℕ →₀ ℤ := ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ)

def mapped_polynomial_element (r : ℕ) : filtration_pair W.M := (X.sum_inr_zero_extension (-graded_weight_vector r)).map hφ

namespace convergence_transfer_witt_lift

theorem convergence_transfer_convergence_transfer_witt_lift {L : Type} [valued_complete_lattice L] {x x' : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, corner_distance_structure (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : cauchy_seq_witt_vector p x' y) :
    cauchy_seq_witt_vector p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', (hc.and hc').mono fun D hD => ?_⟩
  rw [add_div]
  exact hD.1.trans hD.2

theorem witt_vector_lift_membership {ξ : encoding_function_type W (m + 1)} (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (l : Fin (r + 1)) :
    norm_compatibility_condition (S.truncation_defect (combined_subspace U) (m + 1)) ξ (lift_to_zmod_power ι r) l ((X.coordinate_cell l).map hφ) := by
  obtain ⟨N, hN, bound_monotone_exponent, hdn⟩ := hξ.1.2 ι Fin.valEmbedding l (Pi.single l 1) (by simp)
  have hsum : (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
      (single_finsupp_probabilistic_independence_bounds (Fin.valEmbedding k) : finsupp_zmod_p_pow p m)) = single_finsupp_probabilistic_independence_bounds (l : ℕ) := by
    simp [Pi.single_apply, ite_smul]
  have one_point_weighted_sum_probabilistic_independence_bounds : Function.update (fun k : Fin (r + 1) => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds (Fin.valEmbedding k) : finsupp_zmod_p_pow p m)) l
      (teichmuller_rep_eval ι (∑ k : Fin (r + 1), (Pi.single l 1 : Fin (r + 1) → ZMod (p ^ (m + 1))) k •
        (single_finsupp_probabilistic_independence_bounds (Fin.valEmbedding k) : finsupp_zmod_p_pow p m))) = lift_to_zmod_power ι r := by
    rw [hsum]
    funext k
    by_cases hk : k = l
    · subst hk
      simp [lift_to_zmod_power]
    · simp [Function.update_of_ne hk, lift_to_zmod_power]
  rw [one_point_weighted_sum_probabilistic_independence_bounds] at hN
  have hNe : N = (X.coordinate_cell l).map hφ := by
    apply filtration_pair.ext
    · rw [bound_monotone_exponent, hsum]
      show _ = finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.coordinate_cell (l : ℕ)).up
      rw [X.coordinate_cell_up_is_zeta]
      exact (hX _ (Or.inl (Submodule.fg_span_singleton _))).symm
    · rw [hdn]
      show _ = finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.coordinate_cell (l : ℕ)).eval_composed_with_w_nonzero
      rw [X.single_index_downward_eq_zeta]
      exact (hX _ (Or.inr (hyp_satisfies_property _ _))).symm
  exact hNe ▸ hN

theorem teichmuller_scalar_identity {ξ : encoding_function_type W (m + 1)} (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ)
    (a : Fin (r + 1) × Fin (m + 1) → ℝ≥0) (j : ℕ) (hj : j ≤ r + 1) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (filtration_basis_expansion.recursive_unit_product (fun l => (X.coordinate_cell l).map hφ) p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s) j) •
        ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p)) a)
      (ξ (lift_to_zmod_power ι r) (filtration_basis_expansion.truncated_matrix_with_powers r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) j) a) := by
  have ht : IsUnit (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := s.isUnit.map (WittVector.teichmuller p)
  induction j with
  | zero =>
    have h0 : filtration_basis_expansion.truncated_matrix_with_powers r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) 0 = binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p) := by
      ext i l
      simp [filtration_basis_expansion.truncated_matrix_with_powers]
    refine ⟨0, Filter.Eventually.of_forall fun D => ?_⟩
    simp only [filtration_basis_expansion.recursive_unit_product, map_one, one_smul, h0, zero_div]
    exact corner_distance_structure.norm_self_le _ le_rfl
  | succ j ih =>
    have iterated_ratio_eq_g : j < r + 1 := by omega
    obtain ⟨c, hc⟩ := ih (by omega)
    have h_pos_zero_two := (witt_vector_lift_membership S ι hφ hξ hX ⟨j, iterated_ratio_eq_g⟩).2
      (filtration_basis_expansion.truncated_matrix_with_powers r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) j) a (s ^ j)
      (filtration_basis_expansion.upper_triangular_matrix_is_invertible ht j)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : teichmuller_column_update_algebraic_number_theory_minkowski_2 (⟨j, iterated_ratio_eq_g⟩ : Fin (r + 1)) (s ^ j)
        (filtration_basis_expansion.truncated_matrix_with_powers r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) j) =
        filtration_basis_expansion.truncated_matrix_with_powers r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (j + 1) := by
      ext i l
      simp only [teichmuller_column_update_algebraic_number_theory_minkowski_2, filtration_basis_expansion.truncated_matrix_with_powers, Matrix.of_apply]
      by_cases hl : (l : ℕ) = j
      · have hl' : l = ⟨j, iterated_ratio_eq_g⟩ := Fin.ext hl
        subst hl'
        simp [Units.val_pow_eq_pow_val, map_pow]
      · have hl' : l ≠ ⟨j, iterated_ratio_eq_g⟩ := fun h => hl (by simp [h])
        have hlt : ((l : ℕ) < j + 1) ↔ ((l : ℕ) < j) := by omega
        simp only [hl', if_false, hlt]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at h_pos_zero_two
    refine convergence_transfer_convergence_transfer_witt_lift ⟨c, hc.mono fun D hD => ?_⟩ h_pos_zero_two
    have h_g_d_c : filtration_basis_expansion.recursive_unit_product (fun l => (X.coordinate_cell l).map hφ) p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s) (j + 1) =
        ((X.coordinate_cell j).map hφ).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D (s ^ j)) *
          filtration_basis_expansion.recursive_unit_product (fun l => (X.coordinate_cell l).map hφ) p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s) j := by
      simp [filtration_basis_expansion.recursive_unit_product, inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2, map_pow]
    rw [h_g_d_c, map_mul, mul_smul]
    exact corner_distance_structure.smul _ hD

end convergence_transfer_witt_lift

open convergence_transfer_witt_lift in
theorem cone_evaluation_bound (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {ξ : encoding_function_type W (m + 1)}
    (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub ((mapped_polynomial_element hφ (X := X) r).tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ •
        cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1)
      (ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (core_morphism_map (m + 1) c)) := by
  have ht : IsUnit (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := s.isUnit.map (WittVector.teichmuller p)
  obtain ⟨y, hy, hyΦ⟩ := filtration_basis_expansion.unit_gives_valid_frobenius_lift S ι hφ hU hUI ok hX hc
  have h_map_field_eq : transported_element hφ y = cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1 := hyΦ
  have hstart : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1 =
      ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (1 : witt_vector_over_Zp p)) (core_morphism_map (m + 1) c) :=
    filtration_basis_expansion.transition_coefficient_identity S ι hU hUI hξ hc
  have hfin : ξ (lift_to_zmod_power ι r) (filtration_basis_expansion.truncated_matrix_with_powers r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (r + 1))
      (core_morphism_map (m + 1) c) = ξ (lift_to_zmod_power ι r) (binomial_lower_triangular_matrix r (WittVector.teichmuller p (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (core_morphism_map (m + 1) c) :=
    filtration_basis_expansion.triangular_matrix_eval_invariance S ι hξ ht (core_morphism_map (m + 1) c)
  have hchain := teichmuller_scalar_identity S ι hφ hξ hX s (core_morphism_map (m + 1) c) (r + 1) le_rfl
  rw [hfin] at hchain
  obtain ⟨c₀, hc₀⟩ := filtration_basis_expansion.inverse_torus_product X r hy (fun D => inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s)
  refine convergence_transfer_convergence_transfer_witt_lift ⟨c₀, hc₀.mono fun D hD => ?_⟩ hchain
  have h1 := (transported_distance_eq hφ).2 (hD ())
  rw [map_field_element_smul_units, map_field_element_smul_units, h_map_field_eq, map_inv, filtration_pair.tor_map_naturality _ hφ, filtration_basis_expansion.unit_product_commutes_with_homomorphism hφ, hstart] at h1
  rw [hstart]
  exact h1

theorem cone_base_point_characterization (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) :
    (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero =
        cone_with_integer_shift S (m + 1) (fun i => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0 ∧
      (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero = cone_reversed_coefficients S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) := by
  have hdn : (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero = finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (graded_weight_vector r)).up := by
    show finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-graded_weight_vector r)).eval_composed_with_w_nonzero = _
    rw [X.negation_witt_ring_over_predicate]
    rfl
  have hb : cone_with_integer_shift S (m + 1) (fun i => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U))
      (fun ω α => lift_to_zmod_power ι r α ω) 0 = finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (graded_weight_vector r)).up :=
    filtration_basis_expansion.cone_coefficient_identity S ι hφ hU hUI ok hX (fun i => (i : ℕ))
  have hinf : cone_reversed_coefficients S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) =
      cone_with_integer_shift S (m + 1) (fun i => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0 := by
    unfold cone_reversed_coefficients cone_with_integer_shift binomial_power_matrix
    have hUT : (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U) ∘ Fin.rev) = fun i : Fin (r + 1) => (i : ℕ) • additive_combinatorics_sieve.Cone.truncate_at_j (m + 1) (combined_subspace U) := by
      funext i
      have hi : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by omega
      simp only [Function.comp, decreasing_scalar_cone_sequence, Fin.val_rev, hi]
    rw [hUT]
    congr 1
    funext ω
    simp [at_zero_is_one]
  exact ⟨hdn.trans hb.symm, hdn.trans (hb.symm.trans hinf.symm)⟩

theorem cone_upper_bound_equality (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) :
    (mapped_polynomial_element hφ (X := X) r).up ⊞₂ cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0 =
      cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0 := by
  have hV : cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0 =
      finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ))).up :=
    filtration_basis_expansion.cone_coefficient_identity S ι hφ hU hUI ok hX (fun _ => r)
  have hUt : cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0 =
      finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ))).up :=
    filtration_basis_expansion.cone_coefficient_identity S ι hφ hU hUI ok hX (fun l => r - (l : ℕ))
  have hk : -graded_weight_vector r + ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r : ℕ) : ℤ) =
      ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) ((r - (l : ℕ) : ℕ) : ℤ) := by
    rw [graded_weight_vector, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.single_sub, Nat.cast_sub (Nat.lt_succ_iff.mp l.2)]
  rw [hV, hUt, ← hk, up_of_additive X, finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation]
  rfl

theorem cone_pairwise_comparison (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0)
        (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up)
        (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence c U) (fun ω α => lift_to_zmod_power ι r α ω) 1) ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (fun ω α => lift_to_zmod_power ι r α ω) 0)
        (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up) (mapped_polynomial_element hφ (X := X) r).up :=
  filtration_basis_expansion.open_set_intersection_property S ι hφ hU hUI ok hX hc

end spectral_character_approximation.cone_evaluation_bounds
