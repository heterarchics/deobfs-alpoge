module
public import Proofs.size_growth_bound
public import Proofs.large_sieve_auxiliary
public import Proofs.parametric_poly_height
public import Proofs.empty_elim_evaluation
public import Proofs.langlands_t_sequence_bounds

@[expose] public section

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.bounding_functions_and_cardinality

def cardinality_upper_bound_formula (b : ℕ) : ℕ := (3 * bound_b_plus b + 2) * (b + 1) ^ (b + 1) + 2 * bound_b_plus b + (b + 1) * b + 2 * b + 1

theorem main_estimates_and_descent.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : main_estimates_and_descent g P) (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem poly_of_mv_poly_bounded_bounded_model_framework.mono {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h : poly_of_mv_poly_bounded_bounded_model_framework g q) (hg : g ≤ g') :
    poly_of_mv_poly_bounded_bounded_model_framework g' q :=
  ⟨h.1.trans hg, fun k => (h.2 k).mono hg⟩

theorem model_bounded_at_level.mono {γ Φ B : Type} {s : ℕ} {𝓜 : auxiliary_structure_system_frame γ s Φ B} {g g' : ℕ} (h : model_bounded_at_level g 𝓜) (hg : g ≤ g') :
    model_bounded_at_level g' 𝓜 :=
  ⟨h.1.mono hg, h.2.1.mono hg, fun f => (h.2.2.1 f).mono hg, fun f => (h.2.2.2.1 f).mono hg,
    fun β => (h.2.2.2.2 β).mono hg⟩

theorem cardinality_bound_bounded_model_framework (Φ B : Type) [Fintype Φ] [Fintype B] {s b N : ℕ} (hs : s ≤ b) (hΦ : Fintype.card Φ ≤ N)
    (hB : Fintype.card B ≤ N) : Fintype.card (index_type_for_finite_construction Φ B s b) ≤ (3 * N + 2) * (b + 1) ^ (b + 1) := by
  have hp : (b + 1) ^ (s + 1) ≤ (b + 1) ^ (b + 1) := Nat.pow_le_pow_right b.succ_pos (Nat.succ_le_succ hs)
  have hc : Fintype.card (index_type_for_finite_construction Φ B s b) = (2 + Fintype.card Φ * 2 + Fintype.card B) * (b + 1) ^ (s + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option]
    ring
  rw [hc]
  exact Nat.mul_le_mul (by omega) hp

theorem main_result_19 : size_growth_condition cardinality_upper_bound_formula := by
  intro sum_lo_sq_times geometric_bound_sequence hV d G h_alg_map_mem s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs theorem_aux hdb hX aeval_homogeneous_scaling_span_integrality_transcendence left_kernel_of_one_minus_eps hat ht hw hsum
  obtain ⟨𝒢, -, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, cover⟩ := main_result_implies_finite_cover_existence (frame_index_type_algebraic_height_bounds_5 d s S) S s b
  obtain ⟨𝓖, h_cover_5, c, homogeneous_submodule_as_span, hc⟩ := cover X 𝓜 aeval_homogeneous_scaling_span_integrality_transcendence
  have quadratic_form_bound_by_rank : s ≤ b := theorem_aux.trans hdb
  have hΦ : Fintype.card (frame_index_type_algebraic_height_bounds_5 d s S) ≤ bound_b_plus b := card_subframe_le_bound_b_plus hdb quadratic_form_bound_by_rank S
  have hB : Fintype.card S ≤ bound_b_plus b :=
    (Fintype.card_le_of_injective (fun β' : S => (tree_triple_index β' 0 : frame_index_type_algebraic_height_bounds_5 d s S))
      fun _ _ h => by simpa [tree_triple_index] using h).trans hΦ
  have hγ := cardinality_bound_bounded_model_framework (frame_index_type_algebraic_height_bounds_5 d s S) S quadratic_form_bound_by_rank hΦ hB
  have h₁ : (s + 1) * b ≤ (b + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ quadratic_form_bound_by_rank)
  have h₂ : (b + 1) * b = b ^ 2 + b := by ring
  have h₃ : (3 * bound_b_plus b + 2) * (b + 1) ^ (b + 1) + 2 * bound_b_plus b + (b + 1) * b + 2 * b + 1 = cardinality_upper_bound_formula b := rfl
  generalize (3 * bound_b_plus b + 2) * (b + 1) ^ (b + 1) = A at hγ h₃
  have h₄ : (s + 1) * b + 1 ≤ cardinality_upper_bound_formula b := by linarith [Nat.zero_le A, Nat.zero_le (bound_b_plus b)]
  have h₅ : b ^ 2 + 1 ≤ cardinality_upper_bound_formula b := by linarith [Nat.zero_le A, Nat.zero_le (bound_b_plus b)]
  have h_extra_15 := hV _ _ _ s 𝓖 b (cardinality_upper_bound_formula b) m hs (hs.trans_le quadratic_form_bound_by_rank) (by linarith [Nat.zero_le ((b + 1) * b)])
    ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure 𝓖 h_cover_5).mono h₄)
  have hN : 2 * (geometric_bound_sequence (cardinality_upper_bound_formula b) m + geometric_bound_sequence (cardinality_upper_bound_formula b) m * b ^ 2) ≤ 2 * scaled_bound_bounded_model_framework_2 cardinality_upper_bound_formula geometric_bound_sequence b m :=
    Nat.mul_le_mul_left 2 <|
      calc geometric_bound_sequence (cardinality_upper_bound_formula b) m + geometric_bound_sequence (cardinality_upper_bound_formula b) m * b ^ 2 = geometric_bound_sequence (cardinality_upper_bound_formula b) m * (b ^ 2 + 1) := by ring
        _ ≤ (geometric_bound_sequence (cardinality_upper_bound_formula b) m + 1) * cardinality_upper_bound_formula b := Nat.mul_le_mul (Nat.le_succ _) h₅
  obtain ⟨H, H0, lattice_reindexing_linear_maps, matrix_degree_bounds_and_growth⟩ := auxiliary_bounds_and_large_sieve.large_sieve_main_theorem_auxiliary_bounds_and_large_sieve substitution_preserves_evaluation_algebraic_height_bounds_5_2 homogeneous_submodule_as_span hc hX h_extra_15 hN left_kernel_of_one_minus_eps hat ht hw hsum
  exact ⟨H, H0, ⟨lattice_reindexing_linear_maps.1.trans (h_alg_map_mem b), lattice_reindexing_linear_maps.2⟩, matrix_degree_bounds_and_growth⟩

end bounded_height_framework.height_bound_implications.bounded_model_framework
