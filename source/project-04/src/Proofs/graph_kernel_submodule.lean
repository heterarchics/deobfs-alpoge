module

public import Proofs.degree_truncation_shift
public import Proofs.indicator_matrix_submodule
import Proofs.submodule_height_bounds
import Proofs.submodule_relation_properties_2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def encoding_to {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem matrix_extend_commutes_with_base_change (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (encoding_to t) = encoding_to (matrix_map_int_to_ring R t) := by
  ext k (i | j) <;> simp [encoding_to, one_apply]

section Graph
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev unit_graph_submodule : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).Sub_sum Λ ⊓ reindex_T (encoding_to t) ⊥

omit [DecidableEq ι] in
theorem mem_graph_iff_cols_eq {x : ι ⊕ κ → M.W} : x ∈ (unit_graph_submodule t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ base_tag_true M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [mem_submodule_inf_iff, mem_sub_sup, top_sub_contains_all, true_and, mem_sub_comap, mem_submodule_bot_iff, encoding_to, matrix_toLin_fromCols, matrix_toLin_neg_apply, mulVec_one_x,
    add_neg_eq_zero]

theorem graph_map_eq_kernel : (unit_graph_submodule t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.reindex_T t := by
  refine sub_ext_iff_mem fun y => ?_
  simp only [mem_sub_map, mem_graph_iff_cols_eq, mem_sub_comap, matrix_toLin_fromCols, mulVec_one_x, mulVec_zero_2, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (base_tag_true M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem graph_inter_kernel_eq_bot : unit_graph_submodule t Λ ⊓ reindex_T (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => mem_submodule_bot_iff.2 ?_
  obtain ⟨hx, h₀⟩ := mem_submodule_inf_iff.1 hx
  rw [mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_fromCols, mulVec_one_x, mulVec_zero_2, add_zero] at h₀
  have h₁ := ((mem_graph_iff_cols_eq t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem rank_graph_eq_one : finite_strict_complete_distance.log_cubed_bound (unit_graph_submodule t Λ) = finite_strict_complete_distance.log_cubed_bound (M := M) (Λ.reindex_T t) := by
  rw [finite_strict_complete_distance.entropy_map_add_comap (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), graph_map_eq_kernel, graph_inter_kernel_eq_bot, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation, add_zero]

omit [DecidableEq ι] in
theorem top_map_graph_surjective (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).Sub_sum Λ).map (encoding_to t) = ⊤ := by
  rw [encoding_to, sub_map_fromCols, h, top_sup_eq]
end Graph

variable {A : adelic_structure} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem graph_comap_eq_graph_rational (Λ : A.M.Sub κ) : psi_bot_comap (encoding_to t) (sub_equiv_congr ⊤ Λ) = unit_graph_submodule (matrix_map_int_to_ring ℚ t) Λ := by
  rw [psi_bot_comap, matrix_extend_commutes_with_base_change]

theorem dim_reduction_inequality (d : entropy_structure A) (hΛ : A.sub_module_closure_inductive Λ) (P : Nat.Primes) :
    finite_strict_complete_distance.log_cubed_bound (M := (A.res P).M) ((A.red P Λ).reindex_T (matrix_map_int_to_ring _ t)) - finite_strict_complete_distance.log_cubed_bound (M := A.M) (Λ.reindex_T (matrix_map_int_to_ring ℚ t)) ≤
      A.local_relative_measure P (encoding_to t) (sub_equiv_congr ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.transfer_map_matrix_compatibility P (encoding_to t) (sub_equiv_congr ⊤ Λ)
  have image := ENNReal.toReal_mono (smith_invariant_finite_of_valuation_finite P (d.summable (encoding_to t) _ (vanishing_product top_vanishing hΛ))) hrel
  have below := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ (encoding_to t)) (sub_equiv_congr (⊤ : A.M.Sub ι) Λ)
  have above := finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring (algebraic_closure_zmod P) (encoding_to t)) (A.red P (sub_equiv_congr (⊤ : A.M.Sub ι) Λ))
  rw [finite_strict_complete_distance.rel_toReal_eq_rank_sub hle, A.preserves_lattice_configuration_box_element, ← smith_invariant_to_real] at image
  rw [A.preserves_lattice_configuration_box_element] at above
  rw [← rank_graph_eq_one, ← rank_graph_eq_one, unit_graph_submodule, unit_graph_submodule, ← matrix_extend_commutes_with_base_change, ← matrix_extend_commutes_with_base_change, ← red_preserves_top_submodule_elimination_and_entropy_3 P, ← A.transfer_map_commutes_with_sup]
  linarith

variable (d : entropy_structure A) (ν : geometric_data A)

theorem dim_graph_kernel_bound (hΛ : A.sub_module_closure_inductive Λ) : d.degree_plus_weighted_log ν (psi_bot_comap (encoding_to t) (sub_equiv_congr ⊤ Λ)) ≤
    d.degree_plus_weighted_log ν (Λ.reindex_T (matrix_map_int_to_ring ℚ t) : A.M.Sub ι) + entropy_bound_m (Fintype.card ι + Fintype.card κ) := by
  have hK := vanishing_integer_map (encoding_to t) (vanishing_product top_vanishing hΛ)
  have cast : matrix_map_int_to_ring ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have atom_2 := d.height_lower_bound_height_and_prime_bounds ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.determinant_column_bound hK
  rw [← cast, d.degree_coe_int_eq hK] at cut
  rw [graph_comap_eq_graph_rational] at atom_2 cut ⊢
  rw [psi_bot_comap, mapped_sub, cast, graph_inter_kernel_eq_bot, graph_map_eq_kernel, d.degree_bot_eq_zero_height_and_prime_bounds_3, Finset.sum_empty] at atom_2
  linarith

def error_term_def (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * entropy_bound_m (m + 2 * n)

theorem dim_sum_inequality_with_error (hΛ : A.sub_module_closure_inductive Λ) {N : ℝ} (hN : 1 ≤ N) (ht : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.degree_plus_weighted_log ν Λ - d.degree_plus_weighted_log ν (mapped_sub (encoding_to t) (sub_equiv_congr ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.local_relative_measure ℓ (encoding_to t) (sub_equiv_congr ⊤ Λ) -
      error_term_def (Fintype.card ι) (Fintype.card κ) N ≤ d.degree_plus_weighted_log ν (Λ.reindex_T (matrix_map_int_to_ring ℚ t) : A.M.Sub ι) := by
  have hS : A.sub_module_closure_inductive (sub_equiv_congr (⊤ : A.M.Sub ι) Λ) := vanishing_product top_vanishing hΛ
  have norm : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (encoding_to t)) N := by
    rintro k (i | j)
    · simpa [encoding_to] using ht k i
    · by_cases h : k = j
      · simpa [encoding_to, h] using hN
      · simpa [encoding_to, h] using zero_le_one.trans hN
  have atom_2 := d.height_lower_bound_height_and_prime_bounds ν (encoding_to t) hS s hs
  have law := d.d_upper_bound hS (zero_lt_one.trans_le hN) norm
  have cut := dim_graph_kernel_bound t d ν hΛ
  have rank : finite_strict_complete_distance.log_cubed_bound (mapped_sub (encoding_to t) (sub_equiv_congr ⊤ Λ)) ≤ Fintype.card κ :=
    (finite_strict_complete_distance.rank_mono_2 le_top).trans_eq (by rw [finite_strict_complete_distance.val_top_formula, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : entropy_bound_m (Fintype.card ι + Fintype.card κ) ≤ entropy_bound_m (Fintype.card ι + 2 * Fintype.card κ) := scaled_c0_times_lambda_sq_is_monotone (by omega)
  rw [d.degree_coe_int_eq hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.degree_additive_height_and_prime_bounds ν top_vanishing hΛ, d.degree_top_eq_zero_height_and_prime_bounds_3, zero_add] at atom_2
  rw [error_term_def]
  linarith

end matrix_submodule_construction
end entropy_decomposition_determinant
