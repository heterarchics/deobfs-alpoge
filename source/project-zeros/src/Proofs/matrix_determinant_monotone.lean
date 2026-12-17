module

public import Proofs.cone_eval_mod_p
public import Proofs.det_truncation_invariance
public import Proofs.witt_vector_frobenius
public import Proofs.cone_measure_telescoping
public import Proofs.binomial_triangular_matrix
public import Proofs.good_matrix_transvection
public import Proofs.indicator_closure_bilinear

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.matrix_determinant_abel_summation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n r : ℕ}

theorem unit_determinant_implies_invertible {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hw : IsUnit w.det) : matrix_linear_independent w :=
  spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies hw

def monotone_sequence_condition (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), γ ≤ α → ∀ k,
    entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j => a (α, j)) k ≤ entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j => a (γ, j)) k

variable {ζ : entropy_decomposition_determinant.measure_minkowski_constructions.greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ n)}

theorem row_update_invariance_matrix_determinant_abel_summation (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : monotone_sequence_condition a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → witt_vector_over_Zp p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, γ < α) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have h_intro_40 : γ < α := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have kernel_nonzero_2 : α ≠ γ := ne_of_gt h_intro_40
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne kernel_nonzero_2.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ kernel_nonzero_2, hd]
    · have h := hξ.rel_update Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) kernel_nonzero_2 one_point_weighted_sum_probabilistic_independence_bounds (unit_determinant_implies_invertible hw')
        (fun k => ha α γ h_intro_40.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem triangular_matrix_functional_invariance (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : monotone_sequence_condition a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hT : ∀ i j, i < j → T i j = 0)
    (h_mem_filter : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let e : Fin (r + 1) → Fin (r + 1) → witt_vector_over_Zp p := fun i j => ↑(h_mem_filter i).unit⁻¹ * T i j
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p) := fun s =>
    Matrix.of fun i => if i ∈ s then C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ else C i
  have v_eq_sum_formula : ∀ s i, i ∈ s → V s i = C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
    fun s i h => by simp only [V]; exact if_pos h
  have eval_split_eq : ∀ s i, i ∉ s → V s i = C i := fun s i h => by simp only [V]; exact if_neg h
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_min s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l
        rw [eval_split_eq ∅ i (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s exists_orthogonal_nilpotent_element ih
      have hα : α ∉ s := fun h => lt_irrefl α (exists_orthogonal_nilpotent_element α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (· < α), e α γ • (V s) γ) := by
        ext i : 1
        rcases eq_or_ne i α with rfl | hi
        · rw [Matrix.updateRow_self, v_eq_sum_formula _ i (Finset.mem_insert_self i s), eval_split_eq s i hα]
          have hsum : ∑ γ ∈ Finset.univ.filter (· < i), e i γ • V s γ =
              ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
            Finset.sum_congr rfl fun γ hγ => by
              rw [eval_split_eq s γ fun h => lt_asymm (Finset.mem_filter.1 hγ).2 (exists_orthogonal_nilpotent_element γ h)]
          rw [hsum]
        · rw [Matrix.updateRow_ne hi]
          by_cases hs : i ∈ s
          · rw [v_eq_sum_formula _ i (Finset.mem_insert_of_mem hs), v_eq_sum_formula s i hs]
          · rw [eval_split_eq _ i (by simp [hi, hs]), eval_split_eq s i hs]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := row_update_invariance_matrix_determinant_abel_summation hξ one_point_weighted_sum_probabilistic_independence_bounds ha (w := V s) (by rw [hd]; exact hC) α (e α) _
        fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_analyticity_2 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, v_eq_sum_formula _ i (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply,
      mul_add, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hA : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), T i j * C j l = T i i * C i l := by
      refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
      have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
      rw [hT i j this, zero_mul]
    have hB : ∑ γ ∈ Finset.univ.filter (· < i), T i i * (e i γ • C γ) l =
        ∑ j ∈ Finset.univ.filter (· < i), T i j * C j l := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [e, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hA, hB, add_comm]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_analyticity_2]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) one_point_weighted_sum_probabilistic_independence_bounds (unit_determinant_implies_invertible (by rw [hfd]; exact hC)) h_mem_filter
    _ = ξ Z C a := hfin

theorem antitone_telescoping_sum {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, antitone_telescoping_sum hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem extract_sequence_from_matrix {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j : Fin (m + 1) => core_morphism_map (m + 1) c (i, j)) l = c i l := by
  have h := antitone_telescoping_sum (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem exists_positive_weight_in_open_interval {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) :
    ∃ μ ∈ open_interval_one_to_p p, 0 < combined_subspace U μ := by
  by_contra kernel_nonzero_2
  push_neg at kernel_nonzero_2
  have h0 : combined_subspace U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (kernel_nonzero_2 μ (hUI hμ)) (by positivity)
    · simp [combined_subspace, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [inner_product_module_map_teichmuller] at h

theorem constructed_sequence_monotonicity {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) (hfc : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U)) :
    monotone_sequence_condition (core_morphism_map (m + 1) c) := by
  intro α γ h_intro_40 k
  rw [extract_sequence_from_matrix hc, extract_sequence_from_matrix hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_positive_weight_in_open_interval hUI ok
  have h := monotone_degree_bound_matrix_determinant_and_truncation hfc h_intro_40 k μ hμ
  simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

theorem telescoping_sum_difference_matrix_determinant_abel_summation (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, telescoping_sum_difference_matrix_determinant_abel_summation f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem min_as_double_indicator_sum {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (bilinear_form_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [min_as_double_indicator_sum (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [telescoping_sum_difference_matrix_determinant_abel_summation f i n hi', telescoping_sum_difference_matrix_determinant_abel_summation g i n hi', bilinear_form_neg_left, hgn, sub_zero, sub_zero]

theorem abel_summation_fin_version (n : ℕ) (f g : ℕ → ℝ) (bilinear_form_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g bilinear_form_neg_left hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end spectral_character_approximation.cone_evaluation_bounds.matrix_determinant_abel_summation

namespace spectral_character_approximation.cone_evaluation_bounds.pairing_congruence_quotient
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule spectral_character_approximation.cone_evaluation_bounds.matrix_determinant_abel_summation

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem pairing_congruence_on_subgroup (hUI : U ⊆ open_interval_one_to_p p) (hξ : full_level_property S U lam m ξ) (hc : antitone_finitely_supported (m + 1) c)
    {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : antitone_finitely_supported (m + 1) c') (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω)
    {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hw : matrix_linear_independent w) :
    inner_product_form (ξ Z w (core_morphism_map (m + 1) c)) (ξ Z w (core_morphism_map (m + 1) c')) = cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence c U) (scalar_multiple_of_set_sequence c' U) := by
  rw [hξ.2.gram Z w _ _ one_point_weighted_sum_probabilistic_independence_bounds hw, Fintype.sum_prod_type]
  unfold cone_pairing_sum
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (core_morphism_map (m + 1) c (α, j) : ℝ) *
      measure_minkowski_constructions.cross_sum_p_adic (Fin (r + 1)) (m + 1) (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) (α, j) (β, k) * (core_morphism_map (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (core_morphism_map (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) * (core_morphism_map (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [measure_minkowski_constructions.cross_sum_p_adic, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [measure_minkowski_constructions.cross_sum_p_adic, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), antitone_finitely_supported (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (core_morphism_map (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) * (core_morphism_map (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
    intro j k
    simp only [core_morphism_map]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [abel_summation_fin_version (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [additive_combinatorics_sieve.Cone.cross_sum_p_adic, scalar_multiple_of_set_sequence, additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities.closure_scalar_mul, additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities.closure_of_indicator hUI,
    additive_combinatorics_sieve.Cone.cone_coefficient_and_variance_identities.bilinear_form_scalar_mul_cone_coefficient_and_variance_identities]
  rw [Finset.sum_mul]

theorem pairing_with_unit_shift (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (hξ : full_level_property S U lam m ξ)
    (hc : antitone_finitely_supported (m + 1) c) (hfc : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : antitone_finitely_supported (m + 1) y) (hfy : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U))
    (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {x : witt_vector_over_Zp p} {v : ℤ} (hxv : IsUnit (x - (v : witt_vector_over_Zp p))) :
    inner_product_form (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω) v) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) =
      cone_pairing_sum_reversed p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
  classical
  obtain ⟨C, T₁, T₂, hC, h1, h2, analytic_approx, h_t2_bound, iterated_tower_bounds_2, t2_right_inverse⟩ := lu_decomposition r x (v : witt_vector_over_Zp p) hxv
  have hE : uniform_random_variable fun ω => binomial_power_matrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := elementary_map_preserves_property one_point_weighted_sum_probabilistic_independence_bounds _
  have existence_special_eigenvector : ∀ α ω, binomial_power_matrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((binomial_lower_triangular_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [binomial_power_matrix, Matrix.mulVec, dotProduct, binomial_lower_triangular_matrix]
    push_cast
    rfl
  have hL : (fun α ω => binomial_power_matrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((binomial_lower_triangular_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact existence_special_eigenvector α ω
  have h_lo : uniform_random_variable fun ω α => ∑ β, (((binomial_lower_triangular_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((binomial_lower_triangular_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => binomial_power_matrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (existence_special_eigenvector α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)) *
      (binomial_lower_triangular_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → witt_vector_over_Zp p) = binomial_lower_triangular_matrix r (v : witt_vector_over_Zp p) := by
    rw [Matrix.one_mul]
    ext i l
    simp only [Matrix.map_apply, binomial_lower_triangular_matrix]
    push_cast
    rfl
  have h_log_height : cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω) v = ξ Z (binomial_lower_triangular_matrix r (v : witt_vector_over_Zp p)) (core_morphism_map (m + 1) y) :=
    calc cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω) v
        = S.truncation_defect (combined_subspace U) (m + 1) (fun α ω => binomial_power_matrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (core_morphism_map (m + 1) y) := cone_equality_with_scaled_measure S hy hU hUI hE
      _ = ξ (fun α ω => binomial_power_matrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (core_morphism_map (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((binomial_lower_triangular_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (core_morphism_map (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (binomial_lower_triangular_matrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → witt_vector_over_Zp p))
            (core_morphism_map (m + 1) y) :=
          hξ.2.pull Z _ 1 _ one_point_weighted_sum_probabilistic_independence_bounds h_lo (unit_determinant_implies_invertible (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (binomial_lower_triangular_matrix r (v : witt_vector_over_Zp p)) (core_morphism_map (m + 1) y) := by rw [hM]
  have e2 : binomial_lower_triangular_matrix r x = T₂.submatrix Fin.rev Fin.rev * C.submatrix Fin.rev id := by
    refine Matrix.ext fun i l => ?_
    have h := congrFun (congrFun h2 (Fin.rev i)) l
    simp only [Matrix.submatrix_apply, id, Fin.rev_rev, Matrix.mul_apply] at h ⊢
    rw [h]
    exact Fintype.sum_equiv Fin.revPerm (fun k => T₂ (Fin.rev i) k * C k l)
      (fun j => T₂ (Fin.rev i) (Fin.rev j) * C (Fin.rev j) l) (fun k => by simp)
  have hC' : IsUnit (C.submatrix Fin.rev id).det := by
    have h := congrArg Matrix.det e2
    rw [elementary_matrix_det_eq_one, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have antitone_rev_coeff : antitone_finitely_supported (m + 1) fun i => c (Fin.rev i) := ⟨fun i => hc.1 _, fun i j hj => hc.2 _ j hj⟩
  have h_sum_filter : ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c) = ξ Z C (core_morphism_map (m + 1) fun i => c (Fin.rev i)) := by
    rw [e2, triangular_matrix_functional_invariance (T := T₂.submatrix Fin.rev Fin.rev) (C := C.submatrix Fin.rev id) hξ.2 one_point_weighted_sum_probabilistic_independence_bounds (constructed_sequence_monotonicity hUI ok hc hfc) (fun i j hij => iterated_tower_bounds_2 (Fin.rev_lt_rev.mpr hij))
      (fun i => t2_right_inverse _) hC']
    have hs := hξ.2.sub Z C Fin.revPerm.toEmbedding (core_morphism_map (m + 1) fun i => c (Fin.rev i)) one_point_weighted_sum_probabilistic_independence_bounds (unit_determinant_implies_invertible hC)
      (fun q hq => (hq ⟨Fin.rev q.1, by simp⟩).elim)
    have hw : (fun q : Fin (r + 1) × Fin (m + 1) =>
        core_morphism_map (m + 1) (fun i => c (Fin.rev i)) (Fin.revPerm.toEmbedding q.1, q.2)) = core_morphism_map (m + 1) c := by
      funext q
      simp [core_morphism_map]
    rw [hw] at hs
    exact hs.symm
  rw [h_log_height, h1, triangular_matrix_functional_invariance (T := T₁) (C := C) hξ.2 one_point_weighted_sum_probabilistic_independence_bounds (constructed_sequence_monotonicity hUI ok hy hfy)
    (fun i j hij => analytic_approx (OrderDual.toDual_lt_toDual.mpr hij)) h_t2_bound hC, h_sum_filter,
    pairing_congruence_on_subgroup S hUI hξ hy antitone_rev_coeff one_point_weighted_sum_probabilistic_independence_bounds (unit_determinant_implies_invertible hC)]
  rfl

end spectral_character_approximation.cone_evaluation_bounds.pairing_congruence_quotient
