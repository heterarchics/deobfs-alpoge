module
public import Proofs.abel_summation_truncation
public import Proofs.det_truncation_invariance
public import Proofs.cone_measure_telescoping
public import Proofs.binomial_triangular_matrix
public import Proofs.good_matrix_transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.monotone_matrix_coefficients
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n r : ℕ}

def monotone_row_sums (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), α ≤ γ → ∀ k,
    entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j => a (α, j)) k ≤ entropy_decomposition_determinant.measure_minkowski_constructions.tag_of (fun j => a (γ, j)) k

variable {ζ : entropy_decomposition_determinant.measure_minkowski_constructions.greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ n)}

theorem det_and_eval_invariant_under_row_update (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : monotone_row_sums a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → witt_vector_over_Zp p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, α < γ) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hαγ : α < γ := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have kernel_nonzero_2 : α ≠ γ := ne_of_lt hαγ
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l : 1
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne kernel_nonzero_2.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ kernel_nonzero_2, hd]
    · have h := hξ.rel_update Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) kernel_nonzero_2 one_point_weighted_sum_probabilistic_independence_bounds
        (spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies hw')
        (fun k => ha α γ hαγ.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem lower_triangular_unit_det_invariance (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : monotone_row_sums a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p)} (hT : ∀ i j, j < i → T i j = 0)
    (h_mem_filter : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_over_Zp p) := fun s =>
    Matrix.of fun i l => if i ∈ s then
      C i l + ∑ γ ∈ Finset.univ.filter (i < ·), (↑(h_mem_filter i).unit⁻¹ * T i γ) * C γ l else C i l
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_max s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l : 1
        simp [V]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hmax ih
      have hα : α ∉ s := fun h => lt_irrefl α (hmax α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (α < ·), (↑(h_mem_filter α).unit⁻¹ * T α γ) • (V s) γ) := by
        ext i l : 1
        rcases eq_or_ne i α with rfl | hi
        · simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V,
            Matrix.of_apply, if_neg hα, if_pos (Finset.mem_insert_self i s)]
          congr 1
          apply Finset.sum_congr rfl
          intro γ hγ
          have h_eq_gamma : i < γ := (Finset.mem_filter.1 hγ).2
          have : γ ∉ s := fun h => lt_asymm h_eq_gamma (hmax γ h)
          rw [if_neg this]
        · simp only [Matrix.updateRow_ne hi, V, Matrix.of_apply, Finset.mem_insert, hi, false_or]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := det_and_eval_invariant_under_row_update hξ one_point_weighted_sum_probabilistic_independence_bounds ha (w := V s) (by rw [hd]; exact hC) α
        (fun γ => ↑(h_mem_filter α).unit⁻¹ * T α γ) _ fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have h_analyticity_2 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, V, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : j < i := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hji
      rw [hT i j this, zero_mul]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [h_analyticity_2]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) one_point_weighted_sum_probabilistic_independence_bounds
          (spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies (by                       rw [hfd]; exact hC)) h_mem_filter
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

theorem monotonicity_of_coefficients {a : mono_data r} (hra : nonincreasing_in_index p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ open_interval_one_to_p p, a j k μ ≤ a m k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a j k μ ≤ a i.castSucc k μ := ih h2 (by simp [i]; omega) μ hμ
      _ ≤ a i.succ k μ := hra i k μ hμ
      _ = a m k μ := by rw [h1]

theorem truncated_coefficients_satisfy_condition {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : antitone_finitely_supported (m + 1) c) (hrc : nonincreasing_in_index p (scalar_multiple_of_set_sequence c U)) :
    monotone_row_sums (core_morphism_map (m + 1) c) := by
  intro α γ hαγ k
  rw [extract_sequence_from_matrix hc, extract_sequence_from_matrix hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_positive_weight_in_open_interval hUI ok
  have h := monotonicity_of_coefficients hrc hαγ k μ hμ
  simp only [scalar_multiple_of_set_sequence, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

end spectral_character_approximation.cone_evaluation_bounds.monotone_matrix_coefficients

namespace spectral_character_approximation.cone_evaluation_bounds.valuation_transformed_coefficients
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.finsupp_weight_graded_submodule spectral_character_approximation.cone_evaluation_bounds.monotone_matrix_coefficients

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : encoding_function_type W (m + 1)} {Z : Fin (r + 1) → product_finite_type → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem valuation_of_transformed_coefficients (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hξ : full_level_property S U lam m ξ) (hc : antitone_finitely_supported (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : antitone_finitely_supported (m + 1) y)
    (hhy : nonincreasing_in_index p (scalar_multiple_of_set_sequence y U)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun ω α => Z α ω) {x : witt_vector_over_Zp p} (hx : IsUnit x) (v : ℤ) :
    inner_product_form (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => Z α ω) v) (ξ Z (binomial_lower_triangular_matrix r x) (core_morphism_map (m + 1) c)) =
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
  classical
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
    ext i l : 1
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
          hξ.2.pull Z _ 1 _ one_point_weighted_sum_probabilistic_independence_bounds h_lo
            (spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties.diagonal_matrix_scalar_property.unit_det_implies
              (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (binomial_lower_triangular_matrix r (v : witt_vector_over_Zp p)) (core_morphism_map (m + 1) y) := by rw [hM]
  have bound_monotone_exponent : ∀ s : witt_vector_over_Zp p, ξ Z (binomial_lower_triangular_matrix r s) (core_morphism_map (m + 1) y) = ξ Z 1 (core_morphism_map (m + 1) y) := by
    intro s
    have h := lower_triangular_unit_det_invariance hξ.2 one_point_weighted_sum_probabilistic_independence_bounds (truncated_coefficients_satisfy_condition hUI ok hy hhy) (T := binomial_lower_triangular_matrix r s) (C := 1)
      (fun i j hij => (block_triangular_unit_diagonal r s).1 hij) (fun i => by rw [(block_triangular_unit_diagonal r s).2 i]; exact isUnit_one)
      (by rw [Matrix.det_one]; exact isUnit_one)
    rwa [Matrix.mul_one] at h
  rw [h_log_height, bound_monotone_exponent, ← bound_monotone_exponent x]
  exact inner_product_xi_same_x S hU hUI ok hξ hy hc one_point_weighted_sum_probabilistic_independence_bounds x

end spectral_character_approximation.cone_evaluation_bounds.valuation_transformed_coefficients
