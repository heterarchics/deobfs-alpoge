module
public import Proofs.mapped_step_submodule
public import Proofs.pi_map_submodule_rank
public import Proofs.step_filtration_foundations
public import Proofs.submodule_lattice_operations
public import Proofs.complete_metric_smul_module
public import Proofs.step_function_operations

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem step_above_threshold_is_bot_step_function_submodule_bounds {z : M.F} {pair_relation_def : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) {a : ℝ} (ha : (pair_relation_def : ℝ) + 1 ≤ a) :
    z.step a = ⊥ := by
  have h := z.anti ha
  rw [hz.2.2] at h
  exact le_bot_iff.1 h

theorem step_below_threshold_is_top_step_function_submodule_bounds {z : M.F} {pair_relation_def : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) {a : ℝ} (ha : a ≤ -(pair_relation_def : ℝ)) :
    z.step a = ⊤ := by
  have h := z.anti ha
  rw [hz.2.1] at h
  exact top_le_iff.1 h

theorem step_of_shifted_decomposition (z : M.F) (pair_relation_def q : ℕ) (a : ℝ) :
    (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a = singletons_iInf fun i : Fin q => z.step (a - (i : ℕ) - pair_relation_def) := by
  rw [step_shift]
  congr 1

theorem coeff_X_pow_evaluation (k e q : ℕ) (y : Fin e → M.W) (i : Fin q) :
    base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) e q) y i =
      if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k < e then y ⟨(i : ℕ) - k, h.2⟩ else 0 := by
  rw [mulVec_apply_x]
  simp only [poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, h.2⟩]
    · rw [if_pos (by simp only; omega), one_smul]
    · intro j _ hj
      rw [if_neg, zero_smul]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_smul]
    intro hij
    exact h ⟨by omega, by have := j.isLt; omega⟩

theorem trivial_submodule_implies_zero {S : M.Sub Unit} (hS : S = ⊥) {w : M.W} (hw : (fun _ : Unit => w) ∈ S.1) :
    w = 0 := by
  subst hS
  exact congrFun (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x.1 hw) ()

theorem step_of_shifted_at_integer {z : M.F} {pair_relation_def : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) {q c : ℕ} (hc : 2 * pair_relation_def ≤ c) (cq_ne_zero : c ≤ q) :
    (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step (c : ℝ) = mapped_submodule_with_step q pair_relation_def (c - 2 * pair_relation_def) (reverse_window_sequence z pair_relation_def) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 * pair_relation_def := ⟨c - 2 * pair_relation_def, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold mapped_submodule_with_step reverse_window_sequence
  rw [step_of_shifted_decomposition, step_shift]
  apply matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations
  intro x
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_mem_iff]
  constructor
  · intro hx
    refine ⟨base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q)
      (fun j => if h : k + (j : ℕ) < q then x ⟨k + j, h⟩ else 0), ?_,
      fun i => if k + 2 * pair_relation_def ≤ (i : ℕ) then x i else 0, ?_, ?_⟩
    · refine Submodule.mem_map_of_mem ((matrix_step_filtration_foundations.pi_mem_iff_forall _ _).2 fun j => ?_)
      have h : k + (j : ℕ) < q := by have := j.isLt; omega
      have hj := hx ⟨k + j, h⟩
      have e : ((k + 2 * pair_relation_def : ℕ) : ℝ) - (((⟨k + j, h⟩ : Fin q) : ℕ) : ℝ) - pair_relation_def = pair_relation_def - ((j : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e] at hj
      simpa only [dif_pos h] using hj
    · rw [matrix_step_filtration_foundations.pi_mem_iff_forall]
      intro i
      by_cases hi : k + 2 * pair_relation_def ≤ (i : ℕ)
      · have hle : ((k + 2 * pair_relation_def : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ 0 := by
          have : ((k + 2 * pair_relation_def : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
          linarith
        rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, if_pos hle]
        exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _
      · simp only [if_neg hi]
        exact Submodule.zero_mem _
    · funext i
      rw [Pi.add_apply, coeff_X_pow_evaluation]
      by_cases hi : k + 2 * pair_relation_def ≤ (i : ℕ)
      · rw [dif_neg (by omega), if_pos hi, zero_add]
      · rw [if_neg hi, add_zero]
        by_cases hk : k ≤ (i : ℕ)
        · rw [dif_pos ⟨hk, by omega⟩, dif_pos (by omega)]
          congr 1
          ext
          simp only
          omega
        · rw [dif_neg (by omega)]
          refine (trivial_submodule_implies_zero (step_above_threshold_is_bot_step_function_submodule_bounds hz ?_) (hx i)).symm
          have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
          push_cast
          linarith
  · rintro ⟨u, hu, w, hw, rfl⟩ i
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hy hw
    have hsplit : (fun _ : Unit => (base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q) y + w) i) =
        (fun _ : Unit => base_tag_true M.W (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q) y i) + fun _ : Unit => w i := rfl
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · rw [coeff_X_pow_evaluation]
      split_ifs with h
      · have h_rxj_in_o := hy ⟨(i : ℕ) - k, h.2⟩
        have e : (pair_relation_def : ℝ) - (((⟨(i : ℕ) - k, h.2⟩ : Fin (2 * pair_relation_def)) : ℕ) : ℝ) =
            ((k + 2 * pair_relation_def : ℕ) : ℝ) - ((i : ℕ) : ℝ) - pair_relation_def := by
          simp only [Nat.cast_sub h.1]
          push_cast
          ring
        rw [e] at h_rxj_in_o
        exact h_rxj_in_o
      · exact Submodule.zero_mem _
    · have hle : (0 : M.F).step (((k + 2 * pair_relation_def : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤
          z.step (((k + 2 * pair_relation_def : ℕ) : ℝ) - ((i : ℕ) : ℝ) - pair_relation_def) := by
        rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
        split_ifs with h0
        · rw [step_below_threshold_is_top_step_function_submodule_bounds hz (by linarith)]
        · exact bot_le
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem.1 hle _ (hw i)

theorem step_depends_only_on_ceil_step_function_submodule_bounds {z : M.F} {pair_relation_def : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) (q : ℕ) (a : ℝ) :
    (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step a = (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [step_of_shifted_decomposition, step_of_shifted_decomposition]
  congr 1
  funext i
  rw [hz.1 (a - ((i : ℕ) : ℝ) - pair_relation_def), hz.1 (((⌈a⌉ : ℤ) : ℝ) - ((i : ℕ) : ℝ) - pair_relation_def)]
  simp only [Int.ceil_sub_natCast, Int.ceil_intCast]

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds
