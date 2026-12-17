module

public import Proofs.filtration_swap_basis

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

theorem basis_transform_monotone {𝔟 approx_extension : integral_element_structure M} (h : 𝔟 ≤ approx_extension) (g : Matrix (Fin 2) (Fin 2) K) (c : pair_with_step_bound M) :
    𝔟.proj_map_x g c ≤ approx_extension.proj_map_x g c :=
  iSup_mono fun _ => inf_le_inf_right _
    (sup_le_sup_right (sub_map_mono _ (inf_le_inf_right _ (integral_element_structure.lattice_monotone_in_bound h g _))) _)

theorem const_lattice_transform (hg : g.det ≠ 0) (c : pair_with_step_bound M) (S : M.Sub Unit) : (integral_element_structure.const S).proj_map_x g c = c.pair_filter_map Unit S := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 ?_ (by rw [swap_image_rank_one hg, integral_element_structure.const_growth_rate, c.pair_filter_map_preserves_measure])
  rw [filtration_join_formula, decomposition_of_operator]
  refine iSup_le fun j => le_iSup_of_le (c.R - j) (inf_le_inf_right _ (submodule_le_imp_sub_le fun w hw => ?_))
  obtain ⟨x, hx, hx', h⟩ := membership_in_step_infimum.1 hw
  rw [integral_element_structure.const_theta_identity S hg, pi_sub_mem_iff] at hx
  exact mem_sup_iff_exists_sub_submodule_lattice_operations_2.2 ⟨x j, mem_inf_iff_mem_both.2 ⟨hx j, by simpa using hx' j⟩, h⟩

section Cells
variable {c c' : pair_with_step_bound M} {m : ℤ} (hz : c'.z = c.z.is_unit_translation m) (hz' : c'.z' = c.z'.is_unit_translation (-m))
include hz hz'

omit hz' in
private theorem z_shift_identity (k : ℤ) : step_at_integer c'.z k = step_at_integer c.z (k - m) := by
  rw [hz, step_at_integer, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_real_eq_step_integer _ (Int.cast_sub k m).symm]

omit hz in
private theorem z_prime_shift_identity (k : ℤ) : step_at_integer c'.z' k = step_at_integer c.z' (k + m) := by
  rw [hz', step_at_integer, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_real_eq_step_integer _ (m := k + m) (by simp)]

theorem transform_invariant (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) : lead_from_matrix 𝔟 g c' = lead_from_matrix 𝔟 g c := by
  have e : ∀ n N, shift_join (step_at_integer c'.z) n (N + m) = shift_join (step_at_integer c.z) n N := fun n N =>
    congrArg singletons_iInf (funext fun i => by rw [z_shift_identity hz]; congr 1; ring)
  have e' : ∀ n N, const_map_witt_vector_valuation_filtration_2 c' n (N + m) = const_map_witt_vector_valuation_filtration_2 c n N := fun n N =>
    congrArg singletons_iInf (funext fun i => by simp only [z_shift_identity hz, z_prime_shift_identity hz']; congr 2 <;> ring)
  obtain ⟨N, n, h⟩ : ∃ (N : ℤ) (n : ℕ), (c.R ≤ N ∧ N + c.R < n) ∧ c'.R ≤ N + m ∧ N + m + c'.R < n :=
    ⟨c.R + c'.R + m.natAbs, 2 * (c.R + c'.R + m.natAbs) + 1, by omega⟩
  rw [← lead_stabilizes 𝔟 hg h.1.1 h.1.2, ← lead_stabilizes 𝔟 hg h.2.1 h.2.2, lead, lead, submodule_map_by_matrix, submodule_map_by_matrix, add_right_comm, e, e, e']

theorem swap_invariance_of_unit_submodule (S : M.Sub Unit) : (swap c').pair_filter_map Unit S = (swap c).pair_filter_map Unit S := by
  rw [decomposition_of_operator, decomposition_of_operator, ← (Equiv.addRight m).iSup_comp
    (g := fun k => ((S ⊓ step_at_integer (swap c).z k) ⊔ step_at_integer (swap c).z (k + 1)) ⊓ step_at_integer (swap c).z' (-k))]
  refine iSup_congr fun k => ?_
  simp only [swap, z_shift_identity hz, z_prime_shift_identity hz', Equiv.coe_addRight, add_right_comm k 1 m, neg_add, sub_eq_add_neg]

theorem evaluation_independent_of_c (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) : 𝔟.proj_map_x g c' = 𝔟.proj_map_x g c := by
  rw [basis_eq_swap_image, basis_eq_swap_image, transform_invariant hz hz' hg, swap_invariance_of_unit_submodule hz hz']
end Cells

theorem evaluation_independent_of_z_coordinates (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {c c' : pair_with_step_bound M} (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    𝔟.proj_map_x g c' = 𝔟.proj_map_x g c :=
  evaluation_independent_of_c (m := 0) (by simp [hz]) (by simp [hz']) hg 𝔟

theorem proj_map_trivial_when_z_zero (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {c : pair_with_step_bound M} (hz : c.z = 0) : 𝔟.proj_map_x g c = 𝔟.ef (matrix_to_pair g) := by
  have hp : matrix_to_pair g ≠ 0 := fun h => hg (by
    have h₀ : g 0 0 = 0 := congrArg Prod.snd h
    have h₁ : g 0 1 = 0 := neg_eq_zero.1 (congrArg Prod.fst h)
    simp [Matrix.det_fin_two, h₀, h₁])
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 ?_ (by rw [swap_image_rank_one hg, 𝔟.pointwise_equals_global_limit hp])
  let c₀ : pair_with_step_bound M := ⟨c.z, c.z', 0, c.H_dominates_image, hz ▸ is_step_function_matrix_step_filtration_foundations.zero_2⟩
  rw [← evaluation_independent_of_z_coordinates hg 𝔟 (c := c) (c' := c₀) rfl rfl, filtration_join_formula, ← 𝔟.basis_map_one_eq hg]
  refine iSup_le fun j => inf_le_left.trans (submodule_le_imp_sub_le fun w hw => ?_)
  obtain ⟨x, hx, -, h⟩ := membership_in_step_infimum.1 hw
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [step_at_integer_eq_bot_for_large_m c₀.int (by simp), mem_bot_sub_unit_to_submodule_iff, sub_eq_zero] at h
  exact mem_map_iff_submodule_lattice_operations.2 ⟨x, hx, (eval_index_apply (0 : Fin 1) x).trans h.symm⟩

section triangular_matrix_determinant_coefficient_number_field_approximation_and_witt_vectors
variable {e : ℕ} {T : Matrix (Fin e) (Fin e) K} (hT : ∀ i k, i < k → T i k = 0) {y : Fin e → M.W}
  {U : Submodule K M.W} {i : Fin e}
include hT

private theorem triangular_step_minus_diagonal_in_submodule (h : ∀ k < i, y k ∈ U) : base_tag_true M.W T y i - T i i • y i ∈ U := by
  rw [mulVec_apply_x, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine U.sum_mem fun k hk => (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hi => U.smul_mem _ (h k hi)) ?_
  exact fun hi => by rw [hT i k hi, zero_smul]; exact U.zero_mem

private theorem triangular_step_in_submodule (h : ∀ k ≤ i, y k ∈ U) : base_tag_true M.W T y i ∈ U := by
  rw [← sub_add_cancel (base_tag_true M.W T y i) (T i i • y i)]
  exact U.add_mem (triangular_step_minus_diagonal_in_submodule hT fun k hk => h k hk.le) (U.smul_mem _ (h i le_rfl))
end triangular_matrix_determinant_coefficient_number_field_approximation_and_witt_vectors

private theorem lower_triangular_matrix_coefficient_formula {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (e : ℕ) (i k : Fin e) :
    matrix_to_companion_matrix τ e i k = if (k : ℕ) ≤ i then τ 0 0 ^ (k : ℕ) * (matrix_row_to_poly τ 1 ^ (e - 1 - k)).coeff (i - k) else 0 := by
  rw [matrix_to_companion_matrix, matrix_row_to_poly, h, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp

private theorem cell_monotone_in_set {τ : Matrix (Fin 2) (Fin 2) K} (h : τ 0 1 = 0) (hτ : τ.det ≠ 0) (hg : g.det ≠ 0)
    (𝔟 : integral_element_structure M) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) : 𝔟.stab_sup_pi (τ * g) z R j ≤ 𝔟.stab_sup_pi g z R j := by
  have mono := 𝔟.monotone_truncation_map (g := τ * g) (by simp [hτ, hg]) (2 * R + 1)
  refine sup_le (sub_map_le_iff_le_comap.2 ?_) le_sup_right
  rw [inf_comm, integral_element_structure.truncation_submodule, valued_complete_lattice.inf_iSup_distrib mono.directed_le]
  refine iSup_le fun e₀ x' hx' => ?_
  obtain ⟨e, he, he₀⟩ : ∃ e, 2 * R + 1 ≤ e ∧ e₀ ≤ e := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨y, hy, rfl⟩ := mono he₀ hx'.2
  have hT : ∀ i k, i < k → matrix_to_companion_matrix τ e i k = 0 := fun i k hi => by
    rw [lower_triangular_matrix_coefficient_formula h, ite_eq_right (by omega)]
  have j_eq_j_prime : matrix_to_companion_matrix τ e (j.castLE he) (j.castLE he) ≠ 0 := by
    rw [Matrix.det_fin_two, h, zero_mul, sub_zero, mul_ne_zero_iff] at hτ
    simp [lower_triangular_matrix_coefficient_formula h, matrix_row_to_poly, coeff_zero_eq_eval_zero, hτ]
  have hy' : ∀ k : Fin e, ∀ i : Fin (2 * R + 1), (k : ℕ) = i →
      y k ∈ (step_at_integer z (R - i + if i < j then 1 else 0)).submodule_of_sub := fun k i hk => by
    have := (pi_sub_mem_iff _ _).1 hx'.1 i
    rw [trunc_cast_le_explicit he, step_real_eq_step_integer z (m := R - i + if i < j then 1 else 0)
      (by simp [apply_ite (Int.cast (R := ℝ))])] at this
    exact (Fin.ext hk : k = i.castLE he) ▸ this
  have truncation_submodule : base_tag_true M.W (trunc K (2 * R + 1) e) (base_tag_true M.W (matrix_to_companion_matrix τ e) y) ∈ (𝔟.truncation_submodule g (2 * R + 1)).1 :=
    le_iSup (fun e => ((𝔟.b e).reindex_T (matrix_to_companion_matrix g e)).map (trunc K (2 * R + 1) e)) e
      ⟨_, by rwa [SetLike.mem_coe, mem_sub_comap, matrix_apply_mul, ← charpoly_mul_reversal], rfl⟩
  rw [mem_sub_comap, mem_iff_eval_at_unit, eval_index_apply, trunc_cast_le_explicit he]
  rw [trunc_cast_le_explicit he] at truncation_submodule
  refine membership_in_step_infimum.2 ⟨_, Submodule.smul_mem _ (matrix_to_companion_matrix τ e (j.castLE he) (j.castLE he))⁻¹ truncation_submodule, fun i => ?_, ?_⟩
  · refine Submodule.smul_mem _ _ (triangular_step_in_submodule hT fun k hk => ?_)
    have hk' : (k : ℕ) ≤ i := hk
    refine sub_unit_le_implies_mem (step_at_integer_antitone z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs <;> omega
  · beta_reduce
    rw [sub_mem_comm_iff, ← inv_smul_smul₀ j_eq_j_prime (y (j.castLE he)), Pi.smul_apply, ← smul_sub]
    refine Submodule.smul_mem _ _ (triangular_step_minus_diagonal_in_submodule hT fun k hk => ?_)
    have hk' : (k : ℕ) < j := hk
    refine sub_unit_le_implies_mem (step_at_integer_antitone z ?_) (hy' k ⟨k, by omega⟩ rfl)
    simp only [Fin.lt_def]
    split_ifs
    omega

theorem evaluation_invariant_under_row_scaling (hg : g.det ≠ 0) {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M) : 𝔟.proj_map_x g' c = 𝔟.proj_map_x g c := by
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 ?_ (by rw [swap_image_rank_one hg, swap_image_rank_one hg'])
  have e : g' * g⁻¹ * g = g' := Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit
  have triangular_map : (g' * g⁻¹) 0 1 = 0 := by
    have one : (g * g⁻¹) 0 1 = 0 := by rw [Matrix.mul_nonsing_inv g hg.isUnit]; simp
    rw [Matrix.mul_apply] at one ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, one, mul_zero]
  rw [← e]
  refine iSup_mono fun j => inf_le_inf_right _ (cell_monotone_in_set triangular_map (fun h₀ => hg' ?_) hg 𝔟 c.z j)
  rw [← e, Matrix.det_mul, h₀, zero_mul]

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
