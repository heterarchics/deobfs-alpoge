import Proofs.witt_vector_ideal_shift

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace finsupp_weight_graded_submodule

theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : spanning_communicator_condition dep) :
    ∑ l, iterated_power_tower_bounded_height_finiteness p b l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) b := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem weight_bounded_by_index {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : spanning_communicator_condition fun _ : κ => m + 1) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have ratio_le_sum_cross : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem prod_pow_in_ideal_bound {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have house_pow_le_pow_house : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s ratio_le_sum_cross ih =>
    rw [Finset.prod_insert ratio_le_sum_cross, Finset.sum_insert ratio_le_sum_cross]
    exact hmul _ _ _ _ (house_pow_le_pow_house v (b v)) ih

end finsupp_weight_graded_submodule

open finsupp_weight_graded_submodule in
theorem embed_matrix_with_identity : finsupp_weight_graded_submodule := by
  intro sl_condition h_local_bound_2 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := h_local_bound_2 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := sl_condition p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have aeval_homogeneous_scaling_independence_valuation : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [aeval_homogeneous_scaling_independence_valuation, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases ht_result : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, ratio_le_sum_cross, hi, hk⟩ := ht_result
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero ratio_le_sum_cross ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp ratio_le_sum_cross]
    simp [hz]
  push Not at ht_result
  obtain ⟨height_bound_bilinear, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i k, i ∉ A → k ∈ A → iterated_power_tower_bounded_height_finiteness p b (i, k) = 0 := by
    intro i k hi hk
    simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v ratio_le_sum_cross => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (ht_result v ratio_le_sum_cross (h ▸ hi))
    · simp
  have h_bound_108 : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, ← sum_equals_finsupp_weight_finsupp_weight_graded_submodule, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have h_weight_bounded_2 := weight_bounded_by_index (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← height_bound_bilinear i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => house_zero_eq_zero_house_function_and_theta_polynomials i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have H_product_rule := prod_pow_in_ideal_bound (witt_filter_submodule p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ H_product_rule
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) / p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤ θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end bounded_height_framework_2.witt_vector_valuation_filtration
