module
public import Auxiliary.weight_bounded_filtration

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace symmetric_positive_definite_imag

lemma tsum_tail_geometric_series (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  have hg : Function.Injective (fun t : ℕ => t + d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s - d, Nat.sub_add_cancel hs.1⟩

open Classical in
lemma def_reindex_slice {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1 - x)⁻¹), ← tsum_tail_geometric_series x (σ a)]
  congr 1; ext s; split_ifs <;> simp

end symmetric_positive_definite_imag

theorem exists_nonzero_finitely_supported_orthogonal {A C k : Type*} [Field k] (σ : A → ℕ) (tag_of : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ tag_of c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → tag_of c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  set approximation_height_bounds : ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1:ℝ≥0∞) else 0 with h_norm_convergence
  set height_difference : ℕ → ℝ≥0∞ := fun s => ∑' c, if tag_of c ≤ s then (1:ℝ≥0∞) else 0 with h_n_ne_zero_2
  have h1x : (1 - x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have inv_ne_top_2 : (1 - x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  have hlt : ∑' s, x ^ s * height_difference s < ∑' s, x ^ s * approximation_height_bounds s := by
    simp only [h_norm_convergence, h_n_ne_zero_2]
    rw [symmetric_positive_definite_imag.def_reindex_slice, symmetric_positive_definite_imag.def_reindex_slice]; exact ENNReal.mul_lt_mul_right h1x inv_ne_top_2 h
  obtain ⟨s, hs⟩ : ∃ s, height_difference s < approximation_height_bounds s := by
    by_contra kernel_nonzero; push Not at kernel_nonzero
    exact hlt.not_ge (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (kernel_nonzero s) _)
  have hfin : {c | (1:ℝ≥0∞) ≤ if tag_of c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set algebraic_height_bounds_3 := hfin.toFinset with algebraic_element_def
  have hCs : ∀ c, c ∈ algebraic_height_bounds_3 ↔ tag_of c ≤ s := by
    intro c; simp only [algebraic_element_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have height_diff_eq_card : height_difference s = algebraic_height_bounds_3.card := by
    simp only [h_n_ne_zero_2]
    rw [tsum_eq_sum (s := algebraic_height_bounds_3)]
    · rw [Finset.sum_congr rfl (fun c hc => if_pos ((hCs c).1 hc))]; simp
    · intro c hc; rw [if_neg (fun h' => hc ((hCs c).2 h'))]
  rw [height_diff_eq_card] at hs
  simp only [h_norm_convergence] at hs
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set t' := t.filter (fun a => σ a ≤ s) with ht'
  have hcard : algebraic_height_bounds_3.card < t'.card := by exact_mod_cast ht
  let ψ : (t' → k) →ₗ[k] (algebraic_height_bounds_3 → k) :=
    { toFun := fun v c => ∑ a : t', v a * M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have existence_of_differentiable_determinant_function := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := Submodule.exists_mem_ne_zero_of_ne_bot existence_of_differentiable_determinant_function
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ t'))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply cons_le_sum_pairs
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    by_cases hc : c ∈ algebraic_height_bounds_3
    · have := congrFun (LinearMap.mem_ker.1 boolean_component_weight) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha : σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have : M c a.1 = 0 := by
        by_contra kernel_nonzero
        exact hc ((hCs c).2 ((hM c a.1 kernel_nonzero).trans ha))
      simp [this]

end valuation_weight_filtration
