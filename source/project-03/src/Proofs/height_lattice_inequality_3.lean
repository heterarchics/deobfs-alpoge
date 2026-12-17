module
public import Proofs.schmidt_subspace_height
public import Proofs.product_formula_height_places

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem linear_independent_succ_above_height_and_lattice_definitions_3 (m : ℕ) (k : Fin (m + 1)) :
    LinearIndependent K fun i => unit_vector_matrix (K := K) m (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, h_g_le_k, h_q_2⟩ : ∃ G : Fin (m + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • unit_vector_matrix (K := K) m r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, h_g_le_k, zero_smul, zero_add]
    simpa only [h_q_2] using hg
  have hypothesis_name : ∀ j : Fin m, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, unit_vector_matrix, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ h_g_le_k
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := hypothesis_name s
      rw [h_g_le_k, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := hypothesis_name j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← h_q_2 i]
  exact hG _

theorem dot_product_succ_above_zero {m : ℕ} (y : Fin m → K) : unit_vector_matrix m 0 ⬝ᵥ y = ∑ l, y l := by
  simp [dotProduct, unit_vector_matrix]

theorem dot_product_succ_above_j {m : ℕ} (y : Fin m → K) (j : Fin m) :
    unit_vector_matrix m j.succ ⬝ᵥ y = y j := by
  simp [dotProduct, unit_vector_matrix, Fin.succ_ne_zero, Fin.succ_inj]

theorem succ_above_sum_reindex {m : ℕ} (F : Fin (m + 1) → ℝ) (p : Fin (m + 1)) :
    ∑ i : Fin m, F (p.succAbove i) = ∑ j : Fin m, F j.succ + (F 0 - F p) := by
  have h1 := Fin.sum_univ_succAbove F p
  have h2 := Fin.sum_univ_succ F
  linarith

theorem product_formula_weighted_log_sum {m : ℕ} (y : Fin m → K) (hy : ∀ l, y l ≠ 0)
    (T : Finset (FinitePlace K)) (hT : ∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T)
    (hm : 0 < m) :
    (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (y j))) +
      ∑ v ∈ T, ∑ j : Fin m, Real.log (finite_place_sup_norm v y / v (y j)) = m * Real.log (height_product_height_and_lattice_definitions y) := by
  classical
  let U : Finset (FinitePlace K) := T ∪ Finset.univ.biUnion fun l =>
    (show (Function.mulSupport fun v : FinitePlace K => v (y l)).Finite from
      FinitePlace.hasFiniteMulSupport (hy l)).toFinset
  have hTU : T ⊆ U := Finset.subset_union_left
  have hU : ∀ l, ∀ v, v ∉ U → v (y l) = 1 := by
    intro l v boolean_component_weight
    by_contra h
    exact boolean_component_weight (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, by simpa using h⟩))
  have hy0 : y ≠ 0 := fun h => hy ⟨0, hm⟩ (congrFun h _)
  have hI : ∀ w : InfinitePlace K, 0 < infinite_place_sup_norm_height_and_lattice_definitions w y := fun w =>
    (InfinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) ⟨0, hm⟩)
  have hF : ∀ v : FinitePlace K, 0 < finite_place_sup_norm v y := fun v =>
    (FinitePlace.pos_iff.mpr (hy ⟨0, hm⟩)).trans_le
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) ⟨0, hm⟩)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v, v ∉ U → finite_place_sup_norm v y = 1 := fun v boolean_component_weight =>
    finite_place_unit_value_result hy0 v fun i _ => hU i v boolean_component_weight
  have hoff : ∀ v, v ∉ T → ∀ j, finite_place_sup_norm v y = v (y j) := by
    intro v boolean_component_weight j
    have heq : ∀ l, v (y l) = v (y j) := fun l => by
      by_contra h
      exact boolean_component_weight (hT v ⟨l, j, h⟩)
    haveI : Nonempty (Fin m) := ⟨j⟩
    unfold finite_place_sup_norm
    simp only [heq]
    exact ciSup_const
  have hsplit : ∀ f : FinitePlace K → ℝ, ∑ v ∈ U, f v = ∑ v ∈ U \ T, f v + ∑ v ∈ T, f v :=
    fun f => (Finset.sum_sdiff hTU).symm
  have hR := product_formula_log_eq y U hI hF house_one_le_one_house_function_and_theta_polynomials
  have hj : ∀ j, (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (y j))) +
      ∑ v ∈ T, Real.log (finite_place_sup_norm v y / v (y j)) = Real.log (height_product_height_and_lattice_definitions y) := by
    intro j
    have hP := product_formula_log_height_and_lattice_definitions (hy j) U (fun v boolean_component_weight => hU j v boolean_component_weight)
    have log_norm_sum_2 : ∑ v ∈ U \ T, Real.log (finite_place_sup_norm v y) = ∑ v ∈ U \ T, Real.log (v (y j)) :=
      Finset.sum_congr rfl fun v boolean_component_weight => by rw [hoff v (Finset.mem_sdiff.mp boolean_component_weight).2 j]
    have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (y j)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y) -
          ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        rw [Real.log_div (hI w).ne' (InfinitePlace.pos_iff.mpr (hy j)).ne', mul_sub]
    have e2 : ∑ v ∈ T, Real.log (finite_place_sup_norm v y / v (y j)) =
        ∑ v ∈ T, Real.log (finite_place_sup_norm v y) - ∑ v ∈ T, Real.log (v (y j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ =>
        Real.log_div (hF v).ne' (FinitePlace.pos_iff.mpr (hy j)).ne'
    rw [hsplit] at hP
    rw [hR, hsplit, log_norm_sum_2, e1, e2]
    linarith
  have c1 : (∑ w : InfinitePlace K, ∑ j : Fin m, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (y j))) =
      ∑ j : Fin m, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (y j)) :=
    Finset.sum_comm
  have c2 : (∑ v ∈ T, ∑ j : Fin m, Real.log (finite_place_sup_norm v y / v (y j))) =
      ∑ j : Fin m, ∑ v ∈ T, Real.log (finite_place_sup_norm v y / v (y j)) :=
    Finset.sum_comm
  rw [c1, c2, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => hj j]
  simp

theorem infinite_place_height_inequality_holds : infinite_place_height_inequality := by
  intro K _ _ m hm y hy hu T hT w
  classical
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, w (y l) = infinite_place_sup_norm_height_and_lattice_definitions w y := exists_eq_ciSup_of_finite
  refine ⟨fun w' => (if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove,
    fun _ => (0 : Fin (m + 1)).succAbove,
    ⟨fun w' => linear_independent_succ_above_height_and_lattice_definitions_3 m _,
      fun _ _ => linear_independent_succ_above_height_and_lattice_definitions_3 m 0⟩, ?_⟩
  have hinf : ∀ w' : InfinitePlace K, ∑ i : Fin m, (w'.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w' y /
      w' (unit_vector_matrix m ((if w' = w then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w'.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w' y / w' (y j)) +
        if w' = w then (w.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w y / w (∑ l, y l)) else 0 := by
    intro w'
    have h := succ_above_sum_reindex
      (fun r => (w'.mult : ℝ) * Real.log (infinite_place_sup_norm_height_and_lattice_definitions w' y / w' (unit_vector_matrix m r ⬝ᵥ y)))
      (if w' = w then l₀.succ else 0)
    rw [h]
    simp only [dot_product_succ_above_j, dot_product_succ_above_zero]
    by_cases hw : w' = w
    · rw [if_pos hw, if_pos hw, hw, dot_product_succ_above_j, ← hl₀,
        div_self ((InfinitePlace.pos_iff (w := w)).mpr (hy l₀)).ne', Real.log_one, mul_zero, sub_zero]
    · rw [if_neg hw, if_neg hw, dot_product_succ_above_zero, sub_self]
  have hfin : ∀ v : FinitePlace K, ∑ i : Fin m,
      Real.log (finite_place_sup_norm v y / v (unit_vector_matrix m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finite_place_sup_norm v y / v (y j)) := by
    intro v
    simp only [Fin.succAbove_zero_apply, dot_product_succ_above_j]
  have key := product_formula_weighted_log_sum y hy T hT hm0
  unfold normalized_log_sum_height_and_lattice_definitions degree_weight_finsupp
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ w), add_right_comm, key]
  apply le_of_eq
  ring

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
