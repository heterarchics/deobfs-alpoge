module

public import Proofs.polynomial_interpolation_coloring

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.chain_of_boxes

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem le_of_n_mul_le_n_mul_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def finset_sum_over_subtype (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem entropy_univ_eq_g (y : V → P) : finset_sum_over_subtype F y univ = F.g y := by
  refine F.g_eq_of_range_eq (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def consistent_selection_sum (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem consistent_selection_eval {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : consistent_selection_sum S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [consistent_selection_sum, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem inconsistent_selection_zero {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (frame_derivative_formula : v ∈ S) (h : (z u).2 ≠ (z v).2) : consistent_selection_sum S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v frame_derivative_formula).symm)

theorem entropy_insert_bound (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (consistent_selection_sum (insert q S) T) y) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (consistent_selection_sum S T) y) + (finset_sum_over_subtype F y (insert q S) - finset_sum_over_subtype F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, consistent_selection_sum S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v frame_derivative_formula => by_contra fun h => hz (inconsistent_selection_zero T hu frame_derivative_formula h)
  refine le_trans (F.residue_map_abbrev (approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.valuation_bound_indicator_vs_T (consistent_selection_sum S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, consistent_selection_eval hS T h, consistent_selection_eval (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, kernel_nonzero⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact inconsistent_selection_zero T (mem_insert_of_mem hu) (mem_insert_self q S) kernel_nonzero

theorem entropy_union_bound_coupling_measure_entropy (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (consistent_selection_sum (B ∪ S) T) y) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant (consistent_selection_sum S T) y) + (finset_sum_over_subtype F y (B ∪ S) - finset_sum_over_subtype F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := entropy_insert_bound F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem entropy_perm_lower_bound_instance [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    approximation_data_structure_inner_product_convergence (add_params (constant_on_finset_indicator (A := Equiv.Perm M) univ) (indexed_mul (X := fun _ : M => X) T))
      (indexed_mul (X := fun (_ : M) v => X v × M) fun _ => consistent_selection_sum univ T) := by
  refine approximation_data_structure_inner_product_convergence.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [add_params, indexed_mul, constant_on_finset_indicator]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [consistent_selection_eval univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, kernel_nonzero⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (inconsistent_selection_zero T (mem_univ u) (mem_univ v) kernel_nonzero)).symm

theorem log_factorial_lower_bound_coupling_measure_entropy_2 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem entropy_lower_bound_log_minus_one [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (consistent_selection_sum univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : consistent_selection_sum univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (approximation_data_structure_inner_product_convergence.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (consistent_selection_eval univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).map_ne_zero_2 (hT m)
  have h1 := F.residue_map_abbrev (entropy_perm_lower_bound_instance T) y
  rw [F.mul _ _ y (basis_element_nonzero_entropy_decomposition_determinant _) (tensor_product_nonzero_entropy_decomposition_determinant hT), F.stdBasis_x, F.indexed_mul _ hT, F.indexed_mul _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (mk_valuation_data_entropy_decomposition_determinant (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (mk_valuation_data_entropy_decomposition_determinant (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (log_factorial_lower_bound_coupling_measure_entropy_2 (Fintype.card M)) (F.g_nonneg_cone_color_count y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem entropy_multiset_lower_bound_instance [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    approximation_data_structure_inner_product_convergence (consistent_selection_sum univ fun w : Fin n → M => indexed_mul (X := fun _ : Fin n => X) fun i => T (w i))
      (power_2 n (consistent_selection_sum univ T)) := by
  refine approximation_data_structure_inner_product_convergence.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [consistent_selection_eval univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (consistent_selection_eval univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [inconsistent_selection_zero _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (inconsistent_selection_zero T (mem_univ u) (mem_univ o) hi)).symm

theorem entropy_lower_bound_log [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (consistent_selection_sum univ T) y) := by
  refine le_of_n_mul_le_n_mul_add (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := entropy_lower_bound_log_minus_one F (fun w : Fin n → M => indexed_mul (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨tensor_product_nonzero_entropy_decomposition_determinant fun i => hT (w i), by
      rw [F.indexed_mul _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (mk_valuation_data_entropy_decomposition_determinant (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.residue_map_abbrev (entropy_multiset_lower_bound_instance T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem entropy_lower_bound_subset [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (T m) y)) :
    s + finset_sum_over_subtype F y S * Real.log (Fintype.card M) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (consistent_selection_sum S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := entropy_lower_bound_log F T y h
  have h2 := entropy_union_bound_coupling_measure_entropy F T y hS univ
  rw [union_eq_left.2 (subset_univ S), entropy_univ_eq_g] at h2
  linarith

end entropy_decomposition_determinant.chain_of_boxes
