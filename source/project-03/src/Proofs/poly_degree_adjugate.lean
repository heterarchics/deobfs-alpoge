module
public import Proofs.bounded_kernel_lift_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.bounded_integral_presentation

open MvPolynomial Matrix Polynomial

theorem poly_mul_degree_bound {R : Type*} [CommRing R] {p q : R[X]} {a b : ℕ}
    (hp : p.degree ≤ a) (hq : q.degree < b) : (p * q).degree < (a + b : ℕ) := by
  rcases eq_or_ne q 0 with rfl | zero_character_bounded_denominator
  · simp
  refine (Polynomial.degree_mul_le p q).trans_lt ?_
  rw [Polynomial.degree_eq_natDegree zero_character_bounded_denominator] at hq ⊢
  have hq' : q.natDegree < b := by exact_mod_cast hq
  calc p.degree + (q.natDegree : WithBot ℕ) ≤ (a : WithBot ℕ) + (q.natDegree : WithBot ℕ) :=
        add_le_add_left hp _
    _ < (a + b : ℕ) := by norm_cast; omega

theorem poly_degree_cancellation {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]} {e E : ℕ}
    (hp : p.degree = e) (h : (p * q).degree < (e + E : ℕ)) : q.degree < E := by
  rcases eq_or_ne q 0 with rfl | zero_character_bounded_denominator
  · simp
  rw [Polynomial.degree_mul, hp, Polynomial.degree_eq_natDegree zero_character_bounded_denominator] at h
  rw [Polynomial.degree_eq_natDegree zero_character_bounded_denominator]
  have : e + q.natDegree < e + E := by exact_mod_cast h
  exact_mod_cast (by omega : q.natDegree < E)

variable {k : Type} [Field k] {n : ℕ}

theorem fin_succ_equiv_degree_bound {f : MvPolynomial (Fin (n + 1)) k} {N : ℕ} (h : f = 0 ∨ f.degreeOf 0 < N) :
    (finSuccEquiv k n f).degree < N := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [degree_finSuccEquiv hf]
  exact_mod_cast h.resolve_left hf

theorem fin_succ_equiv_degree_exact {Δ : MvPolynomial (Fin (n + 1)) k}
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) : (finSuccEquiv k n Δ).degree = Δ.totalDegree := by
  have h_ne_zero_right : Δ ≠ 0 := fun h => hΔ (by simp [h])
  rw [degree_finSuccEquiv h_ne_zero_right]
  congr 1
  refine le_antisymm (degreeOf_le_totalDegree Δ 0) ?_
  have := monomial_le_degreeOf 0 (mem_support_iff.mpr hΔ)
  simpa using this

theorem fin_succ_equiv_degree_le_total (f : MvPolynomial (Fin (n + 1)) k) :
    (finSuccEquiv k n f).degree ≤ f.totalDegree := by
  refine (Polynomial.degree_le_natDegree).trans ?_
  rw [natDegree_finSuccEquiv]
  exact_mod_cast degreeOf_le_totalDegree f 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Finset ι} {Δ : MvPolynomial (Fin (n + 1)) k}
  {c : Matrix T ι (MvPolynomial (Fin (n + 1)) k)}

theorem matrix_vec_mul_diagonal_decomposition (hdiag : ∀ i j : T, c i j = if i = j then Δ else 0)
    (u : ι → MvPolynomial (Fin (n + 1)) k) (i : T) :
    (c *ᵥ u) i = Δ * u i + ∑ j ∈ Finset.univ.filter (· ∉ T), c i j * u j := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort T]
  simp [hdiag]

def adjugate_column_def (c : Matrix T ι (MvPolynomial (Fin (n + 1)) k)) (Δ : MvPolynomial (Fin (n + 1)) k) (j : ι) :
    ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => if i = j then Δ else if h : i ∈ T then -c ⟨i, h⟩ j else 0

theorem adjugate_column_orthogonality (hdiag : ∀ i j : T, c i j = if i = j then Δ else 0) {j : ι} (hj : j ∉ T) :
    c *ᵥ adjugate_column_def c Δ j = 0 := by
  funext i
  rw [matrix_vec_mul_diagonal_decomposition hdiag, Finset.sum_eq_single j]
  · have hij : (i : ι) ≠ j := fun h => hj (h ▸ i.2)
    simp [adjugate_column_def, hij]
    ring
  · intro b hb hbj
    have h_ball_bound_2 : b ∉ T := (Finset.mem_filter.mp hb).2
    simp [adjugate_column_def, hbj, h_ball_bound_2]
  · intro h
    simp [hj] at h

omit [Fintype ι] in
theorem adjugate_column_degree_bound {E : ℕ} (total_degree_bound_5 : Δ.totalDegree ≤ E) (h_ce_upper : ∀ i j, (c i j).totalDegree ≤ E)
    (j i : ι) : (adjugate_column_def c Δ j i).totalDegree ≤ E := by
  unfold adjugate_column_def
  split_ifs with h1 h2
  · exact total_degree_bound_5
  · rw [totalDegree_neg]; exact h_ce_upper _ _
  · simp

theorem solution_degree_decomposition (log_height_division_bound : mv_poly_division_remainder) (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0)
    (hdiag : ∀ i j : T, c i j = if i = j then Δ else 0) {E : ℕ} (total_degree_bound_5 : Δ.totalDegree ≤ E)
    (h_ce_upper : ∀ i j, (c i j).totalDegree ≤ E) (x : ι → MvPolynomial (Fin (n + 1)) k)
    (r : T → MvPolynomial (Fin (n + 1)) k) (hr : ∀ i, (finSuccEquiv k n (r i)).degree < Δ.totalDegree)
    (hx : c *ᵥ x = r) :
    ∃ y, c *ᵥ y = r ∧ (∀ i, (finSuccEquiv k n (y i)).degree < E) ∧
      x - y ∈ Submodule.span (MvPolynomial (Fin (n + 1)) k)
        {v | c *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ E} := by
  classical
  have matrix_entry_decomp : ∀ j, ∃ q r', x j = Δ * q + r' ∧ q.totalDegree ≤ (x j).totalDegree ∧
      r'.totalDegree ≤ (x j).totalDegree ∧ (r' = 0 ∨ r'.degreeOf 0 < Δ.totalDegree) :=
    fun j => log_height_division_bound k n Δ (x j) hΔ
  choose q r' hqr _ _ hr' using matrix_entry_decomp
  set w : ι → MvPolynomial (Fin (n + 1)) k := ∑ j, (if j ∈ T then 0 else q j) • adjugate_column_def c Δ j with hw
  have h_aeval_eq_submodule : c *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ T
    · simp [hj]
    · rw [Matrix.mulVec_smul, adjugate_column_orthogonality hdiag hj, smul_zero]
  have h_smul_eq_3 : c *ᵥ (x - w) = r := by rw [Matrix.mulVec_sub, hx, h_aeval_eq_submodule, sub_zero]
  have h_w_formula : ∀ j ∉ T, w j = q j * Δ := by
    intro j hj
    rw [hw, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [hj, adjugate_column_def]
    · intro b _ hbj
      by_cases hb : b ∈ T
      · simp [hb]
      · simp [hb, adjugate_column_def, Ne.symm hbj, hj]
    · simp
  have h_valuation_bound_4 : ∀ j ∉ T, (finSuccEquiv k n ((x - w) j)).degree < Δ.totalDegree := by
    intro j hj
    have : (x - w) j = r' j := by rw [Pi.sub_apply, h_w_formula j hj, hqr j]; ring
    rw [this]
    exact fin_succ_equiv_degree_bound (hr' j)
  refine ⟨x - w, h_smul_eq_3, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ T
    · have h1 := congrFun h_smul_eq_3 ⟨i, hi⟩
      rw [matrix_vec_mul_diagonal_decomposition hdiag] at h1
      have h2 : Δ * (x - w) i =
          r ⟨i, hi⟩ - ∑ j ∈ Finset.univ.filter (· ∉ T), c ⟨i, hi⟩ j * (x - w) j := by
        rw [← h1]; ring
      have h3 := congrArg (finSuccEquiv k n) h2
      rw [map_mul, map_sub, map_sum] at h3
      refine poly_degree_cancellation (fin_succ_equiv_degree_exact hΔ) (E := E) ?_
      rw [h3]
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (hr _).trans_le (by exact_mod_cast Nat.le_add_right _ _)
      · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro j hj
        rw [map_mul]
        refine (poly_mul_degree_bound ((fin_succ_equiv_degree_le_total _).trans
          (by exact_mod_cast h_ce_upper _ _)) (h_valuation_bound_4 j (Finset.mem_filter.mp hj).2)).trans_le ?_
        rw [Nat.add_comm]
    · exact (h_valuation_bound_4 i hi).trans_le (by exact_mod_cast total_degree_bound_5)
  · rw [sub_sub_cancel, hw]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j ∈ T
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨adjugate_column_orthogonality hdiag hj, adjugate_column_degree_bound total_degree_bound_5 h_ce_upper j⟩)

end bounded_height_framework.bounded_integral_presentation
