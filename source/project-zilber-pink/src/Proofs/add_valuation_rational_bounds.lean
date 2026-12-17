import Mathlib
import Proofs.ten_var_poly_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.additive_valuation_integer

open MvPolynomial

section Val

variable {K : Type} [Field K]

theorem add_valuation_nat_nonneg_additive_valuation_integer (v : AddValuation K (WithTop ℤ)) (boolean_component_weight : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (r : ℕ) : 0 ≤ v (r : K) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [boolean_component_weight r hr]

theorem add_valuation_int_eq_zero (v : AddValuation K (WithTop ℤ)) (boolean_component_weight : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0)
    (n : ℤ) (hn : n ≠ 0) : v (n : K) = 0 := by
  rcases n with m | m
  · have hm : m ≠ 0 := by rintro rfl; exact hn rfl
    simpa using boolean_component_weight m hm
  · rw [Int.cast_negSucc, AddValuation.map_neg]
    exact boolean_component_weight (m + 1) (Nat.succ_ne_zero m)

theorem add_valuation_rat_nonneg (v : AddValuation K (WithTop ℤ))
    (boolean_component_weight : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (q : ℚ) : 0 ≤ v (q : K) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [Rat.cast_def, AddValuation.map_div, boolean_component_weight _ q.den_ne_zero, sub_zero,
    add_valuation_int_eq_zero v boolean_component_weight _ (Rat.num_ne_zero.mpr hq)]

theorem add_valuation_davenport_like_bound [CharZero K] (v : AddValuation K (WithTop ℤ))
    (boolean_component_weight : ∀ r : ℕ, r ≠ 0 → v (r : K) = 0) (a : Fin 4 → K) (m : WithTop ℤ) (hm : m ≠ ⊤)
    (c : Fin 4 → ℕ) (hc : Function.Injective c)
    (hP : ∀ r, m < v (∑ k, a k * (c r : K) ^ (k : ℕ))) : ∀ k, m < v (a k) := by
  classical
  set V : Matrix (Fin 4) (Fin 4) ℚ := Matrix.vandermonde (fun r => (c r : ℚ)) with hV
  have differentiability_of_matrix_determinant : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, hV, Matrix.det_vandermonde_ne_zero_iff]
    intro r s h
    exact hc (Nat.cast_injective (R := ℚ) h)
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V differentiability_of_matrix_determinant
  let f : ℚ →+* K := Rat.castHom K
  have is_unit_preserved_under_ring_map : (V⁻¹).map f * V.map f = 1 := by
    rw [← Matrix.map_mul, hWV, Matrix.map_one _ f.map_zero f.map_one]
  have ha : a = Matrix.mulVec ((V⁻¹).map f) (Matrix.mulVec (V.map f) a) := by
    rw [Matrix.mulVec_mulVec, is_unit_preserved_under_ring_map, Matrix.one_mulVec]
  intro k
  have hk : a k = ∑ r, f (V⁻¹ k r) * ∑ j, a j * (c r : K) ^ (j : ℕ) := by
    conv_lhs => rw [ha]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hV, Matrix.vandermonde_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, mul_comm]
  rw [hk]
  apply AddValuation.map_lt_sum v hm
  intro r _
  rw [AddValuation.map_mul]
  calc m < v (∑ j, a j * (c r : K) ^ (j : ℕ)) := hP r
    _ ≤ v (f (V⁻¹ k r)) + v (∑ j, a j * (c r : K) ^ (j : ℕ)) :=
      le_add_of_nonneg_left (add_valuation_rat_nonneg v boolean_component_weight _)

end Val

end elliptic_torsion_conjecture.X.additive_valuation_integer

namespace elliptic_torsion_conjecture.X.additive_valuation_integer

open MvPolynomial elliptic_torsion_conjecture.E

theorem aeval_polynomial_identity {K : Type} [Field K] (x : Fin 10 → K) (μ c : ℕ) :
    aeval x (auxiliary_poly_mu_c μ c) = ∑ k : Fin 4, ![(μ.factorial : K) * aeval x discriminant_poly_second_half_variable ^ (μ + 1),
      aeval x (weighted_mv_polynomial μ 2), aeval x (weighted_mv_polynomial μ 3), aeval x (weighted_mv_polynomial μ 4)] k * (c : K) ^ (k : ℕ) := by
  simp [auxiliary_poly_mu_c, Fin.sum_univ_succ, elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution]
  ring

theorem valuation_min_selection_exists : elliptic_torsion_conjecture.X.valuation_min_selection := by
  intro K _ _ ι _ nu norm_sq_eq_4 x μ ht hg
  classical
  set t := aeval x discriminant_poly_second_half_variable with h_t_def_2
  set a : Fin 4 → K := ![(μ.factorial : K) * t ^ (μ + 1), aeval x (weighted_mv_polynomial μ 2),
    aeval x (weighted_mv_polynomial μ 3), aeval x (weighted_mv_polynomial μ 4)] with a_norm_sq
  set m : ι → WithTop ℤ := fun j => min (nu j (t ^ (μ + 1)))
    (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (weighted_mv_polynomial μ i))) with m_def_15
  have hfac : ∀ j, nu j (μ.factorial : K) = 0 := fun j => norm_sq_eq_4 j _ (Nat.factorial_ne_zero μ)
  have ha0 : ∀ j, nu j (a 0) = nu j (t ^ (μ + 1)) := by
    intro j; simp [a_norm_sq, AddValuation.map_mul, hfac]
  have h_ne_top : ∀ j, m j ≠ ⊤ := by
    intro j h
    have h1 : nu j (t ^ (μ + 1)) = ⊤ := by
      simp only [m_def_15, min_eq_top] at h; exact h.1
    rw [AddValuation.top_iff] at h1
    exact ht (pow_eq_zero_iff (Nat.succ_ne_zero μ) |>.mp h1)
  have hle : ∀ j k, m j ≤ nu j (a k) := by
    intro j k
    have hI : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), m j ≤ nu j (aeval x (weighted_mv_polynomial μ i)) :=
      fun i hi => (min_le_right _ _).trans (Finset.inf_le (f := fun i => nu j (aeval x (weighted_mv_polynomial μ i))) hi)
    fin_cases k
    · show m j ≤ nu j (a 0)
      rw [ha0 j]; exact min_le_left _ _
    · exact hI 2 (by decide)
    · exact hI 3 (by decide)
    · exact hI 4 (by decide)
  have exists_orthogonal_nilpotent_element : ∀ j, (∀ k, m j < nu j (a k)) → False := by
    intro j h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [ha0 j] at h0
    simp only [a_norm_sq, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h1 h2 h3
    have : m j < m j := by
      conv_rhs => rw [m_def_15]
      refine lt_min h0 ?_
      simp only [Finset.inf_insert, Finset.inf_singleton]
      exact lt_inf_iff.mpr ⟨h1, lt_inf_iff.mpr ⟨h2, h3⟩⟩
    exact lt_irrefl _ this
  have independent_on_Z : ∀ j (c : ℕ), m j ≤ nu j (∑ k, a k * (c : K) ^ (k : ℕ)) := by
    intro j c
    apply AddValuation.map_le_sum
    intro k _
    rw [AddValuation.map_mul]
    have : 0 ≤ nu j ((c : K) ^ (k : ℕ)) := by
      rw [← Nat.cast_pow]; exact add_valuation_nat_nonneg_additive_valuation_integer _ (norm_sq_eq_4 j) _
    exact (hle j k).trans (le_add_of_nonneg_right this)
  set n := 3 * Fintype.card ι + 1 with hn
  set B : ι → Finset ℕ := fun j =>
    (Finset.range n).filter (fun c => m j < nu j (∑ k, a k * (c : K) ^ (k : ℕ))) with filter_set
  have hB : ∀ j, (B j).card ≤ 3 := by
    intro j
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (B j).card by omega)
    apply exists_orthogonal_nilpotent_element j
    refine add_valuation_davenport_like_bound (nu j) (norm_sq_eq_4 j) a (m j) (h_ne_top j) (fun r => s.orderEmbOfFin hcard r)
      (s.orderEmbOfFin hcard).injective ?_
    intro r
    have hr := hs (s.orderEmbOfFin_mem hcard r)
    exact (Finset.mem_filter.mp hr).2
  have h_card_lt : (Finset.univ.biUnion B).card < (Finset.range n).card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ j, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : ι, 3 := Finset.sum_le_sum fun j _ => hB j
      _ = 3 * Fintype.card ι := by simp [mul_comm]
      _ < (Finset.range n).card := by simp [hn]
  obtain ⟨c, h_not_mem_3, not_mem_proof⟩ := Finset.exists_mem_notMem_of_card_lt_card h_card_lt
  have nu_sum_eq_m : ∀ j, nu j (∑ k, a k * (c : K) ^ (k : ℕ)) = m j := by
    intro j
    refine le_antisymm ?_ (independent_on_Z j c)
    by_contra hlt
    push Not at hlt
    exact not_mem_proof (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨h_not_mem_3, hlt⟩⟩)
  refine ⟨c, by simpa [hn] using Nat.lt_succ_iff.mp (Finset.mem_range.mp h_not_mem_3), ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [aeval_polynomial_identity]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · have hc0 : c = 0 := by
        have := Finset.mem_range.mp h_not_mem_3
        simp [hn, Fintype.card_eq_zero] at this
        exact this
      subst hc0
      simp [Fin.sum_univ_succ, ← h_t_def_2]
      exact ⟨Nat.factorial_ne_zero μ, ht⟩
    · intro h0
      have := nu_sum_eq_m j
      rw [← h_t_def_2, ← a_norm_sq] at h0
      rw [h0, AddValuation.map_zero] at this
      exact h_ne_top j this.symm
  · rw [aeval_polynomial_identity, ← h_t_def_2, ← a_norm_sq, nu_sum_eq_m j]
  · rw [aeval_polynomial_identity, ← h_t_def_2, ← a_norm_sq, nu_sum_eq_m j]
    have hvt : nu j t ≠ ⊤ := (AddValuation.ne_top_iff _).mpr ht
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp hvt
    by_cases hpos : 0 < nu j t
    · obtain ⟨i, hi, hgi⟩ := hg j hpos
      refine (min_le_right _ _).trans ((Finset.inf_le hi).trans (hgi.trans ?_))
      rw [AddValuation.map_pow, ← he, ← WithTop.coe_nsmul, WithTop.coe_le_coe]
      rw [← he] at hpos
      have he1 : 1 ≤ e := by exact_mod_cast hpos
      rw [nsmul_eq_mul]
      nlinarith
    · push Not at hpos
      refine (min_le_left _ _).trans ?_
      rw [AddValuation.map_pow, AddValuation.map_pow, succ_nsmul]
      exact add_le_of_nonpos_right hpos

end elliptic_torsion_conjecture.X.additive_valuation_integer

namespace elliptic_torsion_conjecture.X

theorem valuation_min_selection_unconditional : valuation_min_selection := additive_valuation_integer.valuation_min_selection_exists

end elliptic_torsion_conjecture.X
