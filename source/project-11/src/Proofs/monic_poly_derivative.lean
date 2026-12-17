import Proofs.root_valuation_hensel

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial witt_vector_height_assembly.hensel_lift_transcendence

namespace group_one_implication

variable {L : Type} [Field L]

theorem monic_coeff_zero_imp_zero {P : (PowerSeries L)[X]} {n : ℕ} (hP : P.Monic)
    (hd : P.natDegree = n + 1)
    (h : ∀ k ≤ n, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  rcases Nat.lt_trichotomy k (n + 1) with hk | rfl | hk
  · exact h k (by omega)
  · intro h0
    have h1 : P.coeff (n + 1) = 1 := by rw [← hd]; exact hP
    rw [h1, PowerSeries.coeff_zero_one] at h0
    exact absurd h0 one_ne_zero
  · intro _
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem derivative_formula_via_aux (n : ℕ) (g : (PowerSeries L)[X]) [CharZero L] :
    derivative g = C ((n : PowerSeries L) + 1) * normalized_derivative_hensel_lift_main_2 n g := by
  ext k
  rw [coeff_C_mul, normalized_derivative_hensel_lift_main_2, coeff_smul, Algebra.smul_def, ← mul_assoc]
  have : ((n : PowerSeries L) + 1) * algebraMap ℚ (PowerSeries L) ((n + 1 : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries L)), ← map_one (algebraMap ℚ (PowerSeries L)),
        ← map_add, ← map_mul]
    congr 1
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    field_simp
  rw [this, one_mul]

variable [CharZero L]

theorem aux_poly_monic_degree {g : (PowerSeries L)[X]} {n : ℕ} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (normalized_derivative_hensel_lift_main_2 n g).Monic ∧ (normalized_derivative_hensel_lift_main_2 n g).natDegree = n := by
  have hn : ((n : PowerSeries L) + 1) ≠ 0 := by
    intro h
    have := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_natCast, map_one, map_zero] at this
    exact Nat.cast_add_one_ne_zero n this
  have hc : ∀ k, g.coeff (k + 1) * ((k : PowerSeries L) + 1) =
      ((n : PowerSeries L) + 1) * (normalized_derivative_hensel_lift_main_2 n g).coeff k := by
    intro k; rw [← coeff_derivative, derivative_formula_via_aux n g, coeff_C_mul]
  have hle : (normalized_derivative_hensel_lift_main_2 n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have h0 : g.coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hk)
    have := hc k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hn
  have h1 : (normalized_derivative_hensel_lift_main_2 n g).coeff n = 1 := by
    have := hc n
    rw [← hd, hg.coeff_natDegree, one_mul] at this
    exact (mul_eq_left₀ hn).mp this.symm
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [h1]; exact one_ne_zero)⟩

theorem coeff_mem_span {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n) :
    g.coeff k ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g := by
  simp only [hensel_lift_transcendence.hasse_derivative_list, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨k, by omega, rfl⟩)

theorem span_membership_lift {g : (PowerSeries L)[X]} {n : ℕ} {s : PowerSeries L}
    (hs : s ∈ hensel_lift_transcendence.hasse_derivative_list n (normalized_derivative_hensel_lift_main_2 n g)) : s ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g := by
  simp only [hensel_lift_transcendence.hasse_derivative_list, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem span_membership_lift_k {g : (PowerSeries L)[X]} {n k : ℕ} (hk : k ≤ n)
    {s : PowerSeries L}
    (hs : s ∈ hensel_lift_transcendence.hasse_derivative_list n (hasse_charpoly n k g)) : s ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g := by
  simp only [hensel_lift_transcendence.hasse_derivative_list, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end group_one_implication

open group_one_implication in
theorem namespace_exists_schanuel_height_assembly : group_one_implication := by
  intro hS hC hU L _ _ _ w n g x hg hd hsym hx
  classical
  obtain ⟨pm_intertwining, hpd⟩ := aux_poly_monic_degree hg hd
  obtain ⟨b, hpb, -, -⟩ := hS L n (normalized_derivative_hensel_lift_main_2 n g) pm_intertwining hpd
    (fun s hs => hsym s (span_membership_lift hs))
  have h_s_c_ne_zero : ∀ k, hasse_charpoly n k g = ∏ i, (X - C ((hasseDeriv k g).eval (b i))) := by
    intro k
    rw [hasse_charpoly, hpb]
    exact hC _ n b _
  have h_coeff_zero_4 : ∀ k ≤ n, ∀ i, PowerSeries.coeff 0 ((hasseDeriv k g).eval (b i)) = 0 →
      (hasseDeriv k g).eval (b i) = 0 := by
    intro k hk i
    obtain ⟨e, he, he0, -⟩ := hS L n (hasse_charpoly n k g) (Matrix.charpoly_monic _)
      (by rw [hasse_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
      (fun s hs => hsym s (span_membership_lift_k hk hs))
    have bounded_integral_power_and_root : (hasse_charpoly n k g).eval ((hasseDeriv k g).eval (b i)) = 0 := by
      rw [h_s_c_ne_zero k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [he, eval_prod, Finset.prod_eq_zero_iff] at bounded_integral_power_and_root
    obtain ⟨j, -, hj⟩ := bounded_integral_power_and_root
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
    rw [hj]
    exact he0 j
  obtain ⟨a, haS, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image (insert 0 (Finset.univ.image b))
    (fun a => w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a)) ⟨0, Finset.mem_insert_self _ _⟩
  have ha : a = 0 ∨ ∃ j, b j = a := by simpa using haS
  have h_nat_degree_bound : (taylor a g).Monic := by
    rw [Monic, leadingCoeff_taylor]
    exact hg
  have hzu : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 →
      (hasseDeriv k g).eval a = 0 := by
    intro k
    rw [← taylor_coeff]
    refine monic_coeff_zero_imp_zero h_nat_degree_bound (by rw [natDegree_taylor, hd]) (fun k hk => ?_) k
    rcases ha with rfl | ⟨j, rfl⟩
    · rw [taylor_zero]
      exact hsym _ (coeff_mem_span hk)
    · rw [taylor_coeff]
      exact h_coeff_zero_4 k hk j
  refine ⟨a, ?_, ?_, ?_, ?_, hzu, ?_⟩
  · rcases ha with rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [hpb, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · by_cases hxa : x - a = 0
    · exact Or.inl hxa
    · refine Or.inr (hU L (taylor a g) (x - a) h_nat_degree_bound
          (fun k => by rw [taylor_coeff]; exact hzu k) ?_ hxa)
      rw [taylor_eval, sub_add_cancel, hx]
  · rw [map_sub]
    simpa using exists_orthogonal_nilpotent_element 0 (Finset.mem_insert_self _ _)
  · intro c hc
    have homogeneous_poly_deriv_at_zero : derivative (g.map PowerSeries.constantCoeff) =
        C ((n : L) + 1) * ∏ i, (X - C (PowerSeries.constantCoeff (b i))) := by
      rw [derivative_map, derivative_formula_via_aux n g, hpb, Polynomial.map_mul, map_C, Polynomial.map_prod]
      simp
    rw [homogeneous_poly_deriv_at_zero, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hc
    rcases hc with hc | ⟨i, -, hi⟩
    · exact absurd hc (Nat.cast_add_one_ne_zero n)
    · rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      rw [map_sub, hi, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact exists_orthogonal_nilpotent_element (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro ha0 k hk
    rcases ha with rfl | ⟨j, rfl⟩
    · exact absurd rfl ha0
    · rw [h_s_c_ne_zero k, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
