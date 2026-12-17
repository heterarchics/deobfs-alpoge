import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem is_lattice_reduction_main_2 : local_four_hypothesis_implication := by
  intro hS hA hR hO hK hC L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, h_integrable_9, full_closure_witness, -, -⟩ := hS L S
  obtain ⟨-, -, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, -⟩ := hK L S G e ζ lam D
  have hf : ∀ β ∈ S.two_element_finset, S.tail_span (S.tail_span β) = β ∧ S.tail_span β ∈ S.two_element_finset := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (full_closure_witness D.degree_parity_cond β hn).2 hβ
    ⟨(h_integrable_9 β hn h.1).2.2.1, h.2⟩
  have hfix : ∀ β : S.dependent_pair_type, G.stabilizer_of_fixed_point β.1 → G.π β = β := fun β h => by
    have := h.2.2 β.2
    rwa [((hA L _ (S.X β.1)).1 β.2).1] at this
  have hΛ : 0 < lam β + lam (S.tail_span β) := Nat.add_pos_left (D.len β (mem_filter.1 hβ).1).1 _
  have he : (0 : ℝ) < e := by exact_mod_cast D.pos
  obtain ⟨c1, -⟩ := hC L S G e ζ lam D β hβ
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · have := c1 1 1 1 (hfix β h1) h1 h2
    rw [((hA L _ (S.X _)).1 _).2, ((hA L _ (S.X _)).1 _).2, one_mul, one_mul] at this
    rw [cross_rel, one_le_div he]
    exact_mod_cast Nat.le_of_dvd hΛ (D.prim.dvd_of_pow_eq_one _ this.symm)
  · rw [← (hf _ ((degree_formula_local_embedding_approximation β).2.2 hβ)).1, unit_shift_lemma β hβ, hfix _ h, (hf β hβ).1]
  · have h0 : (G.π ^ 2) β = β ∧ (G.π ^ 2) (S.tail_span β) = S.tail_span β := by
      rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← unit_shift_lemma β hβ]
      by_cases h3 : G.π β = β
      · rw [h3, h3, ← unit_shift_lemma β hβ, h3]
        exact ⟨rfl, rfl⟩
      · have h4 : G.π β = S.tail_span β := by_contra fun h4 => h (mem_filter.2 ⟨hβ, h3, h4⟩)
        rw [h4, ← unit_shift_lemma β hβ, h4, (hf β hβ).1, h4]
        exact ⟨rfl, rfl⟩
    have one : ∀ γ ∈ S.two_element_finset, (G.π ^ 2) γ = γ → (G.stabilizer_of_fixed_point γ.1 ∨ S.d γ.1 < 5000) →
        ∃ φ n, G.solution_point_data 2 γ.1 φ ∧ 0 < n ∧ n ≤ 80000 ∧ galois_ratio_value φ γ.2 ^ n = 1 := fun γ hγ h5 reduction_coordinate_height_dichotomy => by
      obtain ⟨φ, hφ⟩ := pair_four_eq_neg_2 2 γ.1 (by rw [← (ceiling_quotient_formula 2 γ).1, h5])
      have hp := (pair_five_eq_inv 2 _ φ hφ).2.2 (mem_filter.1 hγ).2
      have hfin : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, D.pos, hp.pow⟩
      have ha : base_tag_true φ γ.2 = γ.2 := by
        have := (hφ.2.2 γ.2).symm.trans h5
        obtain ⟨i, P⟩ := γ
        simpa using this
      refine ⟨φ, orderOf φ, hφ, hfin.orderOf_pos, ?_, (hR L _ φ _ hfin ha).pow_eq_one⟩
      rcases reduction_coordinate_height_dichotomy with reduction_coordinate_height_dichotomy | reduction_coordinate_height_dichotomy
      · rw [← (pair_five_eq_inv 2 _ φ hφ).1 _ ((pair_five_eq_inv 1 _ 1 reduction_coordinate_height_dichotomy).2.1 2), one_pow, orderOf_one]
        norm_num
      · have : orderOf φ ≤ 16 * (S.d γ.1).toNat := hO L _ _ _ φ e ζ _ _ hp
        omega
    obtain ⟨φ, n, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := one β hβ h0.1 h1
    obtain ⟨φ', n', exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound⟩ := one _ (hf β hβ).2 h0.2 h2
    have h7 : ζ ^ (2 * (lam β + lam (S.tail_span β)) * (n * n')) = 1 := by
      rw [pow_mul, ← c1 2 φ φ' h0.1 a1 exponential_size_bound, mul_pow, pow_mul, a_le_t_minus_invR_times_J_with_Q, mul_comm n, pow_mul, complex_expression_le_bound]
      simp
    have z_sub_x_ne_zero := Nat.le_of_dvd (by positivity) (D.prim.dvd_of_pow_eq_one _ h7)
    have h_sub_ne_zero : e ≤ (lam β + lam (S.tail_span β)) * 10 ^ 11 := by
      have := Nat.mul_le_mul_left (2 * (lam β + lam (S.tail_span β))) (Nat.mul_le_mul a3 card_le_two_pow_threshold)
      omega
    rw [cross_rel, div_le_div_iff₀ (by norm_num) he, one_mul]
    exact_mod_cast h_sub_ne_zero

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
