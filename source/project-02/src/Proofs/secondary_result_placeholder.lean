import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem secondary_result_placeholder_proof : prop_5_hypothesis_chain := by
  intro hS hA hB hK L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, h_integrable_9, full_closure_witness, -, -⟩ := hS L S
  obtain ⟨-, -, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, -⟩ := hK L S G e ζ lam D
  have hn := (mem_filter.1 hβ).1
  obtain ⟨frame_derivative_formula, hfe⟩ := (full_closure_witness D.degree_parity_cond β hn).2 hβ
  obtain ⟨bilinear_form_neg_left, kernel_nonzero, hff, hγ⟩ := h_integrable_9 β hn frame_derivative_formula
  have hw := (hγ _ (S.action_membership_equiv.2 bilinear_form_neg_left)).2 (.inr rfl)
  have hd : S.d (S.H_dominates_image β).1 = 0 := (D.degree_parity_cond.2 _ (S.action_membership_equiv.2 hn)).2 (by
    rw [S.involution_is_identity]; exact (mem_filter.1 hβ).2)
  have hPQ : S.H_dominates_image β ≠ S.H_dominates_image (S.tail_span β) := fun h => kernel_nonzero (S.conjugation_injective h).symm
  have e1 := D.edge β hn
  have e2 := D.edge _ bilinear_form_neg_left
  have one_le_I1 := fun k => ceiling_quotient_formula k β
  have three_le_two_pow_I1 := fun k => ceiling_quotient_formula k (S.tail_span β)
  have one_le_Co_choice_cardinality_bounds_2 := fun k => (ceiling_quotient_formula k (S.H_dominates_image β)).1
  have kf : ∀ (k : ℕ), ∀ β ∈ S.two_element_finset, (G.π ^ k) β ∈ S.two_element_finset ∧ S.tail_span ((G.π ^ k) β) = (G.π ^ k) (S.tail_span β) := by
    intro k
    induction k with
    | zero => exact fun β h => ⟨h, rfl⟩
    | succ k ih =>
      intro β h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← (ih β h).2]
      exact ⟨(degree_formula_local_embedding_approximation _).2.2 (ih β h).1, unit_shift_lemma _ (ih β h).1⟩
  rcases hP : S.H_dominates_image β with ⟨w, P⟩
  rcases hQ : S.H_dominates_image (S.tail_span β) with ⟨w', Q⟩
  rw [hP] at e1 hd
  rw [hQ] at e2
  rw [hP, hQ] at hw hPQ
  obtain rfl : w' = w := hw
  have hg := (D.degree_parity_cond.1 w').2 hd
  have hB' := (hB L (S.K w') (S.X w') P Q hg fun h => hPQ (h ▸ rfl)).1
  have inj : ∀ {A B : valuation_subring_data_reduced_basis_valuation L (S.K w')}, (⟨w', A⟩ : S.dependent_pair_type) = ⟨w', B⟩ → A = B := fun h => by simpa using h
  refine ⟨fun k φ φ' h h1 h2 => ?_, fun φ h h1 => ?_⟩
  · have h' : (G.π ^ k) (S.tail_span β) = S.tail_span β := by rw [← (kf k β hβ).2, h]
    have p1 := (one_le_I1 k).2
    have p2 := (three_le_two_pow_I1 k).2
    have two_pow_le_ack_three := one_le_Co_choice_cardinality_bounds_2 k
    rw [h] at p1
    rw [h'] at p2
    rw [p1, hP] at two_pow_le_ack_three
    obtain ⟨ψ, hψ⟩ := pair_four_eq_neg_2 k w' two_pow_le_ack_three.symm
    rw [hP, hψ.2.2] at p1
    rw [hQ, hψ.2.2] at p2
    have exponential_size_bound := (hB' ψ).1 (inj p1) (inj p2)
    have a1 := e1 k φ ψ h h1 hψ
    have a2 := e2 k φ' ψ h' h2 hψ
    rw [mul_add, pow_add, ← a1, ← a2]
    linear_combination (-(galois_ratio_value φ β.2 * galois_ratio_value φ' (S.tail_span β).2)) * exponential_size_bound
  · have h' : G.π (S.tail_span β) = β := by rw [← unit_shift_lemma β hβ, h, hff]
    have p1 := (one_le_I1 1).2
    have p2 := (three_le_two_pow_I1 1).2
    have two_pow_le_ack_three := one_le_Co_choice_cardinality_bounds_2 1
    rw [show (G.π ^ 1) β = S.tail_span β from h] at p1
    rw [show (G.π ^ 1) (S.tail_span β) = β from h'] at p2
    rw [p1, hP, hQ] at two_pow_le_ack_three
    obtain ⟨ψ, hψ⟩ := pair_four_eq_neg_2 1 w' two_pow_le_ack_three.symm
    rw [hP, hQ, hψ.2.2] at p1 p2
    have h2 := (pair_five_eq_inv 1 w' ψ hψ).2.1 2
    rw [(hB' ψ).2 (inj p1) (inj p2)] at    h2
    have a1 := e1 2 φ 1 (by rw [pow_two,   Equiv.Perm.mul_apply, h, h']) h1 h2
    rw [((hA L _ (S.X w')).1 P).2, mul_one] at a1
    rw [a1, ← h, (D.len β hn).2, two_mul]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
