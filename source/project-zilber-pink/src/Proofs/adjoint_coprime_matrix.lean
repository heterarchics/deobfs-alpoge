import Proofs.monotone_in_bound
import Proofs.rational_span_characterization

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.inverse_square_sum_bounds
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence fast_growing_bounds_algebraic fast_growing_bounds_algebraic.K
open fast_growing_bounds_algebraic.diophantine_approximation_and_covering (monotone_in_rank_bound valuation_bound_monotone_in_radius)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : data_bundle_almost_complex_lattice_automorphic}
theorem ad_equivariance (k) : ad D.L ℤ (Pi.single k 1) = D.L.c k := by
  simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
theorem ad_composed_injective_bounded {κ : Type} [DecidableEq κ] (s : bounded_integral_element_bounded_integrality D R) {f : Fin D.n → κ} (i : f.Injective) (k p q) :
    |ad D.L ℤ ((Pi.single k 1 : κ → ℤ) ∘ f) p q| ≤ R := by
  obtain ⟨l, rfl⟩ | n := em (∃ l, f l = k)
  · rw [show (Pi.single (f l) 1 : κ → ℤ) ∘ f = Pi.single l 1 from funext fun j => by simp [Pi.single_apply, i.eq_iff], ad_equivariance]
    exact s.2.1.2 l p q
  · rw [show (Pi.single k 1 : κ → ℤ) ∘ f = 0 from funext fun j => by simp [not_exists.1 n j], ad_zero_simultaneous_diagonalization_lie]
    exact Int.natCast_nonneg R
theorem coprime_diagonal_matrix_property {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : is_product_embedding e) (a : bounded_integral_element_bounded_integrality D R) (b : bounded_integral_element_bounded_integrality D' R) : bounded_integral_element_bounded_integrality E (R + R) := by
  have l := Nat.le_add_right R R
  refine ⟨a.1.trans l, ⟨le_trans (by simpa using (Fintype.card_congr e).ge) (add_le_add a.2.1.1 b.2.1.1), fun k p q => ?_⟩, fun y => ?_⟩
  · have := h.1 ℤ ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inl) ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inr)
    rw [show probability_x e _ _ = (Pi.single k 1 : _ → ℤ) from funext (e.surjective.forall.2 (by rintro (i | i) <;> simp [probability_x]))] at this
    rw [← ad_equivariance, this]
    have u := ad_composed_injective_bounded (monotone_in_rank_bound a l) (e.injective.comp Sum.inl_injective) k
    have v := ad_composed_injective_bounded (monotone_in_rank_bound b l) (e.injective.comp Sum.inr_injective) k
    obtain ⟨p | p, rfl⟩ := e.surjective p <;> obtain ⟨q | q, rfl⟩ := e.surjective q <;>
      simp only [transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing, reindex_apply, submatrix_apply, e.symm_apply_apply]
    exacts [u p q, Int.natCast_nonneg _, Int.natCast_nonneg _, v p q]
  · change vanishing_ideal_cone_geometry _ (E.y₀ y.1)
    rw [h.2.2, probability_x, Function.comp_apply]
    obtain i | i := e.symm y.1
    exacts [valuation_bound_monotone_in_radius a.2.2 l (i, ()), valuation_bound_monotone_in_radius b.2.2 l (i, ())]
end diophantine_approximation_bounds_7.inverse_square_sum_bounds
