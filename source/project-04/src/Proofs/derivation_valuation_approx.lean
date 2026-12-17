import Proofs.transcendence_bounded_freeness
import Proofs.logarithmic_derivative_laws
set_option autoImplicit false

namespace transcendence_bounded_freeness.Val
open IntermediateField reduction_valuation_roth Submodule Function Finset
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} {D : Fin n → Derivation k L L} {O : ValuationSubring L} {a h : L}
theorem derivation_eq_valuation_lemmas (D : Fin n → Derivation k L L) (u : Fin n → L) : normalized_jacobian_ratio D u = det_valuation D u :=
  (Matrix.det_transpose _).symm
theorem derivation_product_formula_valuation_lemmas [CharZero k] {y z : Fin n → L} (c : dual_transcendence_basis_transcendence_bounded_freeness k D y) (h : ∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) :
    det_valuation D z = (∏ j, z j)⁻¹ := by
  have e : ∀ a j, j ≤ a → D a (z j) = if a = j then 1 else 0 := fun a j l => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    (derivation_preserves_submodule (D a) _ ⊤ (Set.subset_univ _) ⊥ (Set.forall_mem_image.2 fun m u => (c.dual a m).trans (if_neg (u.trans_le l).ne'))
      trivial (h j).2))).symm.trans (c.dual a j)
  rw [← derivation_eq_valuation_lemmas, normalized_jacobian_ratio, Matrix.det_of_upperTriangular fun a j l => by rw [Matrix.of_apply, e a j l.le, if_neg (show a ≠ j from l.ne'), zero_div], ← prod_inv_distrib]
  exact prod_congr rfl fun j _ => by rw [Matrix.of_apply, e j j le_rfl, if_pos rfl, one_div]

theorem implies_loc (approximation_statement_proved : approximation_statement_transcendence_bounded_freeness) : approximation_property_valuation_height_framework := fun k L _ _ _ _ _ n D y cr E A r l l' l'' g s s' b hy hg hs hs' hb e_two_arg_function s0 reg w => by
  simp only [derivation_eq_valuation_lemmas]
  refine main_valuation_estimate_valuation_lemmas cr.tb cr.dual hy hg hs hs' hb e_two_arg_function s0 (fun a x m => ?_) (fun j O o ne => ?_) w
  · obtain ⟨x, e⟩ := mem_one.1 (derivation_preserves_submodule (D a) _ E (Set.range_subset_iff.2 hy) 1 (Set.forall_mem_range.2 fun i =>
      mem_one.2 ⟨if a = i then 1 else 0, by rw [cr.dual]; split_ifs <;> rfl⟩) m (cr.tb.isAlgebraic_field.1 x))
    exact e ▸ x.2
  obtain ⟨z, hz, lt⟩ := approximation_statement_proved k L n D y cr _ A l s e_two_arg_function (reg j) O o ne
  refine ⟨z, (derivation_product_formula_valuation_lemmas cr hz).trans_ne (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => (hz j).1)), ?_⟩
  rw [derivation_product_formula_valuation_lemmas cr hz, div_inv_eq_mul]
  exact lt

end
end transcendence_bounded_freeness.Val
