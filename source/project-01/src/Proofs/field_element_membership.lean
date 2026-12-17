import Proofs.transcendence_conditions
import Proofs.prime_field_extension

set_option autoImplicit false
namespace transcendence_main_conjectures.prime_field_extension
open MvPolynomial Set
theorem field_element_membership_from_opaque_hypotheses (derives_transcendence_main_conjectures : transcendence_main_conjectures.smooth_transcendence_basis_property) (subst_preserves_property : transcendence_main_conjectures.smooth_implies_ratio_property) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : transcendence_main_conjectures.irreducible_polynomial_bounded_decomposition := by
  intro n P ir
  obtain ⟨K, _, _, z, h, t⟩ := gen ir.prime
  obtain ⟨s, hs⟩ := basis_repr_decomposition ir.prime h t
  have fg : (⊤ : IntermediateField ℂ K).FG := t ▸ IntermediateField.fg_adjoin_of_finite (finite_range z)
  obtain ⟨M, x, sig_pair_from_fin3, t', hx⟩ := derives_transcendence_main_conjectures ℂ K n s hs fg
  obtain ⟨D, G_composition, -⟩ := (main_result_6_2 ℂ K fg (Fin n) s hs).1
  have tg := fun c => subst_preserves_property ℂ K fg (Fin n) s D G_composition (Fin (M + 1)) _ (ratio_in_field sig_pair_from_fin3 t' (hx c).1) (hx c).2
  obtain ⟨A, g, f, h1, h2⟩ := index_type_constructor ir.prime h t sig_pair_from_fin3 t' fun c => (hx c).1
  obtain ⟨index_three, hb⟩ := pad_prefix fun c => reduction_valuation_roth.witt_ideal ℂ fun i => x i / x c
  obtain ⟨box_power, d1⟩ := Finite.exists_le fun i => (A i).totalDegree
  obtain ⟨box_scalar_multiple, d2⟩ := Finite.exists_le fun o : Option (Fin (n + 1)) => (o.elim g f).totalDegree
  obtain ⟨F, vec_val_fin_to_nat_valued, hF⟩ := hb (M + index_three + box_power + box_scalar_multiple) (by omega)
  refine ⟨M + index_three + box_power + box_scalar_multiple, M, by omega, A, fun o => o.elim g f, F, fun i => (d1 i).trans (by omega), fun o => (d2 o).trans (by omega), vec_val_fin_to_nat_valued, h1,
    fun w q k => (h2 w 0 q k.1 k.2.1 k.2.2).1 rfl, fun w c q k l => (h2 w c q k.1 k.2.1 k.2.2).2 _ ((hF c).le (Ideal.subset_span ⟨l, rfl⟩)), fun c q k => ?_⟩
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := tg c q fun G hG => (correction_direction k G ((hF c).ge hG)).1
  exact ⟨J, fun w hw => left_kernel_of_one_minus_eps w fun G hG => (correction_direction k G ((hF c).ge hG)).2 w hw⟩
end transcendence_main_conjectures.prime_field_extension
