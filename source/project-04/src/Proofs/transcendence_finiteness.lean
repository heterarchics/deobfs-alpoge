import Proofs.valuation_submodule_constructions
import Proofs.valuation_approximation_4
import Proofs.valuation_derivation_closure
set_option autoImplicit false

namespace transcendence_main_conjectures.derivation_valuation_finiteness.C
open Set derivation_approximation_framework IntermediateField Classical
theorem main_result_26 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (exists_polynomial_extending_derivations : derivation_approximation_framework.valuation_ring_special_element_existence) (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) : transcendence_main_conjectures.C.transcendence_finiteness_property := by
  intro k K _ _ _ _ fg σ _ _
  refine ⟨fun O u i T d un hT => ?_, fun N x a a0 => ?_⟩
  · obtain ⟨⟨h, -, h1, h2⟩, cylinder_indicator⟩ := exists_polynomial_extending_derivations k K fg σ O u i d
    obtain ⟨θ, χ, top, cylinder_indicator⟩ := cylinder_indicator un
    obtain ⟨D, f, -⟩ := (lifted_char_poly_eval k K fg σ u d.1).1
    obtain ⟨⟨-, o⟩, uo, -⟩ := valuation_extension_property_instance k K fg σ O u i d
    obtain ⟨η, m, main_conclusion_quotients_generate_valuation_conditions⟩ := exists_unit_in_O_generating_full_adjoin O top
    obtain ⟨A, s, hA⟩ := E_element_sum_zero d o f cylinder_indicator top (insert η (insert h⁻¹ (T ∪ Finset.univ.image u))) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      exact ⟨m, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), hT, fun j _ => uo j⟩)
    replace main_conclusion_quotients_generate_valuation_conditions : ∀ S : Set K, ↑A ⊆ S → adjoin k S = ⊤ := fun S l => main_conclusion_quotients_generate_valuation_conditions S (l (s (by simp))) fun j => l (s (by simp))
    refine ⟨A, fun t m => s (by simp [m]), d, un, ⟨fun j => s (by simp), D, f, fun j a m => algebraic_integral_closure_valuation_characterization k K fg σ u D f A
      ⟨fun y => isAlgebraic_algebraMap (⟨y, (main_conclusion_quotients_generate_valuation_conditions _ subset_rfl).ge trivial⟩ : adjoin k (A : Set K))⟩ _ fun U p => ?_⟩, fun a m => (hA a m).1, fun U l d' => (h2 U d').resolve_right fun v => ?_⟩
    · obtain ⟨l, w, e, q, -⟩ := id p
      have o' := (valuation_extension_property_instance k K fg σ U w e q).1.2
      exact (weierstrass_main_theorem k K fg σ A U (D j) p).1 (Algebra.adjoin k (A : Set K)) (fun b y => Algebra.subset_adjoin y) (main_conclusion_quotients_generate_valuation_conditions _ Algebra.subset_adjoin)
        (fun b y => ⟨sub_2 o' l b y, derivation_preserves_adjoin_derivation_valuation_finiteness (D j) Algebra.subset_adjoin (fun c z => (hA c z).2 j) b y⟩) a trivial (m U o' l)
    · have := (U.valuation_le_one_iff _).2 (l h⁻¹ (s (by simp)))
      rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.2 (O.valuation.ne_zero_iff.1 (h1.trans_ne one_ne_zero)))] at this
      exact v.not_ge this
  · refine (finite_iUnion fun z : Fin N × σ × (σ → Fin N) => tsum_of_false_is_zero (u := Function.update (fun j => x (z.2.2 j) / x z.1) z.2.1 a) (i := z.2.1) fg fun O d =>
      (exists_polynomial_extending_derivations k K fg σ O _ _ d).1.imp fun _ q => q.2).subset ?_
    rintro O ⟨v, c, -, -, u, i, d, q⟩
    have : Nonempty (Fin N) := ⟨c⟩
    choose! J left_kernel_of_one_minus_eps using q
    refine mem_iUnion.2 ⟨(c, i, J), ?_⟩
    have := valuation_approximation_main.injective_update d a0 v
    rwa [factor_alg_hom_through_adjoin (w := fun j => x (J j) / x c) left_kernel_of_one_minus_eps] at this
end transcendence_main_conjectures.derivation_valuation_finiteness.C
