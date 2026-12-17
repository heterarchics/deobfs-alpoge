import Proofs.valuation_wronskian_bound
import Proofs.approximation_main_result_2
import Proofs.derivation_valuation_approx
set_option autoImplicit false
open transcendence_bounded_freeness.Val

theorem derivation_approximation_framework.dvr_transcendence_basis_embedding.submatrix_top_left_sum_type (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : derivation_approximation_framework.derivation_trivial_action_derivation_approximation_framework :=
  derivation_approximation_framework.dvr_transcendence_basis_embedding.existence_of_distinguished_element.alg_closed_case_valuation_wronskian main_result_6_2 valuation_extension_property_instance div_valuation_eq_one height_function_diameter_properties_from_analyticity fun k L _ _ _ _ _ n m D y g tb du m0 h U o ne => by
    obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g m0
    have v : ∀ O : ValuationSubring L, reduction_valuation_roth.value_group_of_family O (fun _ : Fin 1 => 1) = 1 := fun O => (Finset.sup_const Finset.univ_nonempty _).trans (map_one _)
    obtain ⟨ζ, hz, l⟩ := transcendence_bounded_freeness.transcendental_valuation_approximation_2.approximation_statement_proved k L n D y ⟨tb, du⟩ γ m 1 (fun _ => 1) m0 (fun O u a => ((map_pow _ _ _).symm.trans_lt (h O u a.2.1 a.2.2.1 a.2.2.2)).trans_eq
      ((mul_one _).symm.trans (congrArg₂ (fun a b => O.valuation a ^ m * b) (derivation_eq_valuation_lemmas D u).symm (v O).symm))) U o ne
    have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
    refine ⟨ζ, (derivation_product_formula_valuation_lemmas ⟨tb, du⟩ hz).trans_ne (inv_ne_zero p), ?_⟩
    rw [v, map_mul, mul_pow] at l
    rwa [derivation_product_formula_valuation_lemmas ⟨tb, du⟩ hz, map_pow, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuation_nonneg_of_nonzero p) m)]
