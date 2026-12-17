import Proofs.derivation_valuation_bound_2
import Proofs.uniformizer_valuation_factorization
import Proofs.approximation_main_result_2
import Proofs.derivation_valuation_approx
set_option autoImplicit false
open transcendence_bounded_freeness.Val

theorem derivation_approximation_framework.valuation_subring_algebra_extension_invariance.namespace_derivation_extension_result (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : derivation_approximation_framework.def_factorization_condition := by
  intro F K _ _ _ _ _ κ _ _ z D f m m0 s s0 kl O o
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  refine derivation_approximation_framework.valuation_subring_algebra_extension_invariance.uniformizer_valuation_bound_factorization.factorization_over_alg_closed (m := m) main_result_6_2 valuation_extension_property_instance (fun k L _ _ _ _ _ n m D y g tb du m0 h U o ne => ?_) f s0 (fun O d π u => ?_) O o
  · obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g m0
    have v : ∀ O : ValuationSubring L, reduction_valuation_roth.value_group_of_family O (fun _ : Fin 1 => 1) = 1 := fun O => (Finset.sup_const Finset.univ_nonempty _).trans (map_one _)
    obtain ⟨ζ, hz, l⟩ := transcendence_bounded_freeness.transcendental_valuation_approximation_2.approximation_statement_proved k L n D y ⟨tb, du⟩ γ m 1 (fun _ => 1) m0 (fun O u a => ((map_pow _ _ _).symm.trans_lt (h O u a.2.1 a.2.2.1 a.2.2.2)).trans_eq
      ((mul_one _).symm.trans (congrArg₂ (fun a b => O.valuation a ^ m * b) (derivation_eq_valuation_lemmas D u).symm (v O).symm))) U o ne
    have p : ∏ j, ζ j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hz j).1
    refine ⟨ζ, (derivation_product_formula_valuation_lemmas ⟨tb, du⟩ hz).trans_ne (inv_ne_zero p), ?_⟩
    rw [v, map_mul, mul_pow] at l
    rwa [derivation_product_formula_valuation_lemmas ⟨tb, du⟩ hz, map_pow, map_inv₀, inv_pow, ← one_div, lt_div_iff₀ (pow_pos (valuation_nonneg_of_nonzero p) m)]
  · have : derivation_approximation_framework.tale_point_data D O (m + 1) (s * π ^ (m + 1 - (m + 1) ⌈/⌉ (m + 1))) 1 := kl O d π u
    rwa [derivation_approximation_framework.valuation_subring_algebra_extension_invariance.uniformizer_valuation_bound_factorization.ceil_2] at this
