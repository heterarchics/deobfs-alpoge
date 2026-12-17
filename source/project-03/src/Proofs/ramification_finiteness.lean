import Proofs.galois_stabilizer_arithmetic
import Proofs.uniform_torsion_galois

namespace matrix_quadratic_forms

open galois_stabilizer_spec NumberField

def ramification_finiteness_condition : Prop := ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (X : proper_integral_group_object_galois_stabilizer_arithmetic K),
  (∃ n, ∀ (w : rule_entry K) (E : padic_data w), n < E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds X w) ∧ ∃ S : Finset (rule_entry K), ∀ w ∉ S, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds X w

theorem divisibility_iff_dvd {K : intermediate_field_Q_galois_stabilizer_arithmetic} {w : rule_entry K} (E : padic_data w) (n : ℕ) : derivation_structure_standard_etale_charts w n ↔ E.p ∣ n := by
  rw [derivation_structure_standard_etale_charts, E.above, show ((((n : ℤ) : 𝓞 K) : K) : algebraic_closure_Q_galois_stabilizer_arithmetic) = (n : ℤ) from map_intCast (algebraMap (𝓞 K) algebraic_closure_Q_galois_stabilizer_arithmetic) n,
    map_intCast, galois_stabilizer_arithmetic.padic_norm_roots_of_unity.norm_int_cast_eq_padic, Padic.norm_intCast_lt_one_iff, Int.natCast_dvd_natCast]

theorem ramification_finiteness_proved : ramification_finiteness_condition := by
  intro K _ X
  obtain ⟨m, hm⟩ := galois_stabilizer_arithmetic.uniform_torsion_fixed_property_galois_stabilizer_arithmetic_3 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : rule_entry K, ¬ derivation_structure_standard_etale_charts w m.factorial → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds X w := fun w hw g ⟨E, hg⟩ n P hn hP =>
    tree_truncation_data.ext (hm E.p E.e (not_le.1 fun le => hw ((divisibility_iff_dvd E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (divisibility_iff_dvd E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.hom hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((divisibility_iff_dvd E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end matrix_quadratic_forms
