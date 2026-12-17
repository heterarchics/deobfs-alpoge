import Proofs.derivation_approximation
import Proofs.derivation_valuation_dvr

set_option autoImplicit false
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open IntermediateField transcendence_bounded_freeness.dual_pair_separation.J

theorem unique_derivation_extension_composition (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (shift_deriv : derivation_approximation_framework.derivation_vanishing_on_adjoin_derivation_approximation_framework) : derivation_approximation_framework.godel_class_exists := by
  intro k L _ _ _ _ fg σ _ _ z D hz O i π D' fatou_component hπ hD
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hO, -, -, up, -⟩ := valuation_extension_property_instance k L fg σ O z i fatou_component
  have keep : ∀ a, ∀ x ∈ O, D' a x ∈ O := by
    intro a x hx
    refine shift_deriv k L fg σ O _ i ((D' a).restrictScalars ℤ) (up π hπ) (by rwa [Function.update_self]) ?_ x trivial hx
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩) _
    · show D' a (algebraMap k L f) ∈ O
      rw [Derivation.map_algebraMap]
      exact zero_mem O
    · show D' a (Function.update z i π b) ∈ O
      rw [hD.dual]
      split_ifs
      · exact one_mem O
      · exact zero_mem O
  obtain ⟨pi_ne_zero_3, h_valuation_lt_one, un⟩ := hπ
  obtain ⟨e, ε, h_radius_2, int_mv_polynomial_eval⟩ := factorial_2 O hO.1 h_valuation_lt_one un (hz.tb.1.ne_zero i) fatou_component.2.1
  obtain ⟨ε0, valuation_cond, wronskian_transcendence⟩ := valuation_one_implies_unit_wronskian_resultant_transcendence_invariance O h_radius_2
  have delta_kronecker_2 : ∀ a, D' a π = if a = i then 1 else 0 := fun a => by
    have h := hD.dual a i
    rwa [Function.update_self] at h
  have s1 : O.valuation (π * (D' i ε * ε⁻¹)) < 1 := small O h_valuation_lt_one (mul_mem (keep i ε valuation_cond) wronskian_transcendence)
  have h_source : D' i (z i) = (((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹)) * ε * π ^ e := by
    rw [int_mv_polynomial_eval, derivation_leibniz_power, delta_kronecker_2, if_pos rfl]
    field_simp
  refine ⟨⟨e + 1, e.succ_pos, ?_⟩, fun S _ _ φ w Δ lo hc hw hΔ j f => ?_⟩
  · have e1 : wronskian_det_derivation_valuation_bounds_6 D' z = D' i (z i) := det_of_identity_off_diagonal _ i fun a b c => by
      have h := hD.dual a b
      rwa [Function.update_of_ne c] at h
    have e2 : wronskian_det_derivation_valuation_bounds_6 D' z * π / z i - ((e + 1 : ℕ) : L) = π * (D' i ε * ε⁻¹) := by
      rw [e1, h_source, int_mv_polynomial_eval]
      field_simp
      ring
    rw [e2]
    exact s1
  · have := hD.tb.isAlgebraic_field
    have ch : ∀ x, D j.1 x = D' j.1 x + D j.1 π * D' i x := by
      intro x
      have h1 : ∀ b, D j.1 (Function.update z i π b) = (if j.1 = b then 1 else 0) + if b = i then D j.1 π else 0 := by
        intro b
        by_cases c : b = i
        · rw [c, Function.update_self, if_neg j.2, if_pos rfl, zero_add]
        · rw [Function.update_of_ne c, hz.dual, if_neg c, add_zero]
      have h2 : D j.1 x = ∑ b, D j.1 (Function.update z i π b) * D' b x :=
        chain_property (du := hD.dual) (j := AlgHom.id k L) (D j.1) x
      rw [h2]
      simp [h1, add_mul, Finset.sum_add_distrib]
    have v1 : O.valuation ((e + 1 : ℕ) : L) = 1 := by
      rw [← map_natCast (algebraMap k L)]
      exact val_algebra_map_ultraproduct_valuation_measure O hO.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)
    obtain ⟨eta_pos, -, derivation_witness_2⟩ := valuation_one_implies_unit_wronskian_resultant_transcendence_invariance O ((O.valuation.map_add_eq_of_lt_left (s1.trans_eq v1.symm)).trans v1)
    have h3 := ch (z i)
    rw [hz.dual, if_neg j.2, h_source] at h3
    generalize ((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹) = η at h3 eta_pos derivation_witness_2
    rw [int_mv_polynomial_eval, derivation_leibniz_power, delta_kronecker_2, if_neg j.2] at h3
    have h4 : D j.1 π = π * (-D' j.1 ε * ε⁻¹ * η⁻¹) := by
      have h5 : (π * D' j.1 ε + D j.1 π * η * ε) * π ^ e = 0 := by linear_combination -h3
      have reduction_coordinate_height_dichotomy := (mul_eq_zero.1 h5).resolve_right (pow_ne_zero e pi_ne_zero_3)
      field_simp
      linear_combination reduction_coordinate_height_dichotomy
    have s2 : O.valuation (D j.1 π) < 1 := by
      rw [h4]
      exact small O h_valuation_lt_one (mul_mem (mul_mem (neg_mem (keep _ ε valuation_cond)) wronskian_transcendence) derivation_witness_2)
    have derivation_value_valuation_bound : ∀ x ∈ O, D j.1 x ∈ O := fun x hx => by
      rw [ch]
      exact add_mem (keep _ x hx) (mul_mem ((O.valuation_le_one_iff _).1 s2.le) (keep _ x hx))
    refine ⟨derivation_value_valuation_bound f f.2, renaming_atom_action O (D j.1) (Δ j) φ lo derivation_value_valuation_bound h_valuation_lt_one un s2 (fun j => z j.1) w hΔ.tb hc hw (fun b => ?_) f⟩
    rw [hz.dual, hΔ.dual]
    by_cases c : j = b
    · exact Or.inr ⟨if_pos (congrArg Subtype.val c), if_pos c⟩
    · exact Or.inl ⟨if_neg fun h => c (Subtype.ext h), if_neg c⟩

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
