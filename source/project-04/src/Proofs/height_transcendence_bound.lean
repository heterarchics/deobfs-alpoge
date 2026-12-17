import Proofs.transcendence_height_prop
import Proofs.valuation_derivations_transcendence

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.height_valuation_derivations_2.Y
open MvPolynomial IntermediateField Set GT derivation_approximation_framework Module NumberField bounded_height_framework.transcendence_height_bounds
theorem height_bound_transcendence_basis (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (sub : height_transfer_through_algebraic_map_derivation_approximation_framework) (V : valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme) {G : ℕ → ℕ} (mono : Monotone G) (Lv : bounded_height_framework.algebraic_independence_derivations.height_bound_with_polynomials_algebraic_independence_derivations_3 G)
    {g m M n : ℕ} (l : 2 ^ 2 ^ (g + 12) ≤ m) {K : Type} [Field K] [CharZero K] (matrix_norm_nilpotence_and_rational_coefficients : M ≤ g) (x : Fin M → K) (T : Fin n → Fin M)
    (top : adjoin ℚ (range x) = ⊤) (tb : IsTranscendenceBasis ℚ (x ∘ T)) (sz : ∀ b, bounded_polynomial_systems.algebraic_independence_bounding.bounded_dependence_with_constant g (x ∘ T) (x b)) (gt : transcendence_basis_derivation_property ℚ K)
    (F : Type) [Field F] [NumberField F] (y : Fin M → F) (dg : finrank ℚ F ≤ g) (combine_tori : (discr F).natAbs ≤ g) (sp : reduction_valuation_roth.witt_ideal ℚ x ≤ reduction_valuation_roth.witt_ideal ℚ y) :
    bounded_polynomial_systems.algebraic_independence_bounding.bounded_algebraic_dependence (G (m + (g + 1) + g) * (g + 1)) (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ (G (m + (g + 1) + g) * (g + 1) : ℕ) := by
  have valuation_of_prime_power_times_element : n ≤ M := by simpa using Fintype.card_le_of_injective T tb.1.injective.of_comp
  have l' : 2 ^ 2 ^ (n + 12) ≤ m := (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (valuation_of_prime_power_times_element.trans matrix_norm_nilpotence_and_rational_coefficients) 12))).trans l
  have m0 : 0 < m := (Nat.two_pow_pos _).trans_le l
  obtain ⟨D, teichmuller_rep_eval, f, r, ind⟩ := exists_derivations_and_algebraically_independent_ratios lifted_char_poly_eval sub V tb gt l'
  clear l l'
  obtain ⟨B, hB⟩ := exists_basis_extending_derivations teichmuller_rep_eval
  let X : transcendence_data_transcendence_height_bounds_2 M :=
    { K := K, n := n, x := Fin.cons 1 x, T := fun i => (T i).succ, D := B, one := rfl
      top := top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)))
      basis := tb
      dual := fun i j => by rw [hB]; exact teichmuller_rep_eval.dual i j }
  have size : X.size_bound_class (m + (g + 1)) := fun b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · exact monotone_in_degree_bound_height_valuation_derivations_2 (real_param_inequality_rewrite (x ∘ T)) (by omega)
    · exact monotone_in_degree_bound_height_valuation_derivations_2 (sz b) (by omega)
  have sec : ∀ i, X.bounded_degree_polynomial_family (fun _ : Fin 1 => 1) m 0 (f i) := fun i O b monomial_weight _ _ => by
    obtain ⟨-, comap_uniformizer_surjectivity, w, -, h⟩ := monomial_weight
    obtain ⟨u, p, q, c⟩ := valuation_denominator_clearing (r i).2 (r i).1 m0 (valuation_subring_existence_height_valuation_derivations_2 valuation_extension_property_instance gt.1 (r := n - 1) w tb (by omega) comap_uniformizer_surjectivity h)
    have e : X.max_det_abs u = reduction_valuation_roth.normalized_jacobian_ratio D u := (Matrix.det_transpose _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => by
      show B i (u j) / u j = D i (u j) / u j
      rw [hB]))
    refine ⟨u, e.trans_ne p, ?_, fun _ => c⟩
    rw [e, pow_zero, one_mul]
    exact q
  have c0 : fiber_card (fun _ : Fin 1 => 1) (fun _ => 0) (Fin.cons 1 y : Fin (M + 1) → F) = 0 := by
    unfold bounded_height_framework.transcendence_height_bounds.fiber_card
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    refine tsum_of_false_is_zero fun h => ?_
    obtain ⟨b, h⟩ := h 0
    simp at h
  refine (Lv (m + (g + 1)) M 1 m (fun _ => 1) (fun _ => 0) X f ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, constant_polynomial_degree_bound_height_valuation_derivations_2 _⟩, fun i => i.elim0⟩ size m0
    (by omega) ⟨0, by rw [map_one]; exact one_ne_zero⟩ sec ind F (Fin.cons 1 y) fun P e => (specialized_aeval y P).symm.trans
      (RingHom.mem_ker.1 (sp (RingHom.mem_ker.2 ((specialized_aeval x P).trans e))))).imp (fun h => ?_) fun h i => log_bound_to_linear_bound combine_tori ((ht_monotone_in_diameter y i).trans (h.trans ?_))
  · exact monotone_in_degree_bound_height_valuation_derivations_2 (t := y ∘ T) h ((mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ g.succ_pos))
  · rw [c0, mul_zero, zero_add]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (Nat.add_le_add_left dg _))) (add_nonneg zero_le_one ?_)
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
theorem main_result_wrapper_height_valuation_derivations_2 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) : transcendence_main_conjectures.Y.opaque_prop_definition_instance := fun V Lv =>
  ⟨fun g => ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1), bound, fun _ _ _ _ _ matrix_norm_nilpotence_and_rational_coefficients _ x T top tb sz gt F _ _ y dg combine_tori sp =>
    height_bound_transcendence_basis lifted_char_poly_eval valuation_extension_property_instance sub V (G := fun g => ack 19 (g + 5)) (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 5)) Lv le_rfl matrix_norm_nilpotence_and_rational_coefficients x T top tb sz gt F y dg combine_tori sp⟩
end transcendence_main_conjectures.height_valuation_derivations_2.Y
