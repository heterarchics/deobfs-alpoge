module
public import Proofs.valuation_height_framework
public import Proofs.degree_bound_growth_iterate
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor Real

namespace trivial_unit_group_transfer

theorem condition_monotone_in_degree_degree_monotonicity_conditions {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : matrix_submodule_retraction g P T u) : matrix_submodule_retraction g' P T u :=
  ⟨fun l => property_monotone_degree_transcendence_basis_existence_3_3 h (hu.1 l), hu.2⟩

theorem condition_monotone_in_degree_variant {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {e s : ℕ} {t : Fin s → P.K}
    {b : P.K} (h : g ≤ g') (hr : good_configuration_height_bound_valuation_framework g P T e t b) : good_configuration_height_bound_valuation_framework g' P T e t b := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := hr
  exact ⟨pair_bound_monotone h h1, h2, h3.trans h, h4.trans h, fun j => property_monotone_degree_transcendence_basis_existence_3_3 h (h5 j),
    property_monotone_degree_transcendence_basis_existence_3_3 h reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩

theorem condition_antitone_in_exponent {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : pointed_stalk_hom K F} (h : e ≤ e')
    (hz : exponent_bound_membership e' y z) : exponent_bound_membership e y z :=
  fun f hf => hz f (property_monotone_degree_transcendence_basis_existence_3_3 h hf)

theorem bound_propagates_downward (hP : product_formula_axiom) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) {a b : ℕ}
    (hab : a ≤ b) (hb : w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main b) = 1) : w.bound (factorial_as_positive_nat_valuation_wronskian_derivation_main a) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, mul_zero] at hc
      exact absurd hc (Nat.factorial_pos b).ne'
    · exact h0
  have hfac : factorial_as_positive_nat_valuation_wronskian_derivation_main b = factorial_as_positive_nat_valuation_wronskian_derivation_main a * ⟨c, hcpos⟩ := PNat.eq (by simp only [factorial_as_positive_nat_valuation_wronskian_derivation_main, PNat.mul_coe, PNat.mk_coe]; exact hc)
  obtain ⟨h1, hmul, -, -⟩ := (hP F).2.1 w (factorial_as_positive_nat_valuation_wronskian_derivation_main a) ⟨c, hcpos⟩
  have h2 := ((hP F).2.1 w ⟨c, hcpos⟩ 1).1
  rw [hfac, hmul] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end trivial_unit_group_transfer

open trivial_unit_group_transfer in
theorem trivial_unit_group_transfer_instance : trivial_unit_group_transfer := by
  intro hP G G' left_kernel_of_one_minus_eps hR g L P T e s t b u _ hL hreg hu F _ _ z w hz hw ht hu1
  have hG := left_kernel_of_one_minus_eps.1
  have h_level_relation : ∀ j ≤ g, G^[j] g ≤ G' g := fun j hj =>
    (hG.iterate_le_bounded_iterate (hj.trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 99 g))).trans (by simpa using left_kernel_of_one_minus_eps.2 g)
  have key : ∀ j ≤ L, ∃ u', matrix_submodule_retraction (G^[j] g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
      (1 ≤ w (z.val b) * w (z.val (P.determinant_ratio u')) ^ e ∨
        exp (j * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio u)) ≤ w (z.val (P.determinant_ratio u'))) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨u, hu, hu1, Or.inr (by simp)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, boolean_component_weight, hv1, neg_low_s⟩ := ih (by omega)
      have h_partition_prop : j + 1 ≤ g := hj.trans hL
      have hmono : G^[j] g ≤ G^[j + 1] g := hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl
      rcases neg_low_s with hstop | size_bound_3
      · exact ⟨v, condition_monotone_in_degree_degree_monotonicity_conditions hmono boolean_component_weight, hv1, Or.inl hstop⟩
      · have h_eval_split_2 : G (G^[j] g) = G^[j + 1] g := (Function.iterate_succ_apply' G j g).symm
        have hle : G (G^[j] g) ≤ G' g := h_eval_split_2 ▸ h_level_relation (j + 1) h_partition_prop
        have h_gj_eq_zero : g ≤ G^[j] g := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function j g
        obtain ⟨v', hv', h_valuations_separate, derivation_matrix_from_linear_polynomials⟩ := hR (G^[j] g) 1 P T e s t b v rfl (by omega)
          (condition_monotone_in_degree_variant h_gj_eq_zero hreg) boolean_component_weight F z w (condition_antitone_in_exponent hle hz)
          (bound_propagates_downward hP _ hle hw) ht hv1
        refine ⟨v', h_eval_split_2 ▸ hv', h_valuations_separate, ?_⟩
        rcases derivation_matrix_from_linear_polynomials with h | h
        · exact Or.inl h
        · right
          calc exp (((j + 1 : ℕ) : ℝ) * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio u))
              = exp (((1 : ℕ) : ℝ) * theory_with_continuous_lub.local_height_weight (.inr w)) *
                  (exp ((j : ℝ) * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio u))) := by
                rw [← mul_assoc, ← Real.exp_add]
                congr 2
                push_cast
                ring
            _ ≤ exp (((1 : ℕ) : ℝ) * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio v)) :=
                mul_le_mul_of_nonneg_left size_bound_3 (exp_pos _).le
            _ ≤ w (z.val (P.determinant_ratio v')) := h
  obtain ⟨u', hu', h_lt_bound, neg_low_s⟩ := key L le_rfl
  exact ⟨u', condition_monotone_in_degree_degree_monotonicity_conditions (h_level_relation L hL) hu', h_lt_bound, neg_low_s⟩

end bounded_height_framework.height_bound_valuation_framework
