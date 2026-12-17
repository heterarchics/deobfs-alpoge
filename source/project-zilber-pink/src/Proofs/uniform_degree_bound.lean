import Proofs.algebraic_transfer_localization
import Proofs.effective_nullstellensatz_bound
import Proofs.trace_integrality_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_height_and_weighted_combinations
open MvPolynomial gl_scaling_invariance K
variable {F : ℕ → ℕ} (scalar_mul_preserves_valuation : bounded_rational_solution_existence_bounded_complex_field_properties) (id : lie_ideal_nerette_bound) (fl : bounded_set_finiteness) (f : ∀ R, A 31 R ≤ F R)
theorem counting_function_monotone_in_k {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : spectral_gap_data a P) (l : a ≤ b) : spectral_gap_data b P :=
  ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem A31_leq_bound (g : fast_growing_structure F) (R) : A 31 R ≤ iterate_99 F R := (up (j := 22 + 9) le_rfl).trans (A_composition_law_bounded_growth_height_transcendence.ge.trans
  (((ack_mono_right 6).iterate 22 (g.le R)).trans (A_compose_function_bound g (by norm_num))))
include scalar_mul_preserves_valuation id fl f
theorem monomial_power_decomposition : C.bounded_denominator_property F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ ι _ a a₀ c h ⟨Q, q, e⟩ v
  choose P p r using h
  obtain ⟨_, k⟩ := finsupp_of_tuple (tower_one_lower_bound (j := 15) b) (base_three_property_automorphism_valuation_transfer n) (S := {P | spectral_gap_data (A 15 R) P ∧ aeval ρ P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial σ ℤ | spectral_gap_data (A 15 R) P ∧ aeval ρ P = 0}
  rw [A_composition_law_bounded_growth_height_transcendence, Nat.card_eq_fintype_card] at k
  obtain ⟨N, m, z, l, l', y, t, u⟩ := effective_nullstellensatz_bound_effective_nullstellensatz_and_derivations (R := A 19 R) scalar_mul_preserves_valuation (tower_one_lower_bound b) (base_three_property_automorphism_valuation_transfer n) (Fintype.card_sum.trans_le (ad b (base_three_property_automorphism_valuation_transfer c) k)) (f := Sum.elim P Subtype.val)
    (Sum.forall.2 ⟨fun i => counting_function_monotone_in_k (p i) (base_three_property_automorphism_valuation_transfer le_rfl), fun i => counting_function_monotone_in_k i.2.1 (up le_rfl)⟩) (counting_function_monotone_in_k q (base_three_property_automorphism_valuation_transfer le_rfl)) fun ξ w => by
      obtain ⟨x, o⟩ := gen b id fl n s d ξ fun P m => w (.inr ⟨P, m⟩)
      rw [← o, ← e]
      exact v x fun i => (congrArg x (r i)).trans ((o _).trans (w (.inl i)))
  have o : A 8 (A 19 R) ≤ F R := (up A_composition_law_bounded_growth_height_transcendence.le).trans (f R)
  refine ⟨N, m, z, l.trans o, l'.trans o, fun i => aeval ρ (y (.inl i)), fun i => ⟨_, counting_function_monotone_in_k (t _) o, rfl⟩, ?_⟩
  have := congrArg (aeval ρ) u
  simp only [map_mul, map_pow, map_natCast, map_sum, map_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← r, ← e] at this
  rwa [Finset.sum_eq_zero (s := .univ) (f := fun i => aeval ρ (y (.inr i)) * aeval ρ i.1) fun i _ => mul_eq_zero_of_right _ i.2.2, add_zero] at this
theorem div_p_in_V : C.localization_transfer F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ m t N h z e
  choose T p r using h
  obtain rfl : t = fun b => aeval ρ (T b) := funext r
  refine inv_sq s z e (Nat.factorial_pos _) fun L _ w M0 h h' i => ?_
  have n' : Fintype.card (σ ⊕ σ) ≤ A 1 R := Fintype.card_sum.trans_le (ad b (j := 0) n n)
  obtain ⟨_, k⟩ := finsupp_of_tuple (tower_one_lower_bound (j := 20) b) (up n') (S := {P | spectral_gap_data (A 20 R) P ∧ aeval w P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial (σ ⊕ σ) ℤ | spectral_gap_data (A 20 R) P ∧ aeval w P = 0}
  rw [A_composition_law_bounded_growth_height_transcendence, Nat.card_eq_fintype_card] at k
  have q : ∀ P : MvPolynomial σ ℤ, spectral_gap_data (A 15 R) P → spectral_gap_data (A 20 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ spectral_gap_data (A 20 R) (formal_derivative_lift P) := fun P a =>
    (rename_coefficient_bound (tower_one_lower_bound b) (base_three_property_automorphism_valuation_transfer n) a).imp (counting_function_monotone_in_k · A_composition_law_bounded_growth_height_transcendence.le) (counting_function_monotone_in_k · A_composition_law_bounded_growth_height_transcendence.le)
  obtain ⟨N', j, z', l, -, y, -, u⟩ := effective_nullstellensatz_bound_effective_nullstellensatz_and_derivations (R := A 23 R) scalar_mul_preserves_valuation (tower_one_lower_bound b) (up n') k (f := Subtype.val) (b := X (.inr i)) (fun i => counting_function_monotone_in_k i.2.1 (up le_rfl))
    ((two_polynomial_properties_equiv (tower_one_lower_bound b)).2 (tower_exp_and_integral_bounds.variable_satisfies (ring_hom_agreement_on_vanishing_elements b (by norm_num)) _)) fun ξ v => (aeval_X _ _).trans (tangent_space_def z e (gen b id fl n s d) ξ
      (fun P a => ⟨v ⟨_, (q P a.1).1, (h P a.2).1⟩, v ⟨_, (q P a.1).2, (h P a.2).2⟩⟩) (fun c => v ⟨_, (q _ (counting_function_monotone_in_k (p c) (base_three_property_automorphism_valuation_transfer le_rfl))).2, h' c⟩) i)
  have := congrArg (aeval w) u
  rw [map_sum, Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ i.2.2), map_mul, map_natCast, map_pow, aeval_X] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (ne_zero_of_dvd_ne_zero M0 (Nat.cast_dvd_cast
    (Nat.dvd_factorial z' (l.trans (A_composition_law_bounded_growth_height_transcendence.le.trans (f R)))))))

end fast_growing_bounds_algebraic.galois_height_and_weighted_combinations
