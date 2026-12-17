import Proofs.bounded_existence_chains
import Proofs.bounded_growth_height
import Proofs.bounded_complex_properties_2
import Proofs.bounded_integrality

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.H
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H gl_scaling_invariance MvPolynomial bounded_growth_height_transcendence
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 (mv_poly_height_bound_mul mv_poly_height_bound_pow variable_satisfies mv_poly_height_bound_mono)
open scoped IntermediateField

theorem local_section_existence_consequence : local_section_existence_hypothesis_chains_and_bounded_existence := fun D K R f_preserves_bound hr cl ⟨h_q, a₀, z₀, m, hm, c, hc, submatrix_2⟩ => by
  classical
  obtain ⟨-, -, ζ, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.pair_action_identity R {z | vanishing_ideal_cone_geometry R z} f_preserves_bound fun _ h => h
  have m0 : ℚ⟮h_q⟯ ≤ ℚ⟮ζ⟯ := IntermediateField.adjoin_simple_le_iff.2 (a3 ▸ IntermediateField.subset_adjoin _ _ a₀)
  have r1 : K.r 3 ≤ R := by omega
  have height_zero_real : R ≤ R := le_rfl
  obtain ⟨b, hb⟩ : ∃ b, b = A 1 R := ⟨_, rfl⟩
  have bound_iterated : b ≤ A 1 R := hb.le
  rw [← hb] at a_le_t_minus_invR_times_J_with_Q
  have g : ∀ z, ∃ g : MvPolynomial (Option (Fin (K.r 3))) ℤ, vanishing_ideal_cone_geometry R z → matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2.analytic_path_structure g (b + (b.factorial * b + b * 1)) ∧
      ∀ u, aeval (fun o : Option _ => o.elim ζ u) g = b.factorial * z := fun z => by
    by_cases h : vanishing_ideal_cone_geometry R z
    swap
    · exact ⟨0, fun k => (h k).elim⟩
    obtain ⟨q, q_bracket_bound, pm_identity, rfl⟩ := a_le_t_minus_invR_times_J_with_Q z h
    have ev_negation_identity := fun i => (fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b _ (fast_growing_bounds_algebraic.K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) (pm_identity i))).2.2.2.2.2.2 _ rfl
    choose d hd using fun i => Nat.dvd_factorial (q.coeff i).den_pos (ev_negation_identity i).1
    refine ⟨∑ i ∈ Finset.range (b + 1), C (d i * (q.coeff i).num) * X none ^ i, fun _ => ⟨valuation_finsum (fun i k => mv_poly_height_bound_mul (low_degree_small_coeff ?_)
      (mv_poly_height_bound_mono (mv_poly_height_bound_pow (variable_satisfies _) i) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.1 k)))))
      ((Finset.card_range _).trans_le Nat.lt_two_pow_self), fun u => ?_⟩⟩
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos (Dvd.intro_left _ (hd i).symm))
        (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ev_negation_identity i).2))
    · rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le q_bracket_bound), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : ((q.coeff i).num : ℂ) = (q.coeff i : ℂ) * (q.coeff i).den := by exact_mod_cast (q.coeff i).mul_den_eq_num.symm
      simp only [map_mul, map_pow, aeval_X, eq_intCast, map_intCast, map_natCast, Option.elim, Algebra.smul_def, eq_ratCast, e]
      rw [hd i]
      push_cast
      ring
  choose g hg using g
  refine ⟨ζ, monotone_nat_index a1 (A_monotone_lie_algebra_determinant_bounds (by decide)), ⟨a2, m0 z₀.2⟩, fun c₀ => ?_, m, hm, c, hc, fun Z N x y w => (submatrix_2 Z N x y w).imp fun l h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.map fun Λ => { Λ with
      p_adic_main_theorem := fun σ x x' u e => Λ.p_adic_main_theorem σ x x' u ((IntermediateField.adjoin_simple_le_iff
        (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2 e
          (m0 (IntermediateField.mem_adjoin_simple_self ℚ h_q))) }⟩⟩
  obtain ⟨𝓟, p1, p2⟩ := cl c₀
  clear a_le_t_minus_invR_times_J_with_Q a3 a1 a2 m0 submatrix_2 hc hm z₀ a₀ cl hb hr
  let f : MvPolynomial (Fin (K.r 3)) ℂ → MvPolynomial (Option (Fin (K.r 3))) ℤ := fun P =>
    ∑ ν ∈ P.support, g (P.coeff ν) * ∏ i, X (some i) ^ ν i
  have f1 : ∀ P ∈ 𝓟, ∀ u, aeval (fun o : Option _ => o.elim ζ u) (f P) = 0 ↔ eval u P = 0 := fun P k u => by
    have : aeval (fun o : Option _ => o.elim ζ u) (f P) = b.factorial * eval u P := by
      rw [eval_eq', Finset.mul_sum]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
      rw [map_mul, (hg _ ((p1 P k).2 ν)).2, map_prod, mul_assoc]
      simp only [map_pow, aeval_X]
      rfl
    rw [this, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 b.factorial_ne_zero)]
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Option (Fin (K.r 3))) ℤ) (f '' 𝓟)).1
    (IsNoetherian.noetherian _)
  refine ⟨𝓔, fun x k => ?_, fun u o => .trans ⟨fun h P k => (f1 P k u).1 ?_, fun h x k => ?_⟩ (p2 u o)⟩
  · obtain ⟨P, k', rfl⟩ := e1 k
    have dg : ∀ ν ∈ P.support, Finsupp.degree ν ≤ R := fun ν n => (le_totalDegree n).trans (p1 P k').1
    refine mv_poly_height_bound_mono (valuation_finsum (X := (R + 1) ^ K.r 3) (fun ν n => mv_poly_height_bound_mul (hg _ ((p1 P k').2 ν)).1 (product_card_bound_analytic_combinatorics _ fun i _ => mv_poly_height_bound_mono
      (mv_poly_height_bound_pow (variable_satisfies _) _) (Nat.mul_le_mul_right 1 ((Finsupp.le_degree i ν).trans (dg ν n))))) (((Finset.card_le_card fun ν n =>
        N.bounded_integrality.mem_pair_set_iff.2 (dg ν n)).trans N.bounded_integrality.fintype_card_as_ncard).trans Nat.lt_two_pow_self.le)) ?_
    rw [Finset.card_fin]
    repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply gl_scaling_invariance.ad f_preserves_bound | apply filter_mul_step f_preserves_bound | apply nat_poly_bound_growth_bound_predicates f_preserves_bound | apply A_factorial_bound f_preserves_bound
  · exact (Submodule.span_le (p := RingHom.ker (aeval (R := ℤ) fun o : Option _ => o.elim ζ u).toRingHom)).2 h
      (e2 ▸ Submodule.subset_span ⟨P, k, rfl⟩)
  · obtain ⟨P, k', rfl⟩ := e1 k
    exact (f1 P k' u).2 (h P k')
end fast_growing_bounds_algebraic.H
