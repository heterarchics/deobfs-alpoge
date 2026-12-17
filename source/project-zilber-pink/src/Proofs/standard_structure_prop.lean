import Proofs.p_adic_valuation_charts
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.bounded_coefficient_decomposition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition IsLocalRing
open frobenius_lift_framework (graded_structure)
section
variable {n l : ℕ} {H : graded_structure n l}
theorem main_prop_holds_for_std_structure (property_N : algebraic_group_decomposition.integral_lattice_basis_property) (σ : algebraic_group_decomposition.Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => bounded_chart_structure H c := by
  obtain ⟨c, -, h⟩ := σ.factorial_unit_implies_H_properties
  obtain ⟨c', -, h'⟩ := property_N n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have triple_y_one_one_y_inv : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → algebraic_group_decomposition.base_change_data c' (⊤ : Subring R) := fun u =>
    (triple_y_one_one_y_inv u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : sq_matrix n R}, IsUnit ((c + c').factorial : R) → g ∈ algebraic_group_decomposition.G H Λ ⊤ →
      weight_condition_and_lattice_diff H Λ g ∧ g⁻¹ ∈ algebraic_group_decomposition.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.G_is_in_domain m, fun i j z => by_contra fun k => z (algebraic_group_decomposition.differential_order.G_subset m i j k)⟩,
    ((h _ u).1.G_has_inverses m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (bounded_det_F a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((action_inverse_id a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_weight_support_and_adic_conditions_3 a τ).1
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit (h _ u').1.two] at q'
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit t] at q
  obtain ⟨δ, ⟨d1, k, matrix_right_inverse, matrix_left_inverse⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', unit_shift_lemma, pair_four_eq_neg_2⟩, -⟩ := (q 1).1 (one_weight_support_and_adic_conditions (Λ := ⊤)).1
  have mp : ∀ {δ : sq_matrix n ℤ} {g k : sq_matrix n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, algebraic_group_decomposition.map_matrix_preserves_group τ t matrix_right_inverse, mp matrix_left_inverse⟩ ⟨d2, _, mul_mem (algebraic_group_decomposition.map_matrix_preserves_group τ t unit_shift_lemma) m, by
    rw [← mul_assoc, ← mp pair_four_eq_neg_2, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from regular_scalar_cancellation (triple_y_one_one_y_inv u).isRegular (by
    rw [matrix_left_inverse, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, pair_four_eq_neg_2, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (a1 u unit_shift_lemma).1)])]
  exact mul_mem (a1 u unit_shift_lemma).2 matrix_right_inverse
end
variable {p m m' : ℕ} {e : Loc p} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : matrix_inverse_data e.s.N m R} {b : matrix_inverse_data e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : sq_matrix e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : sq_matrix e.s.N R}
variable (v : p_adic_complete_regular p e.w.V)
include v
variable (K : hensel_lift_structure p e.H e.μ Λ)
include K
variable (o : a.base_change_data p e.H e.μ Λ)
include o
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
