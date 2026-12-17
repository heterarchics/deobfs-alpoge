module
public import Proofs.frobenius_lift_witt
public import Proofs.separable_char_p_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p]

namespace perfect_ring_data
variable (M : perfect_ring_data p k K A) (E : α → A) (P : place_type_measure_minkowski_constructions k K)

def maximal_reduction_element (b : α) : Prop := M.red (E b) ≠ 0 ∧ ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red (E b))

def is_integral_over_adjoin (φ : M.Lift) : Prop :=
  ∀ b, M.maximal_reduction_element E P b → ∀ a, P.1 (φ.digit_value (E a * Ring.inverse (E b))) ≤ 1

def bounded_lift_subalgebra : Subalgebra (witt_vector_length_two p k) A where
  carrier := {u | ∀ φ : M.Lift, M.is_integral_over_adjoin E P φ → φ.hom u ∈ lifted_subring_witt_vector_length_two p P.1.integer}
  mul_mem' {u v} hu boolean_component_weight φ hφ := by
    rw [map_mul]
    exact Subring.mul_mem _ (hu φ hφ) (boolean_component_weight φ hφ)
  add_mem' {u v} hu boolean_component_weight φ hφ := by
    rw [map_add]
    exact Subring.add_mem _ (hu φ hφ) (boolean_component_weight φ hφ)
  algebraMap_mem' l φ _ := by
    rw [φ.frobenius_lift]
    exact ring_hom_maps_lifted_subring (fun a => (Valuation.mem_integer_iff _ _).2 (valuation_unit_bound_valuation_derivation_degree P a)) l

def exponential_value_achieved : Prop :=
  ∃ z ∈ M.bounded_lift_subalgebra E P, P.1 (dual_derivation k M.pair_def (M.red z)) = WithZero.exp (finsupp_valuation k M.pair_def P)

variable {M E P}

omit [CharP K p] in
private theorem lift_membership_characterization {φ : M.Lift} {u : A} :
    φ.hom u ∈ lifted_subring_witt_vector_length_two p P.1.integer ↔ P.1 (M.red u) ≤ 1 ∧ P.1 (φ.digit_value u) ≤ 1 := by
  rw [lifted_subring_mem_iff, φ.witt_coeff_eq_red, Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rfl

private theorem lift_integer_divisibility {φ : M.Lift} {u v w : A} (boolean_component_weight : φ.hom v ∈ lifted_subring_witt_vector_length_two p P.1.integer)
    (hv1 : P.1 (M.red v) = 1) (hw : φ.hom w ∈ lifted_subring_witt_vector_length_two p P.1.integer) (h : u * v = w) :
    φ.hom u ∈ lifted_subring_witt_vector_length_two p P.1.integer := by
  have hr : M.red v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hunit := M.red_nonzero_is_unit v hr
  have hinv : φ.hom (Ring.inverse v) ∈ lifted_subring_witt_vector_length_two p P.1.integer := by
    refine unit_in_lifted_subring boolean_component_weight (by rw [← map_mul, Ring.mul_inverse_cancel v hunit, map_one]) ?_
    rw [φ.witt_coeff_eq_red, Valuation.mem_integer_iff, M.red_preserves_ring_inverse, map_inv₀, hv1, inv_one]
  have hu : u = w * Ring.inverse v := by
    rw [← h, mul_assoc, Ring.mul_inverse_cancel v hunit, mul_one]
  rw [hu, map_mul]
  exact Subring.mul_mem _ hw hinv

omit [CharP K p] in
private theorem quotient_red_bound {b : α} (hb : M.maximal_reduction_element E P b) (a : α) :
    P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
  have h0 : 0 < P.1 (M.red (E b)) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hb.1
  rw [map_mul, M.red_preserves_ring_inverse, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ h0]
  exact hb.2 a

omit [CharP K p] in
private theorem quotient_lift_integrality {φ : M.Lift} {b : α} (hb : M.maximal_reduction_element E P b)
    (h : ∀ a, P.1 (φ.digit_value (E a * Ring.inverse (E b))) ≤ 1) (a : α) :
    φ.hom (E a * Ring.inverse (E b)) ∈ lifted_subring_witt_vector_length_two p P.1.integer :=
  lift_membership_characterization.2 ⟨quotient_red_bound hb a, h a⟩

omit [CharP K p] in
theorem valuation_unit_ball_membership {u : A} : u ∈ M.bounded_lift_subalgebra E P ↔
    ∀ φ : M.Lift, M.is_integral_over_adjoin E P φ → P.1 (M.red u) ≤ 1 ∧ P.1 (φ.digit_value u) ≤ 1 :=
  forall_congr' fun _ => imp_congr_right fun _ => lift_membership_characterization

theorem lift_validity_from_quotients {φ : M.Lift} {b : α} (hb : M.maximal_reduction_element E P b)
    (h : ∀ a, P.1 (φ.digit_value (E a * Ring.inverse (E b))) ≤ 1) : M.is_integral_over_adjoin E P φ := by
  intro b' hb' a
  have hunit := M.red_nonzero_is_unit _ hb'.1
  have hv1 : P.1 (M.red (E b' * Ring.inverse (E b))) = 1 := by
    have h0 : P.1 (M.red (E b)) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hb.1
    rw [map_mul, M.red_preserves_ring_inverse, map_mul, map_inv₀, le_antisymm (hb.2 b') (hb'.2 b), mul_inv_cancel₀ h0]
  have hm := lift_integer_divisibility (quotient_lift_integrality hb h b') hv1 (quotient_lift_integrality hb h a)
    (u := E a * Ring.inverse (E b')) (by rw [mul_assoc, ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ hunit, one_mul])
  exact (lift_membership_characterization.1 hm).2

omit [CharP K p] in
theorem quotient_is_integral_bounded_lift_integrality {b : α} (hb : M.maximal_reduction_element E P b) (a : α) :
    E a * Ring.inverse (E b) ∈ M.bounded_lift_subalgebra E P :=
  fun _ hφ => quotient_lift_integrality hb (hφ b hb) a

omit [CharP K p] in
theorem span_quotient_is_integral {b : α} (hb : M.maximal_reduction_element E P b) {s : A}
    (hs : s ∈ Submodule.span (witt_vector_length_two p k) (Set.range E)) : s * Ring.inverse (E b) ∈ M.bounded_lift_subalgebra E P := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact quotient_is_integral_bounded_lift_integrality hb a
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul l x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx l

omit [CharP K p] in
theorem homogeneous_poly_eval_quotient_integral {b : α} (hb : M.maximal_reduction_element E P b) {Φ : MvPolynomial α (witt_vector_length_two p k)} {n : ℕ}
    (hΦ : Φ.IsHomogeneous n) : MvPolynomial.aeval E Φ * Ring.inverse (E b) ^ n ∈ M.bounded_lift_subalgebra E P := by
  rw [Φ.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hn : ∑ i ∈ d.support, d i = n := by
    have := hΦ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, mul_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [← mul_pow]
  exact Subalgebra.pow_mem _ (quotient_is_integral_bounded_lift_integrality hb i) _

theorem integral_closure_divisibility {u v w : A} (boolean_component_weight : v ∈ M.bounded_lift_subalgebra E P) (hv1 : P.1 (M.red v) = 1)
    (hw : w ∈ M.bounded_lift_subalgebra E P) (h : u * v = w) : u ∈ M.bounded_lift_subalgebra E P :=
  fun φ hφ => lift_integer_divisibility (boolean_component_weight φ hφ) hv1 (hw φ hφ) h

omit [CharP K p] in
private theorem valuations_above_finite [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] (f : K) : {P : place_type_measure_minkowski_constructions k K | 1 < P.1 f}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (polys_coeff_ne_one_finite hf).subset fun P hP => ne_of_gt hP

omit [CharP K p] in
theorem bad_lifts_finite [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] [Finite α] (φ : M.Lift) :
    {P : place_type_measure_minkowski_constructions k K | ¬M.is_integral_over_adjoin E P φ}.Finite := by
  refine (Set.finite_iUnion fun a : α => Set.finite_iUnion fun b : α =>
    valuations_above_finite (φ.digit_value (E a * Ring.inverse (E b)))).subset fun P hP => ?_
  simp only [is_integral_over_adjoin, not_forall, not_le] at hP
  obtain ⟨b, _, a, h⟩ := hP
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, h⟩⟩

end perfect_ring_data
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
