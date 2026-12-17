module
public import Proofs.maximal_reduction_bounded_lift
public import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p]

structure witness_data_linear_recurrence_and_polynomial_bounds (M : perfect_ring_data p k K A) (E : α → A) where
  x : A
  y : A
  s : A
  G : (witt_vector_length_two p k)[X][Y]
  Q : α → (witt_vector_length_two p k)[X][Y]
  N : ℕ
  monic : G.Monic
  aeval_eq_zero : aevalAeval x y G = 0
  basis_element_in_first_component : s ∈ Submodule.span (witt_vector_length_two p k) (Set.range E)
  xs_in_span : x * s ∈ Submodule.span (witt_vector_length_two p k) (Set.range E)
  red_s_ne_zero : M.red s ≠ 0
  aeval_derivative_power_identity : ∀ a, E a * aevalAeval x y (derivative G) ^ N = aevalAeval x y (Q a) * s
  adjoin_conjugate_ranges_is_top : IntermediateField.adjoin k {M.red x, M.red y} = ⊤
  coordinate_field_transcendental_separable : dual_separation_condition k (M.red x)

namespace witness_data_linear_recurrence_and_polynomial_bounds
variable {M : perfect_ring_data p k K A} {E : α → A} (c : witness_data_linear_recurrence_and_polynomial_bounds M E) {P : place_type_measure_minkowski_constructions k K}

def good_function_structure_probabilistic_independence_bounds (P : place_type_measure_minkowski_constructions k K) : Prop := valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (M.red c.x) (M.red c.y) (restrict_witt_vector_polynomial c.G) P

omit [CharP K p] in
theorem aeval_G_is_zero_lifting_and_vanishing_conditions : aevalAeval (M.red c.x) (M.red c.y) (restrict_witt_vector_polynomial c.G) = 0 := by
  rw [← M.red_commutes_with_two_var_poly_eval, c.aeval_eq_zero, map_zero]

omit [CharP K p] in
private theorem aeval_in_subring_lifting_and_vanishing_conditions {S : Subring A} (hl : ∀ l, algebraMap (witt_vector_length_two p k) A l ∈ S) {x y : A}
    (hx : x ∈ S) (hy : y ∈ S) (Q : (witt_vector_length_two p k)[X][Y]) : aevalAeval x y Q ∈ S := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine S.mul_mem ?_ (S.pow_mem hy _)
    induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
    | monomial m l =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
      exact S.mul_mem (hl l) (S.pow_mem hx _)

variable {c}

omit [CharP K p] in
theorem good_function_structure_probabilistic_independence_bounds.good_poly_y_degree_le_one (h : c.good_function_structure_probabilistic_independence_bounds P) : P.1 (M.red c.y) ≤ 1 :=
  valuation_y_bound_from_monic_poly P (map_preserves_monic c.monic) c.aeval_G_is_zero_lifting_and_vanishing_conditions h.1

omit [CharP K p] in
theorem good_function_structure_probabilistic_independence_bounds.good_poly_s_in_range (h : c.good_function_structure_probabilistic_independence_bounds P) :
    ∃ b, M.maximal_reduction_element E P b ∧ P.1 (M.red (E b)) = P.1 (M.red c.s) := by
  have hle : ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red c.s) := by
    intro a
    have e := congrArg (fun u => P.1 (M.red u)) (c.aeval_derivative_power_identity a)
    simp only [map_mul, map_pow, M.red_commutes_with_two_var_poly_eval, map_commutes_with_derivative_linear_recurrence_and_polynomial_bounds] at e
    rw [h.2, one_pow, mul_one] at e
    rw [e]
    exact mul_le_of_le_one_left' (valuation_le_one_on_aevalAeval P h.1 h.good_poly_y_degree_le_one _)
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.red_s_ne_zero
  have hex : ∃ b, P.1 (M.red c.s) ≤ P.1 (M.red (E b)) := by
    by_contra cubic_diophantine_bound_for_helper_fn
    simp only [not_exists, not_le] at cubic_diophantine_bound_for_helper_fn
    have key : ∀ u ∈ Submodule.span (witt_vector_length_two p k) (Set.range E), P.1 (M.red u) < P.1 (M.red c.s) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu => obtain ⟨a, rfl⟩ := hu; exact cubic_diophantine_bound_for_helper_fn a
      | zero => rw [map_zero, map_zero]; exact zero_lt_iff.2 hs0
      | add u w _ _ hu hw => rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hw)
      | smul l u _ hu =>
        rw [Algebra.smul_def, map_mul, map_mul, M.residue_map_coe_eq_residue]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P _)) hu
    exact lt_irrefl _ (key _ c.basis_element_in_first_component)
  obtain ⟨b, hb⟩ := hex
  have heq := le_antisymm (hle b) hb
  refine ⟨b, ⟨fun h0 => hs0 ?_, fun a => (hle a).trans heq.ge⟩, heq⟩
  rw [← heq, h0, map_zero]

theorem good_function_structure_probabilistic_independence_bounds.good_poly_lift_y_degree (h : c.good_function_structure_probabilistic_independence_bounds P) {φ : M.Lift} (hφ : P.1 (φ.digit_value c.x) ≤ 1) : P.1 (φ.digit_value c.y) ≤ 1 := by
  have hx : φ.hom c.x ∈ lifted_subring_witt_vector_length_two p P.1.integer :=
    lifted_subring_mem_iff.2 ⟨by rw [φ.witt_coeff_eq_red]; exact h.1, hφ⟩
  have hF : ∀ i j, ((map_poly_along_ring_hom (algebraMap k K) c.G).coeff i).coeff j ∈ lifted_subring_witt_vector_length_two p P.1.integer := by
    intro i j
    simp only [map_poly_along_ring_hom, coeff_map, coe_mapRingHom]
    exact ring_hom_maps_lifted_subring (fun a => valuation_unit_bound_valuation_derivation_degree P a) _
  have hQ : ∀ i, ((map_poly_along_ring_hom (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).coeff i ∈
      lifted_subring_witt_vector_length_two p P.1.integer := by
    intro i
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (hF i j) (Subring.pow_mem _ hx _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ H : (witt_vector_length_two p k)[X][Y], ((map_poly_along_ring_hom (algebraMap k K) H).map (evalRingHom (φ.hom c.x))).eval
      (φ.hom c.y) = φ.hom (aevalAeval c.x c.y H) := fun H => by
    rw [map_evalRingHom_eval, φ.lift_commutes_with_polynomial_eval]
  have h0 : ((map_poly_along_ring_hom (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x))).eval (φ.hom c.y) = 0 := by
    rw [homogeneous_form_eval_diophantine_approximation_main_2, c.aeval_eq_zero, map_zero]
  have hy0 : witt_coeff_zero_ring_hom (φ.hom c.y) ∈ P.1.integer := by
    rw [φ.witt_coeff_eq_red]; exact h.good_poly_y_degree_le_one
  have hd : witt_coeff_zero_ring_hom ((derivative ((map_poly_along_ring_hom (algebraMap k K) c.G).map (evalRingHom (φ.hom c.x)))).eval
      (φ.hom c.y)) = aevalAeval (M.red c.x) (M.red c.y) (derivative (restrict_witt_vector_polynomial c.G)) := by
    rw [derivative_map, ← pushforward_commutes_with_derivative, homogeneous_form_eval_diophantine_approximation_main_2, φ.witt_coeff_eq_red, M.red_commutes_with_two_var_poly_eval, map_commutes_with_derivative_linear_recurrence_and_polynomial_bounds]
  have h2 : P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (restrict_witt_vector_polynomial c.G))) = 1 := h.2
  have kernel_nonzero : aevalAeval (M.red c.x) (M.red c.y) (derivative (restrict_witt_vector_polynomial c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h2; exact zero_ne_one h2
  have hc : (aevalAeval (M.red c.x) (M.red c.y) (derivative (restrict_witt_vector_polynomial c.G)))⁻¹ ∈ P.1.integer := by
    change P.1 _ ≤ 1
    rw [map_inv₀, h2, inv_one]
  have hmem := hensel_lift_in_lifted_subring hQ h0 hy0 hc (by rw [hd]; exact inv_mul_cancel₀ kernel_nonzero)
  exact (lifted_subring_mem_iff.1 hmem).2

omit [CharP K p] in
private theorem good_function_structure_probabilistic_independence_bounds.good_poly_lift_integrality (h : c.good_function_structure_probabilistic_independence_bounds P) {φ : M.Lift} (hφ : P.1 (φ.digit_value c.x) ≤ 1)
    (hy : P.1 (φ.digit_value c.y) ≤ 1) (Q : (witt_vector_length_two p k)[X][Y]) :
    φ.hom (aevalAeval c.x c.y Q) ∈ lifted_subring_witt_vector_length_two p P.1.integer :=
  aeval_in_subring_lifting_and_vanishing_conditions (S := (lifted_subring_witt_vector_length_two p P.1.integer).comap φ.hom)
    (fun l => by
      rw [Subring.mem_comap, φ.frobenius_lift]
      exact ring_hom_maps_lifted_subring (fun a => valuation_unit_bound_valuation_derivation_degree P a) l)
    (lifted_subring_mem_iff.2 ⟨by rw [φ.witt_coeff_eq_red]; exact h.1, hφ⟩)
    (lifted_subring_mem_iff.2 ⟨by rw [φ.witt_coeff_eq_red]; exact h.good_poly_y_degree_le_one, hy⟩) Q

theorem good_function_structure_probabilistic_independence_bounds.integral_lift_vanishing (h : c.good_function_structure_probabilistic_independence_bounds P) {φ : M.Lift} (hφ : P.1 (φ.digit_value c.x) ≤ 1) : M.is_integral_over_adjoin E P φ := by
  have hm := h.good_poly_lift_integrality hφ (h.good_poly_lift_y_degree hφ)
  have transcendence_basis_implies_intermediate_field_generation : IsUnit c.s := M.red_nonzero_is_unit _ c.red_s_ne_zero
  have hg1 : P.1 (M.red (aevalAeval c.x c.y (derivative c.G))) = 1 := by
    rw [M.red_commutes_with_two_var_poly_eval, map_commutes_with_derivative_linear_recurrence_and_polynomial_bounds]; exact h.2
  have hg0 : M.red (aevalAeval c.x c.y (derivative c.G)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  have hgu := M.red_nonzero_is_unit _ hg0
  have hgi : φ.hom (Ring.inverse (aevalAeval c.x c.y (derivative c.G))) ∈ lifted_subring_witt_vector_length_two p P.1.integer := by
    refine unit_in_lifted_subring (hm (derivative c.G)) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hgu, map_one]
    · rw [φ.witt_coeff_eq_red, M.red_preserves_ring_inverse]
      change P.1 _ ≤ 1
      rw [map_inv₀, hg1, inv_one]
  have hr : ∀ a, φ.hom (E a * Ring.inverse c.s) ∈ lifted_subring_witt_vector_length_two p P.1.integer := by
    intro a
    have e2 : aevalAeval c.x c.y (derivative c.G) ^ c.N * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N
        = 1 := by
      rw [← mul_pow, Ring.mul_inverse_cancel _ hgu, one_pow]
    have eval_rename_sum_inr_eq_aeval_map := Ring.mul_inverse_cancel _ transcendence_basis_implies_intermediate_field_generation
    have e : E a * Ring.inverse c.s =
        aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N := by
      linear_combination (Ring.inverse c.s * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) *
        c.aeval_derivative_power_identity a - (E a * Ring.inverse c.s) * e2 +
        (aevalAeval c.x c.y (c.Q a) * Ring.inverse (aevalAeval c.x c.y (derivative c.G)) ^ c.N) * eval_rename_sum_inr_eq_aeval_map
    rw [e, map_mul, map_pow]
    exact Subring.mul_mem _ (hm _) (Subring.pow_mem _ hgi _)
  obtain ⟨b, hb, hbs⟩ := h.good_poly_s_in_range
  have hs0 : P.1 (M.red c.s) ≠ 0 := (Valuation.ne_zero_iff _).2 c.red_s_ne_zero
  have hw1 : P.1 (M.red (E b * Ring.inverse c.s)) = 1 := by
    rw [map_mul, M.red_preserves_ring_inverse, map_mul, map_inv₀, hbs, mul_inv_cancel₀ hs0]
  have hw0 : M.red (E b * Ring.inverse c.s) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  have hwu := M.red_nonzero_is_unit _ hw0
  have hwi : φ.hom (Ring.inverse (E b * Ring.inverse c.s)) ∈ lifted_subring_witt_vector_length_two p P.1.integer := by
    refine unit_in_lifted_subring (hr b) ?_ ?_
    · rw [← map_mul, Ring.mul_inverse_cancel _ hwu, map_one]
    · rw [φ.witt_coeff_eq_red, M.red_preserves_ring_inverse]
      change P.1 _ ≤ 1
      rw [map_inv₀, hw1, inv_one]
  have hbu := M.red_nonzero_is_unit _ hb.1
  refine perfect_ring_data.lift_validity_from_quotients hb fun a => ?_
  have embed_torsion := Ring.mul_inverse_cancel _ hwu
  have matrix_dim := Ring.mul_inverse_cancel _ hbu
  have e : E a * Ring.inverse (E b) = E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s) := by
    linear_combination (-(E a * Ring.inverse (E b))) * embed_torsion +
      (E a * Ring.inverse c.s * Ring.inverse (E b * Ring.inverse c.s)) * matrix_dim
  rw [e]
  have hmem := Subring.mul_mem _ (hr a) hwi
  rw [← map_mul] at hmem
  exact (lifted_subring_mem_iff.1 hmem).2

theorem good_function_structure_probabilistic_independence_bounds.good_poly_x_in_set (h : c.good_function_structure_probabilistic_independence_bounds P) : c.x ∈ M.bounded_lift_subalgebra E P := by
  obtain ⟨b, hb, hbs⟩ := h.good_poly_s_in_range
  have boolean_component_weight : P.1 (M.red (c.s * Ring.inverse (E b))) = 1 := by
    rw [map_mul, M.red_preserves_ring_inverse, map_mul, map_inv₀, hbs,
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 c.red_s_ne_zero)]
  exact perfect_ring_data.integral_closure_divisibility (perfect_ring_data.span_quotient_is_integral hb c.basis_element_in_first_component) boolean_component_weight
    (perfect_ring_data.span_quotient_is_integral hb c.xs_in_span) (mul_assoc _ _ _).symm

theorem good_function_structure_probabilistic_independence_bounds.member_y_in_module (h : c.good_function_structure_probabilistic_independence_bounds P) : c.y ∈ M.bounded_lift_subalgebra E P :=
  perfect_ring_data.valuation_unit_ball_membership.2 fun φ hφ =>
    ⟨h.good_poly_y_degree_le_one, h.good_poly_lift_y_degree (perfect_ring_data.valuation_unit_ball_membership.1 h.good_poly_x_in_set φ hφ).2⟩

theorem good_function_structure_probabilistic_independence_bounds.aeval_in_module (h : c.good_function_structure_probabilistic_independence_bounds P) (Q : (witt_vector_length_two p k)[X][Y]) :
    aevalAeval c.x c.y Q ∈ M.bounded_lift_subalgebra E P :=
  aeval_in_subring_lifting_and_vanishing_conditions (S := (M.bounded_lift_subalgebra E P).toSubring) (fun l => (M.bounded_lift_subalgebra E P).algebraMap_mem l)
    h.good_poly_x_in_set h.member_y_in_module Q

end witness_data_linear_recurrence_and_polynomial_bounds
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
