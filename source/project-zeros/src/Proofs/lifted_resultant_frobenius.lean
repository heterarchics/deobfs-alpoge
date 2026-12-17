module
public import Proofs.coprime_polynomial_degree
public import Proofs.coprime_eval_lattice_ineq
import Proofs.frobenius_gl_action_commutes
import Proofs.ring_map_invariant_commute

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section heights_valuations_kahler

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)}

abbrev map_poly_to_extension (f : (ZMod p)[X]) : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)[X] := f.map (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))

def lifted_one_point_eval (f g : (ZMod p)[X]) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := reduce_modulo_place (map_poly_to_extension f) (map_poly_to_extension g) s

def lifted_resultant_count (f g : (ZMod p)[X]) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : ℕ :=
  boundary_weight_probabilistic_independence_bounds s (max_nat_degree f g) (linear_combination_at_point (lifted_one_point_eval f g s) (map_poly_to_extension f) (map_poly_to_extension g))

namespace ring_lift_frobenius_shift

theorem ring_equiv_iterate_exists {K : Type} [Field K] (σ : K ≃+* K) (n : ℕ) :
    ∃ τ : K →+* K, ⇑τ = (⇑σ)^[n] := by
  induction n with
  | zero => exact ⟨RingHom.id K, rfl⟩
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨σ.toRingHom.comp τ, by rw [Function.iterate_succ', ← hτ]; rfl⟩

theorem lifted_poly_fixed_by_ring_hom (τ : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (f : (ZMod p)[X]) : (map_poly_to_extension f).map τ = map_poly_to_extension f := by
  simp only [map_poly_to_extension, Polynomial.map_map]
  congr 1
  exact RingHom.ext_zmod _ _

theorem coprime_preserved_under_lift {f g : (ZMod p)[X]} (hfg : IsCoprime f g) : IsCoprime (map_poly_to_extension f) (map_poly_to_extension g) :=
  hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))

theorem resultant_invariant_under_lift (f g : (ZMod p)[X]) : max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g) = max_nat_degree f g :=
  gl2_transform_polynomials.resultant_commutes_with_ring_map_gl2_transform_polynomials _ f g

variable (Λ : chain_threshold_structure (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (f g : (ZMod p)[X])

theorem frobenius_commutes_with_lifted_eval (n : ℕ) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    Λ.tensor_decomposition_full n (lifted_one_point_eval f g s) = reduce_modulo_place (map_poly_to_extension f) (map_poly_to_extension g) (Λ.tensor_decomposition_full n s) := by
  obtain ⟨τ, hτ⟩ := ring_equiv_iterate_exists Λ.φ.symm n
  have h := gl2_transform_polynomials.ternary_invariant_commutes_with_ring_map τ (map_poly_to_extension f) (map_poly_to_extension g) s
  rw [lifted_poly_fixed_by_ring_hom, lifted_poly_fixed_by_ring_hom] at h
  show OnePoint.map _ (reduce_modulo_place (map_poly_to_extension f) (map_poly_to_extension g) s) = _
  rw [chain_threshold_structure.tensor_decomposition_full, ← hτ, h]

theorem eval_mul_shift_nat_eq (n : ℕ) (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : lifted_resultant_count f g (Λ.tensor_decomposition_full n s) = lifted_resultant_count f g s := by
  obtain ⟨τ, hτ⟩ := ring_equiv_iterate_exists Λ.φ.symm n
  have h := gl2_transform_polynomials.one_point_map_commutes τ (lifted_one_point_eval f g s) (map_poly_to_extension f) (map_poly_to_extension g)
  rw [lifted_poly_fixed_by_ring_hom, lifted_poly_fixed_by_ring_hom] at h
  have hr := frobenius_commutes_with_lifted_eval Λ f g n s
  unfold lifted_resultant_count
  change boundary_weight_probabilistic_independence_bounds (Λ.tensor_decomposition_full n s) (max_nat_degree f g) (linear_combination_at_point (reduce_modulo_place (map_poly_to_extension f) (map_poly_to_extension g) (Λ.tensor_decomposition_full n s)) (map_poly_to_extension f) (map_poly_to_extension g)) = _
  rw [← hr]
  rw [chain_threshold_structure.tensor_decomposition_full, ← hτ, h, gl2_transform_polynomials.one_point_invariant_under_map]

theorem eval_mul_factorization_identity (t : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    boundary_weight_probabilistic_independence_bounds t (max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g)) (linear_combination_at_point (reduce_modulo_place (map_poly_to_extension f) (map_poly_to_extension g) t) (map_poly_to_extension f) (map_poly_to_extension g)) =
      lifted_resultant_count f g t := by
  rw [resultant_invariant_under_lift]
  rfl

theorem at_shift_compatible (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) {𝔟 : integral_element_structure M} (h_basis_le : 𝔟.bdd_above_condition) (n : ℕ)
    (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    (generated_module_def (map_poly_to_extension f) (map_poly_to_extension g) (max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g)) 𝔟).at Λ n s = 𝔟.at Λ n (lifted_one_point_eval f g s) := by
  have h_delta_prime_bound : 1 ≤ max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g) := by rw [resultant_invariant_under_lift]; exact hδ
  unfold integral_element_structure.at
  rw [transformed_basis_valuation_equality (coprime_preserved_under_lift hfg) h_delta_prime_bound h_basis_le, frobenius_commutes_with_lifted_eval]

theorem bounded_transfer_under_shift (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) {x : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → M.Sub Unit} {n : ℕ}
    {𝔟 : integral_element_structure M} {ε : ℝ} (h : matrix_step_filtration_foundations.corner_distance_structure Λ x n 𝔟 ε) :
    matrix_step_filtration_foundations.corner_distance_structure Λ (fun s => x (lifted_one_point_eval f g s)) n (generated_module_def (map_poly_to_extension f) (map_poly_to_extension g) (max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g)) 𝔟) ε := by
  have h_delta_prime_bound : 1 ≤ max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g) := by rw [resultant_invariant_under_lift]; exact hδ
  refine ⟨transformed_basis_property (coprime_preserved_under_lift hfg) h_delta_prime_bound h.1, fun s => ?_⟩
  rw [at_shift_compatible Λ f g hfg hδ h.1]
  exact h.2 (lifted_one_point_eval f g s)

end ring_lift_frobenius_shift

variable (f g : (ZMod p)[X])

theorem shifted_family_is_family (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (x : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M) :
    approximable_matrix_step_filtration_foundations (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) fun s => x.1 (lifted_one_point_eval f g s) := by
  intro ε hε
  obtain ⟨n, 𝔟, h⟩ := x.2 ε hε
  exact ⟨n, _, ring_lift_frobenius_shift.bounded_transfer_under_shift _ f g hfg hδ h⟩

def shift_map_def (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (x : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M) :
    type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M :=
  ⟨_, shifted_family_is_family f g hfg hδ x⟩

theorem shift_map_monotone (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) :
    Monotone (shift_map_def (M := M) f g hfg hδ) :=
  fun _ _ h s => h (lifted_one_point_eval f g s)

theorem shift_map_val_eq (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (x : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M) :
    val (shift_map_def f g hfg hδ x) = val x := by
  rw [← type_c.elem_val_eq OnePoint.infty (shift_map_def f g hfg hδ x), ← type_c.elem_val_eq (lifted_one_point_eval f g OnePoint.infty) x]
  rfl

theorem shift_map_top_eq_top (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) :
    shift_map_def (M := M) f g hfg hδ ⊤ = ⊤ :=
  type_c.ext fun s => (type_c.top_eval_is_top_complete_lattice_valuation_rank_3 (lifted_one_point_eval f g s)).trans (type_c.top_eval_is_top_complete_lattice_valuation_rank_3 s).symm

theorem shift_map_norm_bound (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (x : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M) :
    (shift_map_def f g hfg hδ x).sup_value ≤ (max_nat_degree f g : ℝ≥0∞) * x.sup_value := by
  have h_delta_prime_bound : 1 ≤ max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g) := by rw [ring_lift_frobenius_shift.resultant_invariant_under_lift]; exact hδ
  have h := gl_twist_ring_hom_communication.norm_le_of_approx_bound (x := x) (y := shift_map_def f g hfg hδ x) (a := 1) (b := max_nat_degree f g) one_ne_zero
    (by omega) (fun ε n 𝔟 hn => ⟨n, _, ring_lift_frobenius_shift.bounded_transfer_under_shift _ f g hfg hδ hn, by
      have hd := transformed_basis_size_bound (ring_lift_frobenius_shift.coprime_preserved_under_lift hfg) h_delta_prime_bound hn.1
      rw [show ((max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g) : ℕ) : ℝ) = (max_nat_degree f g : ℝ) by rw [ring_lift_frobenius_shift.resultant_invariant_under_lift]] at hd
      rw [Nat.cast_one, one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hd (NNReal.coe_nonneg _)⟩)
  simpa using h

theorem shift_map_gen_commutes (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (n : ℕ) {𝔟 : integral_element_structure M} (h_basis_le : 𝔟.bdd_above_condition) :
    shift_map_def f g hfg hδ (type_c.gen (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) n 𝔟 h_basis_le) =
      type_c.gen (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) n (generated_module_def (map_poly_to_extension f) (map_poly_to_extension g) (max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g)) 𝔟)
        (transformed_basis_property (ring_lift_frobenius_shift.coprime_preserved_under_lift hfg) (by rw [ring_lift_frobenius_shift.resultant_invariant_under_lift]; exact hδ) h_basis_le) :=
  type_c.ext fun s => (ring_lift_frobenius_shift.at_shift_compatible _ f g hfg hδ h_basis_le n s).symm

theorem shift_map_distance_nonexpanding (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (x y : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M) :
    valued_lattice.D1_lt_d (shift_map_def f g hfg hδ x) (shift_map_def f g hfg hδ y) ≤ valued_lattice.D1_lt_d x y :=
  (type_c.sup_dist_char_pointwise _ _ _).2 fun s => (type_c.sup_dist_char_pointwise x y _).1 le_rfl (lifted_one_point_eval f g s)

theorem shift_map_seminorm_inequality (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (x : type_c (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) M)
    (s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (z : M.F) :
    (lifted_resultant_count f g s : ℝ) * type_c.lipschitz_extension (lifted_one_point_eval f g s) z x ≤ type_c.lipschitz_extension s ((lifted_resultant_count f g s : ℝ≥0) • z) (shift_map_def f g hfg hδ x) := by
  have h_delta_prime_bound : 1 ≤ max_nat_degree (map_poly_to_extension f) (map_poly_to_extension g) := by rw [ring_lift_frobenius_shift.resultant_invariant_under_lift]; exact hδ
  refine gl_twist_ring_hom_communication.cost_le_of_generated_le (c := fun x => (lifted_resultant_count f g s : ℝ) * type_c.lipschitz_extension (lifted_one_point_eval f g s) z x)
    (c' := fun x => type_c.lipschitz_extension s ((lifted_resultant_count f g s : ℝ≥0) • z) (shift_map_def f g hfg hδ x))
    (A := lifted_resultant_count f g s * norm_from_origin z) (A' := norm_from_origin ((lifted_resultant_count f g s : ℝ≥0) • z))
    (mul_nonneg (Nat.cast_nonneg _) dist_nonneg) dist_nonneg ?_ ?_ ?_ x
  · intro x y
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (type_c.quotient_distance_bound _ _ _ _) (Nat.cast_nonneg _)
  · intro x y
    exact (type_c.quotient_distance_bound _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (shift_map_distance_nonexpanding f g hfg hδ x y)) dist_nonneg)
  · intro n 𝔟 h
    rw [shift_map_gen_commutes f g hfg hδ n h, type_c.evaluation_agrees_on_generators, type_c.evaluation_agrees_on_generators]
    simp only [integral_element_structure.normalized_birkhoff_sum]
    have hc := coprime_eval_inequality (ring_lift_frobenius_shift.coprime_preserved_under_lift hfg) h_delta_prime_bound h ((chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).tensor_decomposition_full n s)
      ((chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).Q n • z)
    rw [ring_lift_frobenius_shift.eval_mul_factorization_identity, ring_lift_frobenius_shift.eval_mul_shift_nat_eq] at hc
    have hs : (lifted_resultant_count f g s : ℝ≥0) • ((chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).Q n • z) =
        (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p).Q n • ((lifted_resultant_count f g s : ℝ≥0) • z) := by
      rw [smul_smul, smul_smul, mul_comm]
    rw [hs] at hc
    rw [ring_lift_frobenius_shift.frobenius_commutes_with_lifted_eval, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (NNReal.coe_nonneg _)

def shift_action_on_module (hfg : IsCoprime f g) (hδ : 1 ≤ max_nat_degree f g) (ξ : linear_recurrence_and_polynomial_bounds p M) : linear_recurrence_and_polynomial_bounds p M :=
  step_function_structure_entropy_decomposition_determinant.map_step_function ⟨shift_map_def f g hfg hδ, shift_map_monotone f g hfg hδ⟩ (shift_map_val_eq f g hfg hδ) (shift_map_top_eq_top f g hfg hδ) ξ

end heights_valuations_kahler

end spectral_character_approximation.coprime_polynomial_existence
