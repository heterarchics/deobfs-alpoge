module
public import Proofs.bounded_poly_approximation_mono
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_bound_computability
public import Proofs.fiber_subring_polynomial
public import Proofs.witt_vector_coefficient_ratios
public import Proofs.iterated_bound_approximation

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) (J : ℝ)

abbrev bounded_approximation_predicate (c : s.σ.Γ) (n : ℕ) (w : X.K) : Prop := approximable_by_bounded_polys X.F J (C.eval_at_gamma c) (C.eval2_at_gamma c) n w

structure bounded_approximation_structure (n : ℕ) : Prop where
  eqn_poly : ∀ c, (make_size_from_height_scaled X.F J).half_module.size (C.G c) ≤ n
  poly : (make_size_from_height_scaled X.F J).poly_height_instance.size C.π ≤ n
  value : ∀ a, (make_size_from_height_scaled X.F J).size (C.a a) ≤ n
  eval_at_gamma : ∀ c c', C.bounded_approximation_predicate J c n (C.eval_at_gamma c')
  eval2_at_gamma : ∀ c c', C.bounded_approximation_predicate J c n (C.eval2_at_gamma c')
  ratio : ∀ c c' j, C.bounded_approximation_predicate J c n (C.ratio_of_coefficients c c' j)

variable {C J}

theorem bounded_approximation_structure.mono {m n : ℕ} (h : C.bounded_approximation_structure J m) (hm : m ≤ n) : C.bounded_approximation_structure J n :=
  ⟨fun c => (h.eqn_poly c).trans hm, h.poly.trans hm, fun a => (h.value a).trans hm,
    fun c c' => (h.eval_at_gamma c c').mono hm, fun c c' => (h.eval2_at_gamma c c').mono hm, fun c c' j => (h.ratio c c' j).mono hm⟩

end global_covering_structure

theorem admissible_family_structure.model_bounded.main_approximation_bound_linear_recurrence_and_polynomial_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {s : graph_data_with_weight_condition} {d b : ℕ} {Ω : Type}
    (hs : s.model_bounded b) (hd : d ≤ b) {V : admissible_family_structure s d Ω} (hV : V.model_bounded b) (o : Ω) :
    (V.C o).bounded_approximation_structure (V.J o) (iterated_99_composition^[5] G b) := by
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hgb : s.σ.g ≤ G^[5] b := hG.weight_dominate 5 hs.model.genus_2
  have hdb : d ≤ G^[5] b := hG.weight_dominate 5 hd
  have hcb : degree_bound_polynomial_linear_recurrence_and_polynomial_bounds s.σ.g ≤ G^[5] b := degree_bound_polynomial_iterate_upper_bound hG (i := 0) (hG.weight_dominate 0 hs.model.genus_2)
  have he := V.fiber_property_J o
  have left_kernel_of_one_minus_eps : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ iterated_99_composition^[5] G b := fun n hn hx =>
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step hn hx) (by norm_num)
  have hb : ∀ {x : ℕ}, x ≤ b → x ≤ iterated_99_composition^[5] G b := fun hx => hG.base_bound_implies_iterate_bound 5 hx
  have hE := fun c => (V.C o).affine_open_contains_evaluation_range c
  refine ⟨fun c => left_kernel_of_one_minus_eps (5 + 30) (by norm_num) (geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map hG hg hgb hdb hcb he (hE c)),
    hb (hV.poly o), fun a => hb (hV.value o a), fun c c' => ?_, fun c c' => ?_, fun c c' j => ?_⟩
  · exact (geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_condition_diophantine_approximation_bounds_5.relation_holds_for_first_component hG hg hgb hdb hcb he (hE c) hcb (V.clamped_quantized_step c')).mono
      (left_kernel_of_one_minus_eps (5 + 74) (by norm_num) le_rfl)
  · exact (geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_condition_diophantine_approximation_bounds_5.relation_holds_for_second_component hG hg hgb hdb hcb he (hE c) hcb (V.clamped_quantized_step c')).mono
      (left_kernel_of_one_minus_eps (5 + 74) (by norm_num) le_rfl)
  · exact (geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_condition_diophantine_approximation_bounds_5.ratio_bound_at_iterate hG hg hgb hdb hcb he (hE c) hcb (V.clamped_quantized_step c' j)
      (V.clamped_quantized_step c 0)).mono (left_kernel_of_one_minus_eps (5 + 74) (by norm_num) le_rfl)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
