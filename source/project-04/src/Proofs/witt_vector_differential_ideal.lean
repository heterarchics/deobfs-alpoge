import Proofs.valuation_submodule_constructions
import Proofs.filtered_submodule_growth
import Proofs.divisor_condition_scaling
set_option autoImplicit false

namespace transcendence_main_conjectures.divisor_filtered_submodules.C
open transcendence_main_conjectures.C

theorem range_mul_product (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ]
    [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : derivation_approximation_framework.tangent_space_structure z D) (μ : ValuationSubring K → ℕ) (a b : ℕ) :
    C_valuation_submodule_constructions_2 D μ a * C_valuation_submodule_constructions_2 D μ b ≤ C_valuation_submodule_constructions_2 D μ (a + b) :=
  have r := fun m => ((C_implies_main_result k K f.fg σ z D f).1 μ m).1
  Submodule.mul_le.2 fun _ p _ q => (r _ _).2 (by simpa only [mul_one] using divisor_multiplicative differential_ideal_condition_holds_algebraic_independence_transfer_4 f ((r _ _).1 p) ((r _ _).1 q))

theorem max_det_abs (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (tag_of : derivation_approximation_framework.uniform_bounded_property) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) : transcendence_main_conjectures.C.graded_algebra_growth_property := by
  rintro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top f' μ l pull_preserves_finite_type ⟨le_E_j, u, g, tb, n, hg⟩
  have r := (C_implies_main_result k K f.fg σ z D f).1 μ
  have h := low fun a m => ((r l).1 _).1 (hg a m)
  obtain ⟨c, c0, hc⟩ := transcendence_basis_constant_bound differential_ideal_condition_holds_algebraic_independence_transfer_4 f lifted_char_poly_eval height_function_diameter_properties_from_analyticity tb n h
  obtain ⟨S, hS⟩ := f.fg
  obtain ⟨d, d0, L, hd⟩ := den differential_ideal_condition_holds_algebraic_independence_transfer_4 f tag_of tb n h (Subtype.val : S → K)
  exact ⟨fun c c' => ⟨fg_submodule_scaling (fun a => (r a).2.1 pull_preserves_finite_type) c, filtered_submodule_mul_bound (range_mul_product C_implies_main_result differential_ideal_condition_holds_algebraic_independence_transfer_4 f μ) c c'⟩, atom_2 (range_mul_product C_implies_main_result differential_ideal_condition_holds_algebraic_independence_transfer_4 f μ) (((r 0).1 _).2 degree_bound_s)
    (fun a => (r a).2.1 pull_preserves_finite_type) (trace_and_rank_formula f.tb f'.tb.1) top le_E_j tb.1 n c0 d0 hg (((r _).1 _).2 hc) hS fun a m =>
      ((r _).1 _).2 (hd a (m.imp_right fun q => ⟨⟨a, q⟩, rfl⟩))⟩

end transcendence_main_conjectures.divisor_filtered_submodules.C
