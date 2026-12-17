module

public import Proofs.canonical_energy_state
public import Proofs.dual_map_equivalence

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval

variable {F F' : Flat} {I : Finset Nat_index_type} {x : path_2 Nat_index_type} {r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)}

theorem add_zero_identity_mixed_sub_approximation_convergence (x : path_2 Nat_index_type) : truncated_shift x 0 = path_2.zero_2 := ite_eq_left le_rfl

theorem norm_squared_equals_inner_product (I : Finset Nat_index_type) (x : path_2 Nat_index_type) : indexed_norm I x ^ 2 = path_2.step_repr_inner_product_formula I x x :=
  Real.sq_sqrt (self_inner_nonneg I x)

theorem gaussian_measure_characterization (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r) (hx : is_valid_indexed_element I x)
    (one : ∀ y ≥ (0 : ℝ), r.one_2 ⟨path_2.zero_2, 0⟩ ⟨truncated_shift x y, 0⟩ = Real.exp (y ^ 2 * indexed_norm I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.ones_matrix (fun _ : Unit => ⟨path_2.zero_2, 0⟩)
      (fun o : Bool => if o then ⟨truncated_shift x y, β⟩ else ⟨path_2.zero_2, 0⟩) = softplus_gaussian_expectation (y * indexed_norm I x) β 0) :
    asymptotic_moment_conditions F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨path_2.zero_2, 0⟩) (fun _ : Unit => ⟨truncated_shift x y, 0⟩) 1 (fun _ => zero_step_function I)
      fun _ => hx.truncated_shift y).congr fun j => ?_
    simp only [neg_zero, scale_zero_id]
    rw [unit_reduces_to]
    exact ex_respects_eqv one_pos zero_element_is_zero (equiv_refl_inner_product_convergence _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨path_2.zero_2, 0⟩) (fun o : Bool => if o then ⟨truncated_shift x y, β⟩ else ⟨path_2.zero_2, 0⟩)
      (fun _ _ => 1) (fun _ => zero_step_function I) fun o => ?_).congr fun j => matrix_ex_respects_eqv one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [zero_step_function I, hx.truncated_shift y]
    · rw [neg_zero, scale_zero_id]
      exact zero_element_is_zero
    · cases o
      · change ((canonical_energy_state I j path_2.zero_2).up 0).multivariate_polynomial_data_witt_vector_valuation_filtration_3
        rw [scale_zero_id]
        exact zero_element_is_zero
      · exact equiv_refl_inner_product_convergence _

theorem symmetric_bilinear_form_property (h0 : compatible_relation r) (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff r (fun _ : Bool => truncated_shift x) (fun _ : Bool => truncated_shift x) fun _ _ => path_2.step_repr_inner_product_formula I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.supported_implies_self_comparable

theorem field_membership_implies_integral_element (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r) (h0 : compatible_relation r) (hx : is_valid_indexed_element I x) : asymptotic_moment_conditions F I x := by
  have hf := symmetric_bilinear_form_property h0 hx
  refine gaussian_measure_characterization h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.exp_formula (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) true hy, norm_squared_equals_inner_product, sub_zero, zero_add]
  · exact hf.forward_formula (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) true hy β 0

theorem field_hom_preserves_integrality (hm : flat_equivalence F F') (h : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r) (h0 : compatible_relation r) (hx : is_valid_indexed_element I x) : asymptotic_moment_conditions F' I x := by
  have hf := symmetric_bilinear_form_property h0 hx
  refine gaussian_measure_characterization (h.swap_2 hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [norm_pair_commute, hf.bilinear_form_pr_explicit (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) true hy, norm_squared_equals_inner_product, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.reverse_formula (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) (fun _ => add_zero_identity_mixed_sub_approximation_convergence x) true hy β 0)
    refine congrArg NNReal.toReal ((r.rmk_dual_spec _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.int_neg_primrec]

theorem normal_cdf_symmetry_inequality {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussian_tail_probability_indexed_norm_entropy_fiber σ b ≤ 1 - gaussian_tail_probability_indexed_norm_entropy_fiber σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : gaussian_tail_probability_indexed_norm_entropy_fiber σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), gaussian_tail_probability_indexed_norm_entropy_fiber]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc gaussian_tail_probability_indexed_norm_entropy_fiber σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - gaussian_tail_probability_indexed_norm_entropy_fiber σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, gaussian_tail_probability_indexed_norm_entropy_fiber]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval
