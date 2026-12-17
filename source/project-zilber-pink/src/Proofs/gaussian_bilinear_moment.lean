module

public import Proofs.canonical_energy_state
public import Proofs.involution_equivalence

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval

variable {F F' : Flat} {I : Finset Nat_index_type} {x : path_x Nat_index_type} {r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)}

theorem eval_zero_eq_default (x : path_x Nat_index_type) : supported_smul x 0 = path_x.integrable_zero_2 := if_pos le_rfl

theorem norm_squared_equals_inner_product (I : Finset Nat_index_type) (x : path_x Nat_index_type) : indexed_norm I x ^ 2 = path_x.pairing_formula_via_coefficients I x x :=
  Real.sq_sqrt (self_inner_nonneg I x)

theorem characterization_via_pairing (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r) (hx : is_valid_indexed_element I x)
    (one : ∀ y ≥ (0 : ℝ), r.one_2 ⟨path_x.integrable_zero_2, 0⟩ ⟨supported_smul x y, 0⟩ = Real.exp (y ^ 2 * indexed_norm I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.ones_matrix (fun _ : Unit => ⟨path_x.integrable_zero_2, 0⟩)
      (fun o : Bool => if o then ⟨supported_smul x y, β⟩ else ⟨path_x.integrable_zero_2, 0⟩) = softplus_gaussian_expectation (y * indexed_norm I x) β 0) :
    flat_moment_conditions F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨path_x.integrable_zero_2, 0⟩) (fun _ : Unit => ⟨supported_smul x y, 0⟩) 1
      (fun _ => constant_is_step_function I) fun _ => hx.supported_smul y).congr fun j => ?_
    simp only [neg_zero, scale_zero_id, matrix_form_unit_reduction]
    exact ex_respects_eqv one_pos property_holds_for_default (eqv_is_reflexive _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨path_x.integrable_zero_2, 0⟩)
      (fun o : Bool => if o then ⟨supported_smul x y, β⟩ else ⟨path_x.integrable_zero_2, 0⟩) (fun _ _ => 1)
      (fun _ => constant_is_step_function I) fun o => by cases o; exacts [constant_is_step_function I, hx.supported_smul y]).congr
      fun j => ex_respects_eqv_families one_pos
        (fun _ => by simpa [scale_zero_id, weighted_family.witt_vector_construction] using property_holds_for_default) (fun o => ?_) _
    cases o
    · simpa [scale_zero_id, weighted_family.witt_vector_construction] using property_holds_for_default
    · exact eqv_is_reflexive _

theorem symmetric_bilinear_form_property (h0 : compatible_relation r) (hx : is_valid_indexed_element I x) :
    gaussian_embedding_chernoff r (fun _ : Bool => supported_smul x) (fun _ : Bool => supported_smul x) fun _ _ => path_x.pairing_formula_via_coefficients I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.supported_self_pairing

theorem membership_from_nonnegativity (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r) (h0 : compatible_relation r) (hx : is_valid_indexed_element I x) : flat_moment_conditions F I x :=
  have e := symmetric_bilinear_form_property h0 hx
  have z : ∀ _ : Bool, supported_smul x 0 = path_x.integrable_zero_2 := fun _ => eval_zero_eq_default x
  characterization_via_pairing h hx (fun y hy => by rw [e.ev_z_ratio_formula z z true hy, norm_squared_equals_inner_product]; simp)
    fun y hy β => e.kernel_swap_bool_unit z z true hy β 0

theorem membership_transfer_equivalence_correlation_flat_eval (hm : flat_second_coordinate_negation_equivalence F F') (h : flat_limit_convergence_indexed_norm_entropy_fiber_3 F r) (h0 : compatible_relation r) (hx : is_valid_indexed_element I x) :
    flat_moment_conditions F' I x :=
  have e := symmetric_bilinear_form_property h0 hx
  have z : ∀ _ : Bool, supported_smul x 0 = path_x.integrable_zero_2 := fun _ => eval_zero_eq_default x
  characterization_via_pairing (h.swap_parity_below_bound hm) hx
    (fun y hy => by rw [commutation_of_embedded_elements, e.kernel_pairing_pr_c0 z z true hy, norm_squared_equals_inner_product]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.rmk_dual_spec _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.neg_2])
      (e.kernel_swap_unit_bool z z true hy β 0)

theorem gaussian_cdf_inequality {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : gaussian_tail_probability_indexed_norm_entropy_fiber σ b ≤ 1 - gaussian_tail_probability_indexed_norm_entropy_fiber σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have h1 : (gaussianReal 0 1).real {-b / σ} = 0 := by simp [Measure.real]
  unfold gaussian_tail_probability_indexed_norm_entropy_fiber
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by rw [h1, add_zero]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rcases (show σ * z ≤ -b by linarith).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ((eq_div_iff hσ.ne').2 (by rw [mul_comm]; exact h))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.equivalence_correlation_flat_eval
