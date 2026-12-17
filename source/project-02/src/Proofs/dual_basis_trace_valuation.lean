import Proofs.transcendental_trace_duality

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module

theorem matrix_det_in_subring_valuation_basis_trace_duality {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (S : Subring R) (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hM _ _) _

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dual_basis_trace_identity (β : Basis ι K⟮f⟯ L) (hB : (Algebra.traceForm K⟮f⟯ L).Nondegenerate) (a : ι) (w : L) :
    Algebra.trace K⟮f⟯ L ((Algebra.traceForm K⟮f⟯ L).dualBasis hB β a * w) = β.repr w a := by
  conv_lhs => rw [← β.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, LinearMap.map_smul, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
  simp

variable [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : closure_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem dual_basis_valuation_bound (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (β' : ι → L)
    (h_matrix_identity_2 : ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a)
    (co_intertwining : ∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → ∀ a, ∀ V ∈ relevant_valuations_set W f, (β.repr x a : L) ∈ V.V)
    (a : ι) :
    ∀ V ∈ relevant_valuations_set W f, β' a ∈ V.V := by
  classical
  have cl := h.closure K L W hW f hf
  by_contra hc
  push_neg at hc
  obtain ⟨eval_subst_valuation, hV1, hy1⟩ := hc
  have residual_vector : β' a ≠ 0 := fun e => hy1 (e ▸ eval_subst_valuation.V.zero_mem)
  obtain ⟨t, t0, ht, kernel_vanishes_on_range_complement, hV0, h1⟩ := loc_scale h hW cl.1 cl.2.1 residual_vector
  have drop_prefix_x : W.valuation t⁻¹ < 1 := by
    refine (valuation_lt_one_iff_valuation_ring_lifting_residue W (inv_ne_zero t0)).2 ?_
    rw [inv_inv]; intro level_weight; apply hy1
    have := eval_subst_valuation.V.mul_mem _ _ (ht eval_subst_valuation hV1) ((constant_function_in_set eval_subst_valuation t).2 level_weight)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this
  obtain ⟨p, hp1, h_44⟩ := cl.2.2.2.2.2.2.1 (β' a / algebraMap K L t) ht
  set y' := aeval f p * (β' a / algebraMap K L t) with h_y_def
  have val_y_eq_one : kernel_vanishes_on_range_complement.V.valuation y' = 1 := by rw [h_y_def, Valuation.map_mul, hp1 kernel_vanishes_on_range_complement hV0, h1, one_mul]
  refine (valuation_bound_from_transcendental_valuation_basis_trace_duality h hW hf y' h_44 ?_ kernel_vanishes_on_range_complement hV0).ne val_y_eq_one
  intro b hb q n hq
  obtain ⟨q', hq', weight_bounded⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_44 hb)
  have qq : q = q' :=
    (transcendental_iff_injective.1 hf) ((trace_equals_aeval h hW hf hq).symm.trans (trace_equals_aeval h hW hf hq'))
  subst qq
  refine (aeval_valuation_lt_one_iff_coeff_lt_one h hW hf hV0 weight_bounded).1 ?_ n
  rw [← trace_equals_aeval h hW hf hq]
  have e0 : y' * b = (aeval (AdjoinSimple.gen K f) p * algebraMap K K⟮f⟯ t⁻¹) • (β' a * b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, h_y_def, map_inv₀]
    ring
  rw [e0, LinearMap.map_smul, h_matrix_identity_2, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul,
    AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, mul_comm (aeval f p), mul_assoc]
  exact mul_small_by_subring_mem kernel_vanishes_on_range_complement.V ((algebraMap_valuation_lt_one_iff kernel_vanishes_on_range_complement _).2 drop_prefix_x) (kernel_vanishes_on_range_complement.V.mul_mem _ _
    ((kernel_vanishes_on_range_complement.V.valuation_le_one_iff _).1 (hp1 kernel_vanishes_on_range_complement hV0).le) (co_intertwining b (transcendental_element_in_valuation_rings h hW hf hb) a kernel_vanishes_on_range_complement hV0))

theorem gram_determinant_unit_valuation (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (beta_le_a : ∀ a, β a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f)
    (co_intertwining : ∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → ∀ a, ∀ V ∈ relevant_valuations_set W f, (β.repr x a : L) ∈ V.V) :
    ∀ V ∈ relevant_valuations_set W f,
      V.V.valuation ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) = 1 := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := transcendental_finite_dimensional_valuation_derivation_degree hf
  have hB := traceForm_nondegenerate K⟮f⟯ L
  obtain ⟨β', h_matrix_identity_2⟩ : ∃ β' : ι → L, ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a :=
    ⟨_, dual_basis_trace_identity β hB⟩
  have derivative_height_bound_weierstrass_height_lattice : (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)) *
      (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β' a * β' c)) = 1 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have eval_one_neg_three_sum_twelve : β' c = ∑ b, Algebra.trace K⟮f⟯ L (β' b * β' c) • β b := by
      simp_rw [h_matrix_identity_2]; exact (β.sum_repr (β' c)).symm
    calc ∑ b, Algebra.trace K⟮f⟯ L (β a * β b) * Algebra.trace K⟮f⟯ L (β' b * β' c) =
        Algebra.trace K⟮f⟯ L (β a * β' c) := by
          conv_rhs => rw [eval_one_neg_three_sum_twelve]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      _ = if a = c then 1 else 0 := by rw [mul_comm, h_matrix_identity_2, β.repr_self, Finsupp.single_apply]
  intro V hV
  have formal_derivative_lift : ∀ a, β' a ∈ V.V := fun a => dual_basis_valuation_bound h hW hf β β' h_matrix_identity_2 co_intertwining a V hV
  have bV : ∀ a, β a ∈ V.V := fun a => transcendental_element_in_valuation_rings h hW hf (beta_le_a a) V hV
  have mem : ∀ y : ι → L, (∀ a, ∀ V ∈ relevant_valuations_set W f, y a ∈ V.V) →
      (((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (y a * y c)).det : K⟮f⟯) : L) ∈ V.V := by
    intro y hy
    rw [← IntermediateField.algebraMap_apply, RingHom.map_det]
    exact matrix_det_in_subring_valuation_basis_trace_duality V.V.toSubring _ fun a c => main_sum_filtration_bound h hW hf
      (fun V' hV' => V'.V.mul_mem _ _ (hy a V' hV') (hy c V' hV')) hV
  have h1 := congrArg (fun x : K⟮f⟯ => V.V.valuation (x : L)) (congrArg Matrix.det derivative_height_bound_weierstrass_height_lattice)
  simp only [Matrix.det_mul, Matrix.det_one, IntermediateField.coe_mul, IntermediateField.coe_one,
    Valuation.map_mul, Valuation.map_one] at h1
  have mG := mem β fun a V' hV' => transcendental_element_in_valuation_rings h hW hf (beta_le_a a) V' hV'
  have scaled_square_minus_one := mem β' fun a V' hV' => dual_basis_valuation_bound h hW hf β β' h_matrix_identity_2 co_intertwining a V' hV'
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 mG) ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ _ := mul_le_of_le_one_right' ((V.V.valuation_le_one_iff _).2 scaled_square_minus_one)

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
