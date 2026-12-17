import Proofs.theta_abelian_heights
import Proofs.theta_function_lattice_bounds
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.pointwise_product_bilinear_shift
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure Matrix Module

def matrix_power {I J : Type} (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

section
variable {I J : Type}

theorem pointwise_product_smul_both (c d : ℂ) (x : I → ℂ) (y : J → ℂ) : matrix_power (c • x) (d • y) = (c * d) • matrix_power x y := by
  funext p
  simp only [matrix_power, Pi.smul_apply, smul_eq_mul]
  ring

theorem pointwise_product_smul_left (c : ℂ) (x : I → ℂ) (y : J → ℂ) : matrix_power (c • x) y = c • matrix_power x y := by
  funext p
  simp only [matrix_power, Pi.smul_apply, smul_eq_mul]
  ring

theorem pointwise_product_smul_right (c : ℂ) (x : I → ℂ) (y : J → ℂ) : matrix_power x (c • y) = c • matrix_power x y := by
  funext p
  simp only [matrix_power, Pi.smul_apply, smul_eq_mul]
  ring

theorem pointwise_product_nonzero_complex {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : matrix_power x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem bilinear_form_nonzero {x : I → Q} {y : J → Q} (hx : x ≠ 0) (hy : y ≠ 0) : to_function x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem pointwise_product_ring_hom_commutes (e : Q →+* ℂ) (a : I → Q) (b : J → Q) : matrix_power (e ∘ a) (e ∘ b) = e ∘ to_function a b := by
  funext p
  simp only [matrix_power, to_function, Function.comp_apply, map_mul]

theorem pointwise_product_differentiable [Fintype I] [Fintype J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → I → ℂ} {f' : E → J → ℂ}
    (h : Differentiable ℂ f) (h' : Differentiable ℂ f') : Differentiable ℂ fun z => matrix_power (f z) (f' z) :=
  differentiable_pi.2 fun p => (differentiable_pi.1 h p.1).mul (differentiable_pi.1 h' p.2)

end

theorem exp_sum_rearrangement (χ χ' a b c d : ℂ) (h : a + b = c + d) :
    χ * Complex.exp a * (χ' * Complex.exp b) = χ * Complex.exp c * (χ' * Complex.exp d) := by
  have e : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  linear_combination χ * χ' * e

variable {g : ℕ}

theorem bilinear_form_add_left_pointwise_product_bilinear_shift (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : subfield_bounded_by_D_w H (z + w) l = subfield_bounded_by_D_w H z l + subfield_bounded_by_D_w H w l := by
  simp only [subfield_bounded_by_D_w, Matrix.mulVec_add, dotProduct_add]

theorem bilinear_form_sub_left (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : subfield_bounded_by_D_w H (z - w) l = subfield_bounded_by_D_w H z l - subfield_bounded_by_D_w H w l := by
  simp only [subfield_bounded_by_D_w, Matrix.mulVec_sub, dotProduct_sub]

theorem bilinear_form_neg_left (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : subfield_bounded_by_D_w H (-z) l = -subfield_bounded_by_D_w H z l := by
  simp only [subfield_bounded_by_D_w, Matrix.mulVec_neg, dotProduct_neg]

theorem bilinear_form_neg_right (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : subfield_bounded_by_D_w H z (-l) = -subfield_bounded_by_D_w H z l := by
  simp only [subfield_bounded_by_D_w, star_neg, neg_dotProduct]

theorem weighted_product_term {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ}
    (h : T_analytic_structure (RingHom.id ℂ) Λ X) : Cone Set.univ fun p : (Fin g → ℂ) × (Fin g → ℂ) => matrix_power (X p.1) (X p.2) := by
  have hd : Differentiable ℂ fun p : (Fin g → ℂ) × (Fin g → ℂ) => matrix_power (X p.1) (X p.2) :=
    pointwise_product_differentiable (h.diff.comp differentiable_fst) (h.diff.comp differentiable_snd)
  refine ⟨isOpen_univ, isPreconnected_univ, ring_automorphism_lifting.K.analytic_on_nhd_of_differentiable isOpen_univ hd.differentiableOn,
    fun p _ => pointwise_product_nonzero_complex (h.ne _) (h.ne _), ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := h.compact_set_of_matrices
    refine ⟨C ×ˢ C, hC.prod hC, Set.subset_univ _, fun p _ => ?_⟩
    obtain ⟨z, hz, h1⟩ := hc p.1
    obtain ⟨w, hw, h2⟩ := hc p.2
    obtain ⟨c, e1⟩ := (h.inj _ _).2 h1
    obtain ⟨d, e2⟩ := (h.inj _ _).2 h2
    refine ⟨(z, w), ⟨hz, hw⟩, c * d, ?_⟩
    show matrix_power (X p.1) (X p.2) = (c * d) • matrix_power (X z) (X w)
    rw [e1, e2, pointwise_product_smul_both]
  · intro p _ t c hc
    have key : ∀ i j, X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i = c * (X p.1 i * X p.2 j) := by
      intro i j
      have a1 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.1 i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℂ X p.1)).comp (ContinuousLinearMap.fst ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.1).hasFDerivAt i).comp p hasFDerivAt_fst
      have a2 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.2 j)
          (((ContinuousLinearMap.proj j).comp (fderiv ℂ X p.2)).comp (ContinuousLinearMap.snd ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.2).hasFDerivAt j).comp p hasFDerivAt_snd
      have a3 := hasFDerivAt_pi'.1 (hd p).hasFDerivAt (i, j)
      have a_le_t_minus_invR_times_J_with_Q := a3.unique (a1.mul a2)
      have iterated_double_bound_ackermann_five : fderiv ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => matrix_power (X p.1) (X p.2)) p t (i, j) =
          X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i := DFunLike.congr_fun a_le_t_minus_invR_times_J_with_Q t
      rw [← iterated_double_bound_ackermann_five, hc]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne p.2)
    rw [Pi.zero_apply] at hi hj
    refine Prod.ext (h.injective_linear_preserves_rank p.1 t.1 (c - fderiv ℂ X p.2 t.2 j / X p.2 j) ?_)
      (h.injective_linear_preserves_rank p.2 t.2 (c - fderiv ℂ X p.1 t.1 i / X p.1 i) ?_)
    · funext i'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hj ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.2 t.2 j) hj
      linear_combination key i' j + X p.1 i' * e
    · funext j'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hi ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.1 t.1 i) hi
      linear_combination key i j' + X p.2 j' * e

variable {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}

theorem prime_factor_nonzero_scalar (h : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    matrix_power (ϑ (z + l + w)) (ϑ (z + l - w)) = c • matrix_power (ϑ (z + w)) (ϑ (z - w)) ∧ matrix_power (ϑ (z + l)) (ϑ (z + l)) = c • matrix_power (ϑ z) (ϑ z) := by
  obtain ⟨χ, -, e⟩ := h.affine_transform l hl
  refine ⟨_, ?_, by rw [e, pointwise_product_smul_both]⟩
  rw [add_right_comm z l w, add_sub_right_comm z l w, e, e, pointwise_product_smul_both]
  congr 1
  refine exp_sum_rearrangement _ _ _ _ _ _ ?_
  rw [bilinear_form_add_left_pointwise_product_bilinear_shift, bilinear_form_sub_left]
  ring

theorem u_shift_by_smul (h : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    matrix_power (ϑ (z + (w + l))) (ϑ (z - (w + l))) = c • matrix_power (ϑ (z + w)) (ϑ (z - w)) ∧
      matrix_power (ϑ (w + l)) (ϑ (-(w + l))) = c • matrix_power (ϑ w) (ϑ (-w)) := by
  obtain ⟨χ, -, e⟩ := h.affine_transform l hl
  obtain ⟨χ', -, e'⟩ := h.affine_transform (-l) (neg_mem hl)
  refine ⟨_, ?_, by rw [neg_add, e, e', pointwise_product_smul_both]⟩
  rw [← add_assoc, show z - (w + l) = z - w + -l by abel, e, e', pointwise_product_smul_both]
  congr 1
  refine exp_sum_rearrangement _ _ _ _ _ _ ?_
  simp only [bilinear_form_add_left_pointwise_product_bilinear_shift, bilinear_form_sub_left, bilinear_form_neg_left, bilinear_form_neg_right]
  ring

theorem theta_double_shift_lattice_scalar_factor (h : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) {l m : Fin g → ℂ} (hl : l ∈ Λ) (hm : m ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    matrix_power (ϑ (z + l + (w + m))) (ϑ (z + l - (w + m))) = c • matrix_power (ϑ (z + w)) (ϑ (z - w)) ∧
      matrix_power (matrix_power (ϑ (z + l)) (ϑ (z + l))) (matrix_power (ϑ (w + m)) (ϑ (-(w + m)))) = c • matrix_power (matrix_power (ϑ z) (ϑ z)) (matrix_power (ϑ w) (ϑ (-w))) := by
  obtain ⟨c, h1, h2⟩ := prime_factor_nonzero_scalar h hl z (w + m)
  obtain ⟨d, h3, h4⟩ := u_shift_by_smul h hm z w
  exact ⟨c * d, by rw [h1, h3, smul_smul], by rw [h2, h4, pointwise_product_smul_both]⟩

end theta_abelian_variety_heights.P.pointwise_product_bilinear_shift

open theta_abelian_variety_heights.P.pointwise_product_bilinear_shift in
theorem theta_abelian_variety_heights.P.height_bounded_symmetric_assembly (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (near_quadratic_approximation_theorem : theta_abelian_variety_heights.is_fraction_of_algebraic) (cmp : theta_abelian_variety_heights.bounded_height_difference) : theta_abelian_variety_heights.height_bounded_symmetric := by
  intro g G _ e Λ u hb I _ H y hs
  obtain ⟨ϑ, hT, kernel_nonzero, ratio_le_sum_cross⟩ := hs.ex
  obtain ⟨n, Λ', X, hle, hX⟩ := hb.proj_comp_distrib
  obtain ⟨r, hr⟩ := group_action_lifting.T.lattice_bounded_in_ball hb.lattice_span
  obtain ⟨B, hB⟩ := cmp ((Fin g → ℂ) × (Fin g → ℂ)) (I × I) ((I × I) × (I × I)) (Fin n × Fin n) e
    (fun p => matrix_power (ϑ (p.1 + p.2)) (ϑ (p.1 - p.2))) (fun p => matrix_power (matrix_power (ϑ p.1) (ϑ p.1)) (matrix_power (ϑ p.2) (ϑ (-p.2))))
    (fun p => matrix_power (X p.1) (X p.2)) (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)
    (pointwise_product_differentiable (hT.diff.comp (differentiable_fst.add differentiable_snd))
      (hT.diff.comp (differentiable_fst.sub differentiable_snd)))
    (pointwise_product_differentiable (pointwise_product_differentiable (hT.diff.comp differentiable_fst) (hT.diff.comp differentiable_fst))
      (pointwise_product_differentiable (hT.diff.comp differentiable_snd) (hT.diff.comp differentiable_snd.neg)))
    (fun p => ⟨pointwise_product_nonzero_complex (kernel_nonzero _) (kernel_nonzero _), pointwise_product_nonzero_complex (pointwise_product_nonzero_complex (kernel_nonzero _) (kernel_nonzero _)) (pointwise_product_nonzero_complex (kernel_nonzero _) (kernel_nonzero _))⟩) (weighted_product_term hX)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (by
      rintro ⟨z, w⟩
      obtain ⟨l, hl, h1⟩ := hr z
      obtain ⟨m, hm, h2⟩ := hr w
      obtain ⟨c, h3, h4⟩ := theta_double_shift_lattice_scalar_factor hT (neg_mem hl) (neg_mem hm) (z + l) (w + m)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h3 h4
      obtain ⟨c1, e1⟩ := (hX.inj z (z + l)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hl))
      obtain ⟨c2, e2⟩ := (hX.inj w (w + m)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hm))
      refine ⟨(z + l, w + m), ⟨h1, h2⟩, c, c1 * c2, h3, h4, ?_⟩
      show matrix_power (X z) (X w) = (c1 * c2) • matrix_power (X (z + l)) (X (w + m))
      rw [← pointwise_product_smul_both, ← e1, ← e2])
  have hy : ∀ a, y a ≠ 0 := by
    intro a h0
    obtain ⟨z, hz⟩ := hb.mvpoly_eq_sum_monomials_from_support a
    obtain ⟨c, hc⟩ := ratio_le_sum_cross z a hz
    refine kernel_nonzero z ?_
    rw [hc, h0]
    funext i
    simp
  have main : ∀ a b, |(theta_abelian_variety_heights.ht ∘ y) (a + b) + (theta_abelian_variety_heights.ht ∘ y) (a - b) - 2 * (theta_abelian_variety_heights.ht ∘ y) a - (theta_abelian_variety_heights.ht ∘ y) b -
      (theta_abelian_variety_heights.ht ∘ y) (-b)| ≤ B := by
    intro a b
    obtain ⟨z, hz⟩ := hb.mvpoly_eq_sum_monomials_from_support a
    obtain ⟨w, hw⟩ := hb.mvpoly_eq_sum_monomials_from_support b
    obtain ⟨c1, e1⟩ := ratio_le_sum_cross (z + w) (a + b) (add_mem hz hw)
    obtain ⟨c2, e2⟩ := ratio_le_sum_cross (z - w) (a - b) (sub_mem hz hw)
    obtain ⟨matrix_divisibility_implies_subspace_preservation, phi_preserves_sum_condition⟩ := ratio_le_sum_cross z a hz
    obtain ⟨four_element_fin_vector, bounded_rational_projection_from_linear_map⟩ := ratio_le_sum_cross w b hw
    obtain ⟨shifted_cl_index, bounded_height_and_index_main_implication⟩ := ratio_le_sum_cross (-w) (-b) (neg_mem hw)
    have h1 := hB (z, w) (theta_abelian_variety_heights.to_function (y (a + b)) (y (a - b))) (theta_abelian_variety_heights.to_function (theta_abelian_variety_heights.to_function (y a) (y a)) (theta_abelian_variety_heights.to_function (y b) (y (-b))))
      (c1 * c2) (matrix_divisibility_implies_subspace_preservation * matrix_divisibility_implies_subspace_preservation * (four_element_fin_vector * shifted_cl_index)) (by
        show matrix_power (ϑ (z + w)) (ϑ (z - w)) = _
        rw [e1, e2, pointwise_product_smul_both, pointwise_product_ring_hom_commutes]) (by
        show matrix_power (matrix_power (ϑ z) (ϑ z)) (matrix_power (ϑ w) (ϑ (-w))) = _
        rw [phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, pointwise_product_smul_both, pointwise_product_smul_both, pointwise_product_smul_both, pointwise_product_ring_hom_commutes, pointwise_product_ring_hom_commutes, pointwise_product_ring_hom_commutes])
    rw [(hk I I _ _).2.2.2.1 (hy _) (hy _),
      (hk (I × I) (I × I) _ _).2.2.2.1 (bilinear_form_nonzero (hy _) (hy _)) (bilinear_form_nonzero (hy _) (hy _)),
      (hk I I (y a) (y a)).2.2.2.1 (hy _) (hy _), (hk I I (y b) (y (-b))).2.2.2.1 (hy _) (hy _)] at h1
    simp only [Function.comp_apply]
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := near_quadratic_approximation_theorem G (theta_abelian_variety_heights.ht ∘ y) B (fun a => (hk I I (y a) (y a)).1) main
  exact ⟨h1, 4 * B, h2⟩
