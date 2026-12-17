import Mathlib
import Proofs.lie_theoretic_analytic_solution
import Proofs.directional_derivative_cocycle
import Proofs.reindex_finset_card_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure equivariant_frame_structure {g : ℕ} {m : Type} [Fintype m] (U : proper_analytic_action_data g m) (𝓜 : Subalgebra ℂ (upper_triangle_function g → ℂ))
    (X : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g) (G : upper_triangle_function g → matrix_over g ℂ) : Prop where
  scalar_multiple_in_eigenspace : ∀ p q, (fun v => X p v q) ∈ 𝓜
  field_structure_def : ∀ i j, (fun v => G v i j) ∈ 𝓜
  equivariant_frame : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (extend_action γ) v (X p v) = X p (extend_action γ v)
  r_equivariance_under_sl2z : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (extend_action γ v) = ε • (coord_is_special ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂

theorem existence_of_independent_frame (prove_group_action_analyticity : group_action_analytic_cocycle) (group_action_hyp : fderiv_denominator_identity) {g : ℕ} {m : Type} [Fintype m] {U : proper_analytic_action_data g m} {f : finset_inr_univ g → m}
    {𝓜 : Subalgebra ℂ (upper_triangle_function g → ℂ)} (hM : analytic_subalgebra_conditions U f 𝓜) (W : upper_triangle_function g → triplet_structure g) (ι : upper_triangle_function g → ℂ) (n : ℕ) (hn : 0 < n)
    (hW : ∀ i j, (fun v => W v i j) ∈ 𝓜) (hι : ι ∈ 𝓜) (analyticity_hyp_2 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (extend_action γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (extend_action γ v) * (den γ.1 (sym v)).det ^ n = ι v) :
    ∃ X G, equivariant_frame_structure U 𝓜 X G ∧ ∀ v1 ∈ U.Ω, (W v1).det ≠ 0 → ι v1 ≠ 0 →
      LinearIndependent ℂ (fun p => X p v1) ∧ (G v1).det ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : upper_triangle_function g → triplet_structure g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : matrix_meromorphic_entries 𝓜 W' := (matrix_meromorphic_entries.val_adjugate hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (matrix_meromorphic_entries.det hW) n))
  have h_w_prime_times_w : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : triplet_structure g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : upper_triangle_function g → upper_triangle_function g →ₗ[ℂ] upper_triangle_function g := fun v =>
    extract_linear_map ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ antisym_to_sym_linear
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    sym_is_symm_inv (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, sym_matrix_is_symmetric, transpose_transpose, Matrix.mul_assoc])
  let X : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.transpose_2.mul (matrix_meromorphic_entries.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : matrix_meromorphic_entries 𝓜 (sym (g := g)) := fun i j => by
    simp only [sym_apply_via_unordered_pair]
    exact (hM.co _).1
  let matrix_transform_vanishing : upper_triangle_function g → Matrix (topologically_generates g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have h_meromorphic_entries : matrix_meromorphic_entries 𝓜 matrix_transform_vanishing := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (extend_action γ) v (X p v) = X p (extend_action γ v) := by
    intro γ hγ v boolean_component_weight p
    obtain ⟨ε, hε, hl⟩ := analyticity_hyp_2 γ hγ
    obtain ⟨h1, h2⟩ := hl v boolean_component_weight
    have hj := U.unit_sum_preservation_hypothesis_r3 γ hγ v boolean_component_weight
    set j := den γ.1 (sym v) with h_j_def
    have h3 : W' (extend_action γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (extend_action γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (extend_action γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (extend_action γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := group_action_hyp g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact sym_injective_analytic_parametrization (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  refine ⟨X, fun v => fromCols (of fun i a => matrix_fderiv ℂ matrix_transform_vanishing v (X ⟨(a, a), le_rfl⟩ v) i a) (matrix_transform_vanishing v), ⟨hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl⟩, fun v1 hv1 hd h_analyticity_param => ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (h_meromorphic_entries i a), h_meromorphic_entries i a]
  · obtain ⟨ε, hε, hl⟩ := analyticity_hyp_2 γ hγ
    have h1 : ∀ v ∈ U.Ω, matrix_transform_vanishing (extend_action γ v) = (ε • coord_is_special ℂ γ) * matrix_transform_vanishing v := fun v boolean_component_weight => by
      have h2 : ∀ y, matrix_transform_vanishing y = fromRows (sym y) (1 : triplet_structure g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v boolean_component_weight).1, Matrix.smul_mul, ← Matrix.mul_assoc (coord_is_special ℂ γ),
        ((prove_group_action_analyticity g v).2 γ (U.unit_sum_preservation_hypothesis_r3 γ hγ v boolean_component_weight)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : matrix_analytic_on ℂ matrix_transform_vanishing U.Ω := fun i j => hM.analytic _ (h_meromorphic_entries i j)
    refine ⟨ε, hε, fun v boolean_component_weight => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v boolean_component_weight]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v boolean_component_weight, cocycle_matrix_jacobian_relation prove_group_action_analyticity han han hγ _ h1 boolean_component_weight]
    rfl
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero h_analyticity_param (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (h_w_prime_times_w v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  constructor
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (finset_inr_univ g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact sym_injective_analytic_parametrization (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => matrix_fderiv ℂ matrix_transform_vanishing v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (matrix_transform_vanishing v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => matrix_fderiv ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show matrix_fderiv ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [frechet_derivative_matrix_product (f := sym) (sym_entry_analytic analyticAt_id) (fun i j => hM.analytic _ (hW i j) v1 hv1)]
        have h1 := fderiv_sym_eq_sym_fderiv (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show matrix_fderiv ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, sym_of_single_diagonal, Matrix.mul_assoc,
          h_w_prime_times_w, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    beta_reduce
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem invariant_existence_hypotheses_instance : invariant_existence_hypotheses := by
  intro prove_group_action_analyticity group_action_hyp n0 g m _ U f 𝓜 hM W₀ ι n hn h_min_model hι analyticity_hyp_2
  obtain ⟨X, G, hF, existence_special_eigenvector⟩ := existence_of_independent_frame prove_group_action_analyticity group_action_hyp hM W₀ ι n hn h_min_model hι analyticity_hyp_2
  let x : upper_triangle_function g → finset_inr_univ g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v boolean_component_weight z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.analytic _ (hM.co p).2 v boolean_component_weight :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : upper_triangle_function g → Matrix (finset_inr_univ g) (finset_inr_univ g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : upper_triangle_function g → matrix_over g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : finset_inr_univ g → upper_triangle_function g → matrix_over g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * matrix_fderiv ℂ G v (X p v)
  have hG : matrix_meromorphic_entries 𝓜 G := hF.field_structure_def
  have h_stabilizer_15 : matrix_meromorphic_entries 𝓜 Ξ := fun p k => hM.field (hF.scalar_multiple_in_eigenspace p) (hM.co k).2
  have hN : matrix_meromorphic_entries 𝓜 N := (hG.transpose_2.mul (matrix_meromorphic_entries.const _)).mul hG
  have hY : ∀ p, matrix_meromorphic_entries 𝓜 (Y p) := fun p =>
    (hG.transpose_2.mul (matrix_meromorphic_entries.const _)).mul fun i j => hM.field (hF.scalar_multiple_in_eigenspace p) (hG i j)
  have han : matrix_analytic_on ℂ G U.Ω := fun i j => hM.analytic _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (extend_action γ v) = Ξ v ∧ N (extend_action γ v) = N v ∧ ∀ p, Y p (extend_action γ v) = Y p v := by
    intro γ hγ v boolean_component_weight
    obtain ⟨ε, hε, hl⟩ := hF.r_equivariance_under_sl2z γ hγ
    have h1 : ∀ A B : matrix_over g ℂ, (ε • (coord_is_special ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (coord_is_special ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← gamma_preserves_j_form ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v boolean_component_weight, h1], fun p => ?_⟩
    · ext p k
      have hk : matrix_analytic_on ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.analytic _ (hM.co k).2
      have := cocycle_matrix_jacobian_relation prove_group_action_analyticity hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.u_range_countable γ hγ y hy).2]) boolean_component_weight (X p v)
      rw [Matrix.one_mul, hF.equivariant_frame γ hγ v boolean_component_weight] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.equivariant_frame γ hγ v boolean_component_weight, cocycle_matrix_jacobian_relation prove_group_action_analyticity han han hγ (ε • coord_is_special ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) boolean_component_weight, hl v boolean_component_weight, Matrix.smul_mul (a := ε) (coord_is_special ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : finset_inr_univ g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v boolean_component_weight t => by
    funext k
    rw [hx v boolean_component_weight]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (upper_triangle_function g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have h_is_open_w : IsOpen W := isOpen_iff_mem_nhds.2 fun v boolean_component_weight =>
    Filter.Eventually.and (U.isOpen.mem_nhds boolean_component_weight.1)
      (((hM.analytic _ h_stabilizer_15.det v boolean_component_weight.1).continuousAt.eventually_ne boolean_component_weight.2.1).and
        ((hM.analytic _ hG.det v boolean_component_weight.1).continuousAt.eventually_ne boolean_component_weight.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v boolean_component_weight y => by
    rw [hL v boolean_component_weight.1, vecMul_vecMul, nonsing_inv_mul _ boolean_component_weight.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v boolean_component_weight =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v boolean_component_weight y⟩
  have h_det_nonzero : ∀ v ∈ W, (N v).det ≠ 0 := fun v boolean_component_weight => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero boolean_component_weight.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) boolean_component_weight.2.2
  obtain ⟨-, every_mv_polynomial_is_bounded, mv_poly_bounded, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (upper_triangle_function g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ algebraic_dependence_symmetric_matrix_foundation W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (mv_poly_bounded _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (mv_poly_bounded _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show algebraic_dependence_symmetric_matrix_foundation W x fun _ => c
        simpa using every_mv_polynomial_is_bounded (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : upper_triangle_function g → Matrix n n ℂ}, matrix_meromorphic_entries 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (extend_action γ v) = F v) → matrix_meromorphic_entries 𝓐 F := fun h h' i j =>
    ⟨(hM.analytic _ (h i j)).mono fun _ boolean_component_weight => boolean_component_weight.1,
      (hM.alg _ (h i j) fun γ hγ v boolean_component_weight => by simp only [h' γ hγ v boolean_component_weight]).mono fun _ boolean_component_weight => boolean_component_weight.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v boolean_component_weight => (h.1 v boolean_component_weight).inv (h0 v boolean_component_weight), hiv φ h.2 h0⟩
  have h_inv_first := hA h_stabilizer_15 fun γ hγ v boolean_component_weight => (hinv γ hγ v boolean_component_weight).1
  have inverse_matrix_is_positive := hA hN fun γ hγ v boolean_component_weight => (hinv γ hγ v boolean_component_weight).2.1
  have hB : ∀ k, matrix_meromorphic_entries 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact finset_sum_meromorphic _ fun p => ((inverse_matrix_is_positive.action_preserves_membership (hI _ inverse_matrix_is_positive.det h_det_nonzero)).mul
      (hA (hY p) fun γ hγ v boolean_component_weight => (hinv γ hγ v boolean_component_weight).2.2 p)).smul
        (h_inv_first.action_preserves_membership (hI _ h_inv_first.det fun v boolean_component_weight => boolean_component_weight.2.1) k p) i j
  have h_mem_w_iff : ∀ v, v ∈ W ↔ v ∈ U.Ω ∧ (Ξ v).det * (N v).det ≠ 0 := fun v =>
    ⟨fun boolean_component_weight => ⟨boolean_component_weight.1, mul_ne_zero boolean_component_weight.2.1 (h_det_nonzero v boolean_component_weight)⟩, fun boolean_component_weight => ⟨boolean_component_weight.1, left_ne_zero_of_mul boolean_component_weight.2, fun h0 =>
      boolean_component_weight.2 (by simp only [N, det_mul, h0, mul_zero])⟩⟩
  refine ⟨fun v => (Ξ v).det * (N v).det, 𝓜.mul_mem h_stabilizer_15.det hN.det,
    fun γ hγ v boolean_component_weight => by simp only [(hinv γ hγ v boolean_component_weight).1, (hinv γ hγ v boolean_component_weight).2.1],
    fun v1 hv1 hd h_analyticity_param hch => ((h_mem_w_iff v1).1 ⟨hv1, fun h0 => ?_, (existence_special_eigenvector v1 hv1 hd h_analyticity_param).2⟩).2, fun v1 hv1 hδ => ?_⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 (existence_special_eigenvector v1 hv1 hd h_analyticity_param).1 t (hch h1)))
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v boolean_component_weight => ?_, hF.flag, h_is_open_w,
    (h_mem_w_iff v1).2 ⟨hv1, hδ⟩, fun _ boolean_component_weight => boolean_component_weight.1, hinj, analyticOnNhd_const,
    fun v boolean_component_weight => ⟨one_ne_zero, boolean_component_weight.2.2⟩, fun k i j => (hB k i j).1, fun v boolean_component_weight w => ?_,
    fun j => (hM.etale_nonvanishing_coefficient j).mono fun _ boolean_component_weight => boolean_component_weight.1, fun k i j => (hB k i j).2⟩, rfl, rfl, Set.ext h_mem_w_iff, hG,
    fun γ hγ => ⟨fun v boolean_component_weight k => by
      simp only [(hinv γ hγ v boolean_component_weight.1).1, (hinv γ hγ v boolean_component_weight.1).2.1, (hinv γ hγ v boolean_component_weight.1).2.2], hF.r_equivariance_under_sl2z γ hγ⟩⟩
  · obtain ⟨ε, hε, hl⟩ := hF.r_equivariance_under_sl2z γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v boolean_component_weight⟩
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (h_det_nonzero v boolean_component_weight).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = matrix_fderiv ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v boolean_component_weight (hsur v boolean_component_weight (fderiv ℂ x v w)), fderiv_linear_in_direction]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v boolean_component_weight.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]


theorem main_theorem_implication_chain_group_action_analytic_solution : hypothesis_chain_for_ideal_covering := by
  intro finite_algebraic_independence_extraction_symmetric_matrix_founda common_multiple_exists c1 connected_component main_implies_analytic f1 l_fixes_vector_c bracket_mul_vec_commute_phi g m _ U P hP one_point_weighted_sum_probabilistic_independence_bounds
  set Z := MvPolynomial.zeroLocus ℂ P with z_def_3
  have h_homogeneous_in_set : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have kernel_nonzero : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_homogeneous_in_set
    exact hP.ne_top h_homogeneous_in_set.symm
  obtain ⟨s, hind, halg⟩ := (finite_algebraic_independence_extraction_symmetric_matrix_founda _ m Z id).1 kernel_nonzero
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have aeval_injective : algebraically_independent_symmetric_matrix_foundation Z fun z => z ∘ i := hind.zmod_linear_equiv_from_u e.injective
  have h_algebraic_independence : ∀ j, algebraic_dependence_symmetric_matrix_foundation Z (fun z => z ∘ i) fun z => z j := fun j =>
    algebraic_dependence_symmetric_matrix_foundation.reindex_pullback_property e.symm.injective (by simpa [i] using halg j)
  choose R hR r_nonneg using h_algebraic_independence
  obtain ⟨Q, hQ⟩ := common_multiple_exists (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => eval_mod_p A (z ∘ i) (z j)) hc
    have h2 := r_nonneg j z hz
    simp only [eval_mod_p, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ aeval_injective heq
  rw [h_homogeneous_in_set] at hdom
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [z_def_3, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨w_is_grade_zero, σ, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := l_fixes_vector_c g m _ U Q Z i nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation one_point_weighted_sum_probabilistic_independence_bounds heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and homogeneous_form_eval_diophantine_approximation_main_2.eventually_nhds)
  have h_approx_cond_3 : ∀ w ∈ ball w_is_grade_zero r, (w, σ w) ∈ analytic_solution_set U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := w_is_grade_zero) hr
  obtain ⟨Γ, hΓ, hcov⟩ := connected_component g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (w_is_grade_zero, σ w_is_grade_zero) (h_approx_cond_3 _ h0)
  have hgr : ∀ᶠ w in 𝓝 w_is_grade_zero, (w, σ w) ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball w_is_grade_zero r) := (convex_ball w_is_grade_zero r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (w_is_grade_zero, σ w_is_grade_zero)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_3 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have sym_implies : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_approx_cond_3 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero), ∀ j,
      AnalyticAt ℂ (fun q : full_point g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : full_point g (Fin s.card) Empty => q.2.1) (U.analytic _ (sym_implies p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨sym_implies p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨w_is_grade_zero, σ, hσ.continuousAt, (hgr.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨w_is_grade_zero, σ, hσ.continuousAt, (hgr.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q, _, Γ, hΓ, hcov, hconn, fun p hp => ⟨by
      obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
      exact h2 ▸ h3.self_of_nhds, (hS p hp).2⟩,
    bracket_mul_vec_commute_phi g m U _ P i Q.h _ Γ hP aeval_injective (fun j => ⟨R j, hR j, r_nonneg j⟩) hΓ hcov hconn.nonempty hS⟩


end theta_series_lie_algebra.good_uniformization_hypotheses
