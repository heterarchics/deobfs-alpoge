import Mathlib
import Proofs.analytic_matrix_cocycle

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

variable {g : ℕ}

private lemma permutation_exists_for_sym_swap (i j : Fin g) : ∃ p : finset_inr_univ g, ∀ w : upper_triangle_function g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma posdef_set_is_open_symmetric_matrix_foundation {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [aeval_homogeneous_scaling_independence_valuation] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma differentiable_block_matrix {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : matrix_analytic_on 𝕜 A s) (hB : matrix_analytic_on 𝕜 B s)
    (hC : matrix_analytic_on 𝕜 C s) (hD : matrix_analytic_on 𝕜 D s) :
    matrix_analytic_on 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma differentiable_negation {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : matrix_analytic_on 𝕜 A s) :
    matrix_analytic_on 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma differentiable_addition {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : matrix_analytic_on 𝕜 A s)
    (hB : matrix_analytic_on 𝕜 B s) : matrix_analytic_on 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma differentiable_constant_matrix {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : matrix_analytic_on 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma sym_map_analytic_on_set (s : Set (upper_triangle_function g)) : matrix_analytic_on ℂ (fun v : upper_triangle_function g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := permutation_exists_for_sym_swap (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma sym_real_and_imag_measurable (s : Set (upper_triangle_function g)) :
    matrix_analytic_on ℝ (fun v : upper_triangle_function g => (sym v).map re) s ∧ matrix_analytic_on ℝ (fun v : upper_triangle_function g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := permutation_exists_for_sym_swap (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma mem_cone_iff_imag_posdef (hJ2 : s_unit_equation_bound) (v : upper_triangle_function g) :
    v ∈ transcendence_flatness_framework g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma conj_action_map_ofReal (γ : multiplicative_submultiplicative g) (b : real_matrix g ℝ) :
    (conjugate_by_gamma_group_action_analytic_solution ℝ γ b).map ofReal = gamma_matrix_over_ring ℂ γ * b.map ofReal * gamma_matrix_over_ring ℂ γ⁻¹ := by
  have homogeneous_submodule_as_span : ∀ δ : multiplicative_submultiplicative g, (gamma_matrix_over_ring ℝ δ).map ofReal = gamma_matrix_over_ring ℂ δ := fun δ => by
    ext i j
    simp [gamma_matrix_over_ring]
  have hm : ∀ M N : real_matrix g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [conjugate_by_gamma_group_action_analytic_solution, hm, homogeneous_submodule_as_span]

private lemma conj_inverse_mul_self (γ : multiplicative_submultiplicative g) : gamma_matrix_over_ring ℂ γ⁻¹ * gamma_matrix_over_ring ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : gamma_matrix_over_ring ℂ γ⁻¹ * gamma_matrix_over_ring ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem main_implication_chain_conclusion_symmetric_matrix_foundation : main_implication_chain_lift_frame_transfer_2 := by
  intro extension_defect hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v ratio_le_sum_cross => ?_⟩⟩
  ·
    have h_set_eq_singleton : transcendence_flatness_framework g = {v : upper_triangle_function g | ((sym v).map im).PosDef} :=
      Set.ext fun v => mem_cone_iff_imag_posdef hJ2 v
    rw [h_set_eq_singleton]
    refine posdef_set_is_open_symmetric_matrix_foundation _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := permutation_exists_for_sym_swap (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := extension_defect ℝ (upper_triangle_function g) (transcendence_flatness_framework g)
    obtain ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ := sym_real_and_imag_measurable (g := g) (transcendence_flatness_framework g)
    have hY : matrix_analytic_on ℝ (fun v : upper_triangle_function g => ((sym v).map im)⁻¹) (transcendence_flatness_framework g) :=
      (hinv _ _ hasFDeriv_im_of_hasDerivAt).2.2 fun v ratio_le_sum_cross => ((mem_cone_iff_imag_posdef hJ2 v).1 ratio_le_sum_cross).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ hasFDeriv_re_of_hasDerivAt hY).1
    have mul_deriv_component := (hmul _ _ _ _ _ hXY hasFDeriv_re_of_hasDerivAt).1
    have hYX := (hmul _ _ _ _ _ hY hasFDeriv_re_of_hasDerivAt).1
    exact differentiable_block_matrix hXY (differentiable_negation (differentiable_addition hasFDeriv_im_of_hasDerivAt mul_deriv_component)) hY (differentiable_negation hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := extension_defect ℂ (upper_triangle_function g) (transcendence_flatness_framework g)
    have hs := sym_map_analytic_on_set (g := g) (transcendence_flatness_framework g)
    have hden : matrix_analytic_on ℂ (fun v : upper_triangle_function g => den γ.1 (sym v)) (transcendence_flatness_framework g) :=
      differentiable_addition (hmul _ _ _ _ _ (differentiable_constant_matrix _) hs).1 (differentiable_constant_matrix _)
    have inv_differentiable : matrix_analytic_on ℂ (fun v : upper_triangle_function g => (den γ.1 (sym v))⁻¹) (transcendence_flatness_framework g) :=
      (hinv _ _ hden).2.2 fun v ratio_le_sum_cross => ((hJ2 g).2.2.2 γ v ratio_le_sum_cross).1
    have hnum : matrix_analytic_on ℂ (fun v : upper_triangle_function g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (transcendence_flatness_framework g) :=
      differentiable_addition (hmul _ _ _ _ _ (differentiable_constant_matrix _) hs).1 (differentiable_constant_matrix _)
    have hact := (hmul _ _ _ _ _ hnum inv_differentiable).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v ratio_le_sum_cross
    have hτ : sym v ∈ symm_implies g := ratio_le_sum_cross
    have hτ' : sym (extend_action γ v) ∈ symm_implies g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨h_mul_eq_r, -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : valuation_ring_structure g)
    set P' := fromRows (sym (extend_action γ v)) (1 : valuation_ring_structure g)
    set d := den γ.1 (sym v)
    have iterated_deriv_eq : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = gamma_matrix_over_ring ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, iterated_deriv_eq, Matrix.mul_one]
    have normalized_cross_term : (conjugate_by_gamma_group_action_analytic_solution ℝ γ (upper_to_real_block v)).map ofReal * P' = I • P' := by
      rw [conj_action_map_ofReal, hP']
      calc gamma_matrix_over_ring ℂ γ * (upper_to_real_block v).map ofReal * gamma_matrix_over_ring ℂ γ⁻¹ * (gamma_matrix_over_ring ℂ γ * P * d⁻¹)
          = gamma_matrix_over_ring ℂ γ * ((complex_structure_I (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [upper_to_real_block, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (gamma_matrix_over_ring ℂ γ⁻¹), conj_inverse_mul_self, Matrix.one_mul]
        _ = I • (gamma_matrix_over_ring ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have h_index_mul : (upper_to_real_block (extend_action γ v)).map ofReal * P' = I • P' := h_mul_eq_r
    rw [Matrix.map_sub, Matrix.sub_mul, normalized_cross_term, h_index_mul, sub_self]
    exact fun a b => ofReal_sub a b

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
