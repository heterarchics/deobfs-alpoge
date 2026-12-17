import Proofs.covering_structure_spectral
import Proofs.ideal_saturation_main_2

noncomputable section

open Matrix Topology derivation_frame_existence Filter MeasureTheory MvPolynomial

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.height_spectrum_bounds

variable {n N r : ℕ}

theorem pair_chartAt (D : smooth_and_lifting_property) (Z : compact_riemannian_manifold_data n) (x : Z.M) : (∀ Ω : Z.M → ℂ, pullback_scalar_scaled Ω (chartAt (E n) x) (chartAt (E n) x x) = Ω x) ∧
    ∀ γ : Z.M → sq_matrix n, pull_map γ (chartAt (E n) x) (chartAt (E n) x x) = γ x := by
  have j : to_matrix (.id ℝ (E n)) = 1 := by
    ext i j
    simp [to_matrix, Pi.single_apply, one_apply]
  simp [pullback_scalar_scaled, pull_map, pull, ((D n Z).2.1 x).1, j]

theorem matrix_content (L : base_hypotheses_spectral_sl2_analytic_3) {Z : compact_riemannian_manifold_data n} {γ : Fin r → Z.M → sq_matrix n} {c : refined_local_solution_data n Z.M} {y : E n} (h : ∀ i, ∃ θ, local_smooth_frame_condition (pull_map (γ i) c) θ y) :
    ContinuousAt (pull_map (fun x => ∑ i, γ i x) c) y := by
  obtain ⟨m, ⟨G⟩⟩ := L.ideal_dimension_formula n
  have : pull_map (fun x => ∑ i, γ i x) c = fun y => ∑ i, pull_map (γ i) c y := by
    ext1 y
    simp [pull_map, pull, Finset.mul_sum, Finset.sum_mul]
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨θ, h⟩ := h i
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 _ θ y h).self_of_nhds.1 j k).continuousAt

theorem shift_deriv {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) (f : hermitian_complex_structure N) :
    ∃ A, HasFDerivAt (𝕜 := ℂ) (fun z => eval (q z) f) A y ∧ ∀ w, A w = ∑ i, eval (q y) (pderiv i f) * fderiv ℂ q y w i := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa using hasFDerivAt_const a y, by simp⟩
  | add f g a b =>
    obtain ⟨A, a, a'⟩ := a
    obtain ⟨B, b, b'⟩ := b
    exact ⟨A + B, by simpa using a.fun_add b, fun w => by simp [a', b', add_mul, Finset.sum_add_distrib]⟩
  | mul_X f i a =>
    obtain ⟨A, a, a'⟩ := a
    refine ⟨_, by simpa only [map_mul, eval_X] using a.fun_mul (hasFDerivAt_pi'.1 h.hasFDerivAt i), fun w => ?_⟩
    simp [a', add_mul, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite (eval (q y)), mul_assoc]

theorem theta_eq_zero_on_span {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) {I : Ideal (hermitian_complex_structure N)} {l : Fin N}
    (e : ∀ᶠ z in 𝓝 y, is_pull_family I (RingHom.id ℂ) (q z) ∧ q z l = 1) (a : Fin n) : primrec_encode_pair_iff q y a ∈ ideal_saturation_main_theorems.base_to_add_hom I (RingHom.id ℂ) (q y) ∧ primrec_encode_pair_iff q y a l = 0 := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨A, b, c⟩ := shift_deriv h f
    have : A = 0 := b.unique ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.1.2 f hf))
    exact (c _).symm.trans (by rw [this]; rfl)
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 h.hasFDerivAt l).unique ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.2))) _

theorem ideal_variety_spans_dim_n_plus_one {a b e : ℕ} {I : Ideal (hermitian_complex_structure N)} {γ} (h : exists_good_kahler_form n a b e I γ) {x : E N} (hx : is_pull_family I (RingHom.id ℂ) x) :
    ∃ T : Submodule ℂ (E N), Module.finrank ℂ T = n + 1 ∧ ∀ w, w ∈ T ↔ w ∈ ideal_saturation_main_theorems.base_to_add_hom I (RingHom.id ℂ) x := by
  obtain ⟨w, c, p, q, -⟩ := h.2 ℂ (RingHom.id ℂ) x hx.1 hx.2
  exact ⟨_, (finrank_span_eq_card p).trans (Fintype.card_fin _), fun w => q ▸ Iff.rfl⟩

theorem int (L : complex_structure_axioms) {Z : compact_riemannian_manifold_data n} {μ : Measure Z.M} (v : Z.admissible_measure μ) {f g : Z.M → ℝ} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (pair_zero_eq_eq : ∀ x, 0 ≤ f x)
    (c : Continuous fun x => g x / (Z.g x).det.re) (h : ∀ x, f x ≤ b * s ^ 2 * g x) :
    ∫ x, f x / (Z.g x).det.re ∂μ ≤ (a + b * |∫ x, g x / (Z.g x).det.re ∂μ|) * s ^ 2 := by
  have := v.1
  have p := fun x => (((L n).2.1 _ (Z.pos x)).1).le
  calc _ ≤ ∫ x, b * s ^ 2 * (g x / (Z.g x).det.re) ∂μ := integral_mono_of_nonneg (.of_forall fun x => div_nonneg (pair_zero_eq_eq x) (p x))
        ((c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        (.of_forall fun x => (div_le_div_of_nonneg_right (h x) (p x)).trans_eq (mul_div_assoc _ _ _))
    _ ≤ b * s ^ 2 * |∫ x, g x / (Z.g x).det.re ∂μ| := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg ha (sq_nonneg s)]

end ideal_saturation_main_theorems.spectral_sl2_analytic.height_spectrum_bounds
