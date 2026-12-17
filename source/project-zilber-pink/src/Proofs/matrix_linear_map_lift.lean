import Mathlib
import Proofs.period_matrix_transforms

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def map_matrix_entries (f : ℝ →ₗ[ℚ] ℚ) : matrix_over g ℝ →ₗ[ℚ] matrix_over g ℚ := f.mapMatrix

private lemma separating_linear_functionals {x : ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f x = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff ℚ x).1 h

private lemma exists_nonzero_linear_map_matrix_quadratic_form_bounds : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 ≠ 0 := by
    by_contra h
    exact one_ne_zero (separating_linear_functionals fun f => by_contra fun hf => h ⟨f, hf⟩)
  exact ⟨(f 1)⁻¹ • f, by simp [hf]⟩

private lemma map_matrix_scalar_mul (f : ℝ →ₗ[ℚ] ℚ) (c : ℝ) (A : matrix_over g ℚ) :
    map_matrix_entries f (c • toR A) = f c • A := by
  ext i j
  have : c * (A i j : ℝ) = A i j • c := by rw [Rat.smul_def, mul_comm]
  simp [map_matrix_entries, toR, this, mul_comm]

private lemma map_matrix_preserves_span {U : Submodule ℚ (matrix_over g ℚ)} {Y : matrix_over g ℝ}
    (hY : Y ∈ real_span_of_rational_set (U : Set (matrix_over g ℚ))) (f : ℝ →ₗ[ℚ] ℚ) : map_matrix_entries f Y ∈ U := by
  suffices ∀ c : ℝ, map_matrix_entries f (c • Y) ∈ U by simpa using this 1
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro c
    show map_matrix_entries f (c • toR A) ∈ U
    rw [map_matrix_scalar_mul]
    exact U.smul_mem _ hA
  | zero => intro c; simp
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact U.add_mem (hx c) (hy c)
  | smul a x _ hx => intro c; rw [smul_smul]; exact hx _

private lemma mem_span_iff_all_maps_in_submodule {U : Submodule ℚ (matrix_over g ℚ)} {Y : matrix_over g ℝ}
    (h : ∀ f : ℝ →ₗ[ℚ] ℚ, map_matrix_entries f Y ∈ U) : Y ∈ real_span_of_rational_set (U : Set (matrix_over g ℚ)) := by
  classical
  set b := Module.Basis.ofVectorSpace ℚ ℝ
  let S : Finset _ := Finset.univ.biUnion fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
    (b.repr (Y p.1 p.2)).support
  have hY : Y = ∑ i ∈ S, b i • toR (map_matrix_entries (b.coord i) Y) := by
    ext k l
    have hsub : (b.repr (Y k l)).support ⊆ S :=
      Finset.subset_biUnion_of_mem (fun p : (Fin g ⊕ Fin g) × (Fin g ⊕ Fin g) =>
        (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (k, l))
    have key := b.linearCombination_repr (Y k l)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _
      (fun i _ => zero_smul ℚ (b i))] at key
    rw [Matrix.sum_apply]
    conv_lhs => rw [← key]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_matrix_entries, toR, Rat.smul_def, mul_comm]
  rw [hY]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

private lemma trace_commutes_with_map_matrix (f : ℝ →ₗ[ℚ] ℚ) (B : matrix_over g ℚ) (Y : matrix_over g ℝ) :
    f (toR B * Y).trace = (B * map_matrix_entries f Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (toR B i j) * Y j i = B i j • Y j i by simp [toR, Rat.smul_def], map_smul]
  simp [map_matrix_entries, smul_eq_mul]

private lemma linear_indep_preserved_under_toR {k : ℕ} {v : Fin k → matrix_over g ℚ} (boolean_component_weight : LinearIndependent ℚ v) :
    LinearIndependent ℝ (toR ∘ v) := by
  rw [Fintype.linearIndependent_iff] at boolean_component_weight ⊢
  intro c hc i
  apply separating_linear_functionals
  intro f
  have h := congrArg (map_matrix_entries f) hc
  simp only [Function.comp_apply, map_sum, map_zero, map_matrix_scalar_mul] at h
  exact boolean_component_weight (fun j => f (c j)) h i

private lemma span_toR_commutes (s : Set (matrix_over g ℚ)) :
    real_span_of_rational_set (Submodule.span ℚ s : Set (matrix_over g ℚ)) = Submodule.span ℝ (toR '' s) := by
  apply le_antisymm
  · unfold real_span_of_rational_set
    apply Submodule.span_le.mpr
    rintro _ ⟨A, hA, rfl⟩
    show A.map (Rat.cast : ℚ → ℝ) ∈ Submodule.span ℝ (toR '' s)
    induction hA using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      have h0 : (0 : matrix_over g ℚ).map (Rat.cast : ℚ → ℝ) = 0 := by ext i j; simp
      rw [h0]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have hxy : (x + y).map (Rat.cast : ℚ → ℝ) =
          x.map (Rat.cast : ℚ → ℝ) + y.map (Rat.cast : ℚ → ℝ) := by ext i j; simp
      rw [hxy]; exact add_mem hx hy
    | smul q x _ hx =>
      have hq : (q • x).map (Rat.cast : ℚ → ℝ) = (q : ℝ) • x.map (Rat.cast : ℚ → ℝ) := by
        ext i j; simp
      rw [hq]; exact Submodule.smul_mem _ _ hx
  · unfold real_span_of_rational_set
    exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

private lemma finrank_scalar_extension (U : Submodule ℚ (matrix_over g ℚ)) :
    Module.finrank ℝ (real_span_of_rational_set (U : Set (matrix_over g ℚ))) = Module.finrank ℚ U := by
  let b := Module.finBasis ℚ U
  have h_deformation : Submodule.span ℚ (Set.range (fun i => (b i : matrix_over g ℚ))) = U := by
    have hr : Set.range (fun i => (b i : matrix_over g ℚ)) = U.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [hr, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  conv_lhs => rw [← h_deformation]
  have hli : LinearIndependent ℝ (toR ∘ fun i => (b i : matrix_over g ℚ)) :=
    linear_indep_preserved_under_toR (b.linearIndependent.map' U.subtype U.ker_subtype)
  rw [span_toR_commutes, ← Set.range_comp, finrank_span_eq_card hli]
  simp

private def dual_to_matrix (φ : Module.Dual ℚ (matrix_over g ℚ)) : matrix_over g ℚ :=
  Matrix.of fun i j => φ (Matrix.single j i 1)

private lemma dual_via_trace_pairing (φ : Module.Dual ℚ (matrix_over g ℚ)) (A : matrix_over g ℚ) :
    φ A = (dual_to_matrix φ * A).trace := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply, dual_to_matrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : Matrix.single j i (A j i) = A j i • Matrix.single j i (1 : ℚ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, smul_eq_mul, mul_comm]

private lemma submodule_finite_orthogonal_complement (U : Submodule ℚ (matrix_over g ℚ)) :
    ∃ T : Finset (matrix_over g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0 := by
  classical
  let D := U.dualAnnihilator
  let weighted_j_derivative := Module.finBasis ℚ D
  refine ⟨Finset.univ.image (fun i => dual_to_matrix (weighted_j_derivative i : Module.Dual ℚ (matrix_over g ℚ))), fun A => ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, ← dual_via_trace_pairing]
  constructor
  · intro hA i
    exact (Submodule.mem_dualAnnihilator _).mp (weighted_j_derivative i).2 A hA
  · intro h
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U), Submodule.mem_dualCoannihilator]
    intro φ hφ
    have ring_hom_ext_via_adic_hausdorff : (LinearMap.applyₗ (R := ℚ) A).comp D.subtype = 0 :=
      weighted_j_derivative.ext fun i => by simpa using h i
    simpa using LinearMap.congr_fun ring_hom_ext_via_adic_hausdorff ⟨φ, hφ⟩

private lemma mem_real_span_iff_trace_orthogonality (T : Set (matrix_over g ℚ)) (Y : matrix_over g ℝ) :
    Y ∈ real_span_of_rational_set {A | ∀ B ∈ T, (B * A).trace = 0} ↔ ∀ B ∈ T, (toR B * Y).trace = 0 := by
  let W : Submodule ℚ (matrix_over g ℚ) :=
    { carrier := {A | ∀ B ∈ T, (B * A).trace = 0}
      add_mem' := fun ha hb B hB => by rw [mul_add, trace_add, ha B hB, hb B hB, add_zero]
      zero_mem' := fun B _ => by simp
      smul_mem' := fun c A ha B hB => by rw [mul_smul_comm, trace_smul, ha B hB, smul_zero] }
  change Y ∈ real_span_of_rational_set (W : Set (matrix_over g ℚ)) ↔ _
  constructor
  · intro hY B hB
    exact separating_linear_functionals fun f => by rw [trace_commutes_with_map_matrix]; exact map_matrix_preserves_span hY f B hB
  · intro h
    exact mem_span_iff_all_maps_in_submodule fun f B hB => by rw [← trace_commutes_with_map_matrix, h B hB, map_zero]

private lemma toC_maps_real_span_to_complex_span (𝔩 : Lie g) {Y : matrix_over g ℝ} (hY : Y ∈ real_span_lie 𝔩) : toC Y ∈ cons_bit 𝔩 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact Submodule.subset_span ⟨A, hA, rfl⟩
  | zero => simp [toC]
  | add x y _ _ hx hy =>
    have : toC (x + y) = toC x + toC y := by ext; simp [toC]
    rw [this]; exact add_mem hx hy
  | smul a x _ hx =>
    have : toC (a • x) = (a : ℂ) • toC x := by ext; simp [toC]
    rw [this]; exact Submodule.smul_mem _ _ hx

private lemma scalar_mul_complex_span_real_imag_parts (𝔩 : Lie g) {W : matrix_over g ℂ} (hW : W ∈ cons_bit 𝔩) (c : ℂ) :
    (c • W).map re ∈ real_span_lie 𝔩 ∧ (c • W).map im ∈ real_span_lie 𝔩 := by
  induction hW using Submodule.span_induction generalizing c with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hR : toR A ∈ real_span_lie 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have h1 : (c • toC (toR A)).map re = c.re • toR A := by ext; simp [toC, toR]
    have h2 : (c • toC (toR A)).map im = c.im • toR A := by ext; simp [toC, toR]
    rw [h1, h2]
    exact ⟨Submodule.smul_mem _ _ hR, Submodule.smul_mem _ _ hR⟩
  | zero =>
    have h : ((c • (0 : matrix_over g ℂ)).map re) = 0 ∧ (c • (0 : matrix_over g ℂ)).map im = 0 := by
      constructor <;> ext <;> simp
    rw [h.1, h.2]; exact ⟨zero_mem _, zero_mem _⟩
  | add x y _ _ hx hy =>
    have h1 : (c • (x + y)).map re = (c • x).map re + (c • y).map re := by ext; simp
    have h2 : (c • (x + y)).map im = (c • x).map im + (c • y).map im := by ext; simp
    rw [h1, h2]
    exact ⟨add_mem (hx c).1 (hy c).1, add_mem (hx c).2 (hy c).2⟩
  | smul a x _ hx =>
    rw [smul_smul]; exact hx (c * a)

private lemma complex_linear_comb_in_complex_span_iff (𝔩 : Lie g) (Y Z : matrix_over g ℝ) :
    toC Y + I • toC Z ∈ cons_bit 𝔩 ↔ Y ∈ real_span_lie 𝔩 ∧ Z ∈ real_span_lie 𝔩 := by
  constructor
  · intro h
    have h1 : ((1 : ℂ) • (toC Y + I • toC Z)).map re = Y := by ext; simp [toC]
    have h2 : ((1 : ℂ) • (toC Y + I • toC Z)).map im = Z := by ext; simp [toC]
    have := scalar_mul_complex_span_real_imag_parts 𝔩 h 1
    rw [h1, h2] at this
    exact this
  · rintro ⟨hY, one_point_weighted_sum_probabilistic_independence_bounds⟩
    exact add_mem (toC_maps_real_span_to_complex_span 𝔩 hY) (Submodule.smul_mem _ _ (toC_maps_real_span_to_complex_span 𝔩 one_point_weighted_sum_probabilistic_independence_bounds))

private lemma toR_mem_real_span_iff_mem_lie (𝔩 : Lie g) (A : matrix_over g ℚ) : toR A ∈ real_span_lie 𝔩 ↔ A ∈ 𝔩 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨A, h, rfl⟩⟩
  obtain ⟨f, hf⟩ := exists_nonzero_linear_map_matrix_quadratic_form_bounds
  have := map_matrix_preserves_span (U := 𝔩.toSubmodule) h f
  rwa [← one_smul ℝ (toR A), map_matrix_scalar_mul, hf, one_smul] at this

private lemma real_span_closed_under_commutator (𝔩 : Lie g) {Y Z : matrix_over g ℝ} (hY : Y ∈ real_span_lie 𝔩) (one_point_weighted_sum_probabilistic_independence_bounds : Z ∈ real_span_lie 𝔩) :
    Y * Z - Z * Y ∈ real_span_lie 𝔩 := by
  have gen : ∀ A ∈ 𝔩, ∀ W ∈ real_span_lie 𝔩, toR A * W - W * toR A ∈ real_span_lie 𝔩 := by
    intro A hA W hW
    induction hW using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      have hAB : toR A * toR B - toR B * toR A = toR ⁅A, B⁆ := by
        change (Rat.castHom ℝ).mapMatrix A * (Rat.castHom ℝ).mapMatrix B -
          (Rat.castHom ℝ).mapMatrix B * (Rat.castHom ℝ).mapMatrix A = (Rat.castHom ℝ).mapMatrix ⁅A, B⁆
        rw [Ring.lie_def, map_sub, map_mul, map_mul]
      show toR A * toR B - toR B * toR A ∈ real_span_lie 𝔩
      rw [hAB]
      exact Submodule.subset_span ⟨_, 𝔩.lie_mem hA hB, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul a x _ hx =>
      convert Submodule.smul_mem _ a hx using 1
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact gen A hA Z one_point_weighted_sum_probabilistic_independence_bounds
  | zero => simp
  | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma real_span_subset_closure_of_rational_span (𝔩 : Lie g) :
    (real_span_lie 𝔩 : Set (matrix_over g ℝ)) ⊆ closure (toR '' (𝔩 : Set (matrix_over g ℚ))) := by
  set S := toR '' (𝔩 : Set (matrix_over g ℚ))
  have bound_add_diophantine_approximation_bounds_7 : ∀ x ∈ closure S, ∀ y ∈ closure S, x + y ∈ closure S := by
    intro x hx y hy
    refine map_mem_closure₂ continuous_add hx hy ?_
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A + B, add_mem hA hB, by ext; simp [toR]⟩
  have log_height_rational_bound : ∀ (q : ℚ), ∀ x ∈ closure S, (q : ℝ) • x ∈ closure S := by
    intro q x hx
    refine map_mem_closure (continuous_const_smul (q : ℝ)) hx ?_
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨q • A, Submodule.smul_mem _ _ hA, by ext; simp [toR]⟩
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℝ), ∀ x ∈ closure S, c • x ∈ closure S := by
    intro c x hx
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed {c : ℝ | c • x ∈ closure S} :=
      isClosed_closure.preimage (continuous_id.smul continuous_const)
    have hsub : closure (Set.range ((↑) : ℚ → ℝ)) ⊆ {c : ℝ | c • x ∈ closure S} :=
      closure_minimal (by rintro _ ⟨q, rfl⟩; exact log_height_rational_bound q x hx) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
    rw [Rat.denseRange_cast.closure_range] at hsub
    exact hsub (Set.mem_univ c)
  let M : Submodule ℝ (matrix_over g ℝ) :=
    { carrier := closure S
      add_mem' := fun hx hy => bound_add_diophantine_approximation_bounds_7 _ hx _ hy
      zero_mem' := subset_closure ⟨0, zero_mem _, by ext; simp [toR]⟩
      smul_mem' := fun c x hx => aeval_scaling_homogeneous_norm_and_integral_dependence c x hx }
  have hle : real_span_lie 𝔩 ≤ M := Submodule.span_le.mpr (fun _ ⟨A, hA, hx⟩ => subset_closure ⟨A, hA, hx⟩)
  exact hle

theorem real_lie_algebra_axiom_main : pade_approximation_main := by
  intro g
  refine ⟨fun U => ⟨finrank_scalar_extension U, submodule_finite_orthogonal_complement U⟩, mem_real_span_iff_trace_orthogonality,
    fun 𝔩 => ⟨complex_linear_comb_in_complex_span_iff 𝔩, toR_mem_real_span_iff_mem_lie 𝔩, fun Y hY Z one_point_weighted_sum_probabilistic_independence_bounds => real_span_closed_under_commutator 𝔩 hY one_point_weighted_sum_probabilistic_independence_bounds,
      Submodule.le_topologicalClosure _, real_span_subset_closure_of_rational_span 𝔩⟩⟩

end matrix_quadratic_form_bounds
