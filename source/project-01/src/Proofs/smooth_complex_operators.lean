import Proofs.manifold_chart_structure

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.indexed_product_type
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : clifford_module_structure n V} {Z : compact_riemannian_manifold_data n}
  {A A' : Set (E n)} {χ : E n → ℝ} {α β : E n → V →L[ℂ] V} {f f' : E n → V} {c : refined_local_solution_data n Z.M} {F F₁ F₂ : (E n → V) → E n → V}

abbrev rho_mul_inv_eq_one (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => χ y • 1
def half_rank (G : clifford_module_structure n V) (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => G.e (fderiv ℝ (fun z => (χ z : ℂ)) y)
def linear_constraints (F : (E n → V) → E n → V) : Prop := ∀ A f, compact_support_smooth A f → (∃ A', compact_support_smooth A' (F f)) ∧
  ∀ A' f' (a : ℂ), compact_support_smooth A' f' → F (a • f + f') = a • F f + F f'

theorem fderiv_satisfies {M : ℝ} (h : bounded_linear_operator F M) : linear_constraints F := fun A f hf => ⟨(h A f hf).1, (h A f hf).2.2⟩
theorem scalar_map_preserves_predicate (h : compact_support_smooth A χ) : compact_support_smooth A (rho_mul_inv_eq_one V χ) :=
  ⟨h.1, h.2.1.smul contDiff_const, fun y hy => by simp only [rho_mul_inv_eq_one, h.2.2 y hy, zero_smul]⟩
theorem cast_to_complex (h : compact_support_smooth A χ) : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp h.2.1
theorem derivative_composed_preserves_predicate (h : compact_support_smooth A χ) : compact_support_smooth A (half_rank G χ) := by
  refine ⟨h.1, (G.e.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.1 (cast_to_complex h)).2, fun y hy => ?_⟩
  have : (fun z => (χ z : ℂ)) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (h.1.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by simp [h.2.2 z hz]
  simp only [half_rank, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
theorem contDiff_composition (h : ContDiff ℝ ∞ α) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => α y (f y) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h).clm_apply hf
theorem predicate_composition_complex_linear_operator_smoothness (h : compact_support_smooth A α) (hf : ContDiff ℝ ∞ f) : compact_support_smooth A fun y => α y (f y) :=
  ⟨h.1, contDiff_composition h.2.1 hf, fun y hy => by simp only [h.2.2 y hy, ContinuousLinearMap.zero_apply]⟩
theorem contDiff_mul_x (h : ContDiff ℝ ∞ α) (h' : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun y => α y * β y :=
  (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).contDiff.comp h).clm_apply h'
theorem predicate_mul_smooth (h : compact_support_smooth A α) (h' : ContDiff ℝ ∞ β) : (compact_support_smooth A fun y => α y * β y) ∧ compact_support_smooth A fun y => β y * α y :=
  ⟨⟨h.1, contDiff_mul_x h.2.1 h', fun y hy => by simp only [h.2.2 y hy, zero_mul]⟩,
    h.1, contDiff_mul_x h' h.2.1, fun y hy => by simp only [h.2.2 y hy, mul_zero]⟩
theorem predicate_sub_complex_linear_operator_smoothness (h : compact_support_smooth A f) (h' : compact_support_smooth A' f') : compact_support_smooth (A ∪ A') fun y => f y - f' y :=
  ⟨h.1.union h'.1, h.2.1.sub h'.2.1, fun y hy => by
    simp only [h.2.2 y fun q => hy (Or.inl q), h'.2.2 y fun q => hy (Or.inr q), sub_zero]⟩
theorem local_invariant_linearity (h : compact_support_smooth A f) (h' : compact_support_smooth A' f') (a : ℂ) : G.vec_val_eq_is_prop (a • f + f') = a • G.vec_val_eq_is_prop f + G.vec_val_eq_is_prop f' := by
  funext y
  have e : fderiv ℝ (a • f + f') y = a • fderiv ℝ f y + fderiv ℝ f' y :=
    (((h.2.1.differentiable (by simp) y).hasFDerivAt.const_smul a).add (h'.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
  have hz : ∀ j, primrec_list_int_get j (a • f + f') y = a • primrec_list_int_get j f y + primrec_list_int_get j f' y := fun j => by
    simp only [primrec_list_int_get, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  have hb : ∀ j, power_basis_from_adjoin j (a • f + f') y = a • power_basis_from_adjoin j f y + power_basis_from_adjoin j f' y := fun j => by
    simp only [power_basis_from_adjoin, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  simp only [clifford_module_structure.vec_val_eq_is_prop, clifford_module_structure.a_evaluation, clifford_module_structure.b_evaluation, hz, hb, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Pi.add_apply, Pi.smul_apply, smul_add]
  abel
theorem ext_additivity (f f' : E n → V) : G.ext c (fun y => f y + f' y) = G.ext c f + G.ext c f' := by
  funext x
  by_cases h : x ∈ c.source
  · simp only [clifford_module_structure.ext, Pi.add_apply, Set.indicator_of_mem h, map_add]
  · simp only [clifford_module_structure.ext, Pi.add_apply, Set.indicator_of_notMem h, add_zero]
theorem integral_additivity_in_F {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ (fun z => β z (G.rep u c z)) + F₂ fun z => β z (G.rep u c z)) :
    comp_linear_map_distrib G c α F β u = comp_linear_map_distrib G c α F₁ β u + comp_linear_map_distrib G c α F₂ β u := by
  unfold comp_linear_map_distrib
  rw [h, ← ext_additivity]
  simp only [Pi.add_apply, map_add]
theorem integral_congruence_in_F {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ fun z => β z (G.rep u c z)) :
    comp_linear_map_distrib G c α F β u = comp_linear_map_distrib G c α F₁ β u := by
  unfold comp_linear_map_distrib
  rw [h]
theorem sqrt_expression_nr (k : ℕ) : (1 / ((k : ℝ) + 1)) > 0 := by positivity
theorem bound_by_abs_C {a C : ℝ} (h : a ≤ C * sum_type_cardinality_bound f) : a ≤ |C| * sum_type_cardinality_bound f := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

variable [FiniteDimensional ℂ V] (H : extended_hypotheses_spectral_sl2_analytic_3) (K : cone_data_transcendence_cone_existence G Z)
include H

theorem derivative_preserves_admissibility (h : compact_support_smooth A f) : compact_support_smooth A (G.vec_val_eq_is_prop f) := by
  obtain ⟨κ, hκ⟩ := H.valuation_integrality_spectral.1 n
  obtain ⟨C, h5⟩ := H.valuation_integrality_spectral.2 n V G κ hκ
  exact (h5 1 one_pos A f h).2.2.2.2.1
theorem derivative_composition_bounded {C : ℝ} (hF : linear_constraints F) (h : ∀ A f, compact_support_smooth A f → sum_type_cardinality_bound (G.vec_val_eq_is_prop (F f)) ≤ C * sum_type_cardinality_bound f) : bounded_linear_operator (fun f => G.vec_val_eq_is_prop (F f)) |C| := by
  intro A f hf
  obtain ⟨⟨B, hB⟩, e⟩ := hF A f hf
  refine ⟨⟨B, derivative_preserves_admissibility H hB⟩, bound_by_abs_C (h A f hf), fun A' f' a hf' => ?_⟩
  obtain ⟨⟨B', hB'⟩, -⟩ := hF A' f' hf'
  change G.vec_val_eq_is_prop (F (a • f + f')) = a • G.vec_val_eq_is_prop (F f) + G.vec_val_eq_is_prop (F f')
  rw [e A' f' a hf', local_invariant_linearity hB hB']
theorem mollifier_bounded_by_one (G : clifford_module_structure n V) {κ : E n → ℝ} (hκ : mollifier_structure_spectral_sl2_analytic κ) {ε : ℝ} (hε : ε > 0) : bounded_linear_operator (mollified_function_spectral_sl2_analytic κ ε : (E n → V) → E n → V) 1 := by
  obtain ⟨C, h5⟩ := H.valuation_integrality_spectral.2 n V G κ hκ
  intro A f hf
  have := h5 ε hε A f hf
  exact ⟨⟨_, this.1⟩, by rw [one_mul]; exact this.2.2.1, fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').1⟩
theorem derivative_chain_rule_complex_linear_operator_smoothness (h : compact_support_smooth A χ) {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    G.vec_val_eq_is_prop (fun z => rho_mul_inv_eq_one V χ z (f z)) y = rho_mul_inv_eq_one V χ y (G.vec_val_eq_is_prop f y) + half_rank G χ y (f y) :=
  ((H.weighted_finsupp_sum_def n V G f y hf).2.2.2.2.2.2.2.2.2.1 _ (cast_to_complex h).contDiffAt).1
theorem rep_smooth_and_derivative_identity (sum_is_type_fn : smooth_chart_with_positive_determinant c) (s : K.S) {y : E n} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.vec_val_eq_is_prop (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact ((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c sum_is_type_fn y hy
theorem rep_preserves_admissibility (sum_is_type_fn : smooth_chart_with_positive_determinant c) (sub : A ⊆ c.target) (h : compact_support_smooth A β) (s : K.S) : compact_support_smooth A fun z => β z (G.rep (K.ι s) c z) :=
  (H.symmetric_maps_and_von_mangoldt_structure.2 n V A c.target (G.rep (K.ι s) c) h.1 c.open_target sub fun _ hy => (rep_smooth_and_derivative_identity H K sum_is_type_fn s hy).1.contDiffWithinAt).2
    (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) β h
theorem derivative_of_integral_decomposition (sum_is_type_fn : smooth_chart_with_positive_determinant c) (sub : A ⊆ c.target) (h : compact_support_smooth A χ) (hβ : compact_support_smooth A β) (hF : linear_constraints F) {s w : K.S}
    (e : K.ι w = comp_linear_map_distrib G c (rho_mul_inv_eq_one V χ) F β (K.ι s)) :
    K.ι (K.d w) = comp_linear_map_distrib G c (rho_mul_inv_eq_one V χ) (fun f => G.vec_val_eq_is_prop (F f)) β (K.ι s) + comp_linear_map_distrib G c (half_rank G χ) F β (K.ι s) := by
  obtain ⟨⟨B, hB⟩, -⟩ := hF _ _ (rep_preserves_admissibility H K sum_is_type_fn sub hβ s)
  rw [K.d_eq, e]
  unfold comp_linear_map_distrib
  rw [((H.D2 n V G Z).2.2.2 c A _ sum_is_type_fn sub (predicate_composition_complex_linear_operator_smoothness (scalar_map_preserves_predicate h) hB.2.1)).2.2, ← ext_additivity]
  exact congrArg _ (funext fun y => derivative_chain_rule_complex_linear_operator_smoothness H h hB.2.1.contDiffAt)
theorem integral_of_composed_derivative (sum_is_type_fn : smooth_chart_with_positive_determinant c) (sub : A ⊆ c.target) (h : compact_support_smooth A χ) (hF : linear_constraints F) (s : K.S) :
    comp_linear_map_distrib G c α (fun f => F (G.vec_val_eq_is_prop f)) (rho_mul_inv_eq_one V χ) (K.ι s) = comp_linear_map_distrib G c α F (rho_mul_inv_eq_one V χ) (K.ι (K.d s)) + comp_linear_map_distrib G c α F (half_rank G χ) (K.ι s) := by
  have t0 := rep_preserves_admissibility H K sum_is_type_fn sub (scalar_map_preserves_predicate h) s
  have t1 := rep_preserves_admissibility H K sum_is_type_fn sub (scalar_map_preserves_predicate h) (K.d s)
  have t2 := rep_preserves_admissibility H K sum_is_type_fn sub (derivative_composed_preserves_predicate (G := G) h) s
  have e : (G.vec_val_eq_is_prop fun z => rho_mul_inv_eq_one V χ z (G.rep (K.ι s) c z)) =
      (1 : ℂ) • (fun z => rho_mul_inv_eq_one V χ z (G.rep (K.ι (K.d s)) c z)) + fun z => half_rank G χ z (G.rep (K.ι s) c z) := by
    rw [one_smul]
    funext y
    by_cases hy : y ∈ A
    · have r := rep_smooth_and_derivative_identity H K sum_is_type_fn s (sub hy)
      rw [derivative_chain_rule_complex_linear_operator_smoothness H h r.1, ← r.2]
      rfl
    · rw [(derivative_preserves_admissibility H t0).2.2 y hy]
      exact ((congrArg₂ (· + ·) (t1.2.2 y hy) (t2.2.2 y hy)).trans (add_zero 0)).symm
  unfold comp_linear_map_distrib
  rw [← ext_additivity]
  refine congrArg _ (funext fun y => ?_)
  change α y (F (G.vec_val_eq_is_prop fun z => rho_mul_inv_eq_one V χ z (G.rep (K.ι s) c z)) y) = _
  rw [e, (hF _ _ t1).2 _ _ 1 t2, one_smul, Pi.add_apply, map_add]
omit H [FiniteDimensional ℂ V] in
theorem operator_J_as_sum_of_X {m : ℕ} {c : Fin m → refined_local_solution_data n Z.M} {χ : Fin m → E n → ℝ} {κ : E n → ℝ} {J : ℕ → K.S →L[ℂ] K.S} (left_kernel_of_one_minus_eps : operator_J_decomposition K c χ κ J) {k : ℕ}
    {X : Fin m → K.S →L[ℂ] K.S} (e : ∀ l s, K.ι (X l s) = comp_linear_map_distrib G (c l) (rho_mul_inv_eq_one V (χ l)) (mollified_function_spectral_sl2_analytic κ (1 / ((k : ℝ) + 1))) (rho_mul_inv_eq_one V (χ l)) (K.ι s))
    (s : K.S) : J k s = ∑ l, X l s := K.inj (by
  rw [left_kernel_of_one_minus_eps, map_sum]
  exact Finset.sum_congr rfl fun l _ => (e l s).symm)

end ideal_saturation_main_theorems.spectral_sl2_analytic.indexed_product_type
