import Proofs.fisher_metric_correction

set_option autoImplicit false
noncomputable section
open Filter Topology
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace matrix_approximation_estimates
variable {n N d : ℕ} {J : Type} {G₀ G : J → hermitian_complex_structure N} {g g' : sq_matrix N} {x : E N}
theorem hermitian_form_nonzero_on_nonzero (h : x ≠ 0) : inner_product_def x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem perm_cond_apply (x : E N) : proj_comp_distrib x = (inner_product_def x x)⁻¹ • vecMulVec x (star x) := Matrix.ext fun i j => by simp [proj_comp_distrib, vecMulVec_apply, div_eq_inv_mul]
theorem H_det_one (h : x ≠ 0) (h' : g *ᵥ x ≠ 0) : (g * proj_comp_distrib x * gᴴ).trace ≠ 0 ∧ (g * proj_comp_distrib x * gᴴ).trace⁻¹ • (g * proj_comp_distrib x * gᴴ) = proj_comp_distrib (g *ᵥ x) := by
  rw [perm_cond_apply x, perm_cond_apply, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_smul, trace_vecMulVec, dotProduct_comm, smul_smul, smul_eq_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (inv_ne_zero (hermitian_form_nonzero_on_nonzero h)), one_mul]
  exact ⟨mul_ne_zero (inv_ne_zero (hermitian_form_nonzero_on_nonzero h)) (hermitian_form_nonzero_on_nonzero h'), rfl⟩
theorem nz (e : ∀ x, g' *ᵥ g *ᵥ x = x) (h : x ≠ 0) : g *ᵥ x ≠ 0 := fun z => h (by rw [← e x, z, mulVec_zero])
theorem map_subst_x {M₀ M : Type} [TopologicalSpace M₀] [TopologicalSpace M] {ε₀ : M₀ → sq_matrix N} {ε : M → sq_matrix N} (h₀ : embedding_onto_variety G₀ ε₀) (h : embedding_onto_variety G ε) (e : ∀ x, g' *ᵥ g *ᵥ x = x)
    (c : ∀ x ∈ span_set G₀, g *ᵥ x ∈ span_set G) : ∃ φ : M₀ → M, Continuous φ ∧ ∀ m, ∀ x ≠ 0, proj_comp_distrib x = ε₀ m → proj_comp_distrib (g *ᵥ x) = ε (φ m) := by
  choose x m p using fun m => h₀.2.le ⟨m, rfl⟩
  choose φ q using fun i => h.2.ge ⟨_, c _ (m i), rfl⟩
  have a := fun i => H_det_one (m i).1 (nz e (m i).1)
  simp only [p, ← q] at a
  have k : Continuous fun i => g * ε₀ i * gᴴ := (continuous_const.matrix_mul h₀.1.continuous).matrix_mul continuous_const
  exact ⟨φ, h.1.continuous_iff.2 (((k.matrix_trace.inv₀ fun i => (a i).1).smul k).congr fun i => (a i).2), fun i y o w => by rw [← (H_det_one o (nz e o)).2, w, (a i).2]⟩
theorem nonvanishing_on_sphere_implies_nonzero {p : E n → E N} {y : E n} (h : nondegenerate_analytic_point p y) : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by simp [z])).1
theorem injective_linear_preserves_rank (e : ∀ x, g' *ᵥ g *ᵥ x = x) {p : E n → E N} {y : E n} (h : nondegenerate_analytic_point p y) : nondegenerate_analytic_point (fun y => g *ᵥ p y) y := by
  let L := LinearMap.toContinuousLinearMap g.mulVecLin
  refine ⟨(L.analyticAt _).comp h.1, fun a w z => h.2 a w (not_not.1 fun o => nz e o ?_)⟩
  rw [show fderiv ℂ (fun y => g *ᵥ p y) y = _ from (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv] at z
  rw [mulVec_add, mulVec_smul]
  exact z
theorem up (t : chart_transition_homogeneous) {Z : compact_riemannian_manifold_data n} {ε : Z.M → sq_matrix N} (h : projection_structure_step_filtration_projection d G Z ε) (c : refined_local_solution_data n Z.M) (p : E n → E N) (x : Z.M) : sieve_parameter_conditions G ε c p x ↔ projection_condition_spectral_sl2_analytic ε c p x :=
  ⟨fun a => ((t n N d J _ G ε c c p p x).1 a).1, fun a => ((h.c_prime_is_valid _).1 (Z.c_prime_is_valid x) x (mem_chart_source _ x)).elim fun p' b =>
    ((t n N d J _ G ε c _ p p' x).2 a ((t n N d J _ G ε _ c p' p x).1 b).1).1 h.form b⟩
end matrix_approximation_estimates
open matrix_approximation_estimates
theorem main_implication_spectral_sl2_analytic_5 : chart_transition_homogeneous → property_equivalence_existence → equivalence_under_linear_transform := fun t cl n N d J G₀ G Z₀ Z ε₀ ε g h₀ h dg c => by
  have e : ∀ x, g⁻¹ *ᵥ g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ dg.isUnit, one_mulVec]
  have e' : ∀ x, g *ᵥ g⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ dg.isUnit, one_mulVec]
  obtain ⟨φ, a, b⟩ := map_subst_x h₀.lines h.lines e fun x => (c x).1
  obtain ⟨ψ, a', b'⟩ := map_subst_x h.lines h₀.lines e' fun x m => (c _).2 ((e' x).symm ▸ m)
  let Φ : Z₀.M ≃ₜ Z.M := ⟨⟨φ, ψ, fun m => (h₀.lines.2.le ⟨m, rfl⟩).elim fun x w => h₀.lines.1.injective (by rw [← b' _ _ (nz e w.1.1) (b m x w.1.1 w.2), e, w.2]),
    fun m => (h.lines.2.le ⟨m, rfl⟩).elim fun x w => h.lines.1.injective (by rw [← b _ _ (nz e' w.1.1) (b' m x w.1.1 w.2), e', w.2])⟩, a, a'⟩
  have k : ∀ (c : refined_local_solution_data n Z.M) p x, sieve_parameter_conditions G₀ ε₀ (lift_2 Φ c) p x ↔ sieve_parameter_conditions G ε c (fun y => g *ᵥ p y) (Φ x) := fun c p x => by
    rw [up t h₀, up t h]
    refine ⟨fun w => ⟨w.1.2, w.2.mono fun y u => ⟨injective_linear_preserves_rank e u.1, (b _ _ (nonvanishing_on_sphere_implies_nonzero u.1) u.2).trans (congrArg ε (Φ.apply_symm_apply _))⟩⟩, fun w => ⟨⟨trivial, w.1⟩, w.2.mono fun y u => ?_⟩⟩
    have := And.intro (injective_linear_preserves_rank e' u.1) (b' _ _ (nonvanishing_on_sphere_implies_nonzero u.1) u.2)
    simp only [e] at this
    exact this
  have l : ∀ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ↔ complex_differentiable_chart (lift_2 Φ c) := fun c => by
    rw [h.c_prime_is_valid, h₀.c_prime_is_valid]
    refine ⟨fun w x m => (w _ m.2).elim fun p u => ⟨fun y => g⁻¹ *ᵥ p y, (k c _ x).2 (by simp only [e']; exact u)⟩, fun w x m => ?_⟩
    obtain ⟨x, rfl⟩ := Φ.surjective x
    exact (w x ⟨trivial, m⟩).elim fun p u => ⟨_, (k c p x).1 u⟩
  refine ⟨Φ, fun z => (l _).1 (Z.c_prime_is_valid z), cl n N d J G₀ G Z₀ Z ε₀ ε Φ g h₀ h fun x => ?_, fun c => ⟨l c, k c⟩⟩
  have m := mem_chart_source (E n) (Φ x)
  have o := (l _).1 (Z.c_prime_is_valid (Φ x))
  obtain ⟨p, u⟩ := (h₀.c_prime_is_valid _).1 o x ⟨trivial, m⟩
  refine ⟨_, _, p, _, o, Z.c_prime_is_valid _, u, (k _ p x).1 u, hermitian_form_nonzero_on_nonzero (nz e (nonvanishing_on_sphere_implies_nonzero u.2.self_of_nhds.1)),
    (eventually_eventually_nhds.2 ((chartAt (E n) (Φ x)).eventually_right_inverse' m)).mono fun y w => contDiffAt_id.congr_of_eventuallyEq (w.mono fun z w => ?_)⟩
  exact (congrArg _ (Φ.apply_symm_apply _)).trans w
end ideal_saturation_main_theorems.spectral_sl2_analytic
