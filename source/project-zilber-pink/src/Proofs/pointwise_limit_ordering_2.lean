module

public import Proofs.lift_decomposition_bounds
import Proofs.stochastic_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds renaming_stabilizer_and_projections
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def iterate_R_ge_two (x : (saturation_set → Γ) → W.M.F) (y : (saturation_set → Δ) → W.M.F) (E : saturation_set → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem double_update_comb_eq {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : saturation_set → Γ} {B : saturation_set → Δ}
    {A' : saturation_set → Γ'} {B' : saturation_set → Δ'} (h : proper_analytic_action_data (pair_height_add (pair_height_add A B) (pair_height_add A' B'))) :
    proper_analytic_action_data (pair_height_add (pair_height_add A A') (pair_height_add B B')) :=
  h.comp (equiv_is_measurable (Equiv.prodProdProdComm Γ Δ Γ' Δ'))

variable {x x' : (saturation_set → Γ) → W.M.F} {y y' : (saturation_set → Δ) → W.M.F}
theorem eqv_of_eqv_pair (hx : Eqv x) (hy : Eqv y) : Eqv (iterate_R_ge_two x y) := fun g E hE => by
  obtain ⟨a, b, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  rw [iterate_R_ge_two, smul_add_distributive, hx g _ a, hy g _ b]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem le_of_pointwise_limit {xs : ℕ → (saturation_set → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, proper_analytic_action_data E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) :
    Le x x' := fun E E' hE => by
  obtain ⟨u, -, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have t := fun (D : saturation_set → Γ) (hD : proper_analytic_action_data D) =>
    (op_continuous.tendsto (x D, x' E')).comp ((lim D hD).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ((t _ (shift u i fun c => c).1).congr fun n => h n E E' hE) (t E u)

theorem le_cancel_smul {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) :
    Le x x' := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.smul c⁻¹

theorem le_congr_right_x {x'' : (saturation_set → Γ) → W.M.F} (h : Le x x')
    (e : ∀ E, proper_analytic_action_data E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1 ▸ h E E' hE

variable [AddCommGroup Δ]
theorem le_map_equiv_forward (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) :=
  fun E E' hE => by
    simpa only [Function.comp_def, map_add] using
      h (e ∘ E) (e ∘ E') (hE.comp (equiv_is_measurable (e.toEquiv.prodCongr e.toEquiv)))

theorem le_map_equiv_backward (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) :
    Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using le_map_equiv_forward e.symm h

end Limits

variable [W.IsDense]
theorem sum_of_eqv_elements_is_eqv (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) {A : saturation_set → Γ} {B : saturation_set → Δ} (u : proper_analytic_action_data (pair_height_add A B)) :
    is_nonpositive_on_special_set (x A ⊞₂ y B) :=
  let ⟨a, b, i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u
  (indep_box_projection_eq i (hx.valid_implies_well_formed A a) (hx.eqv.span_implies a) (hy.eqv.span_implies b)).2 (hy.valid_implies_well_formed B b)

theorem eqv_pair_of_eqv (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) : eqv_and_measurable_structure (iterate_R_ge_two x y) :=
  ⟨eqv_of_eqv_pair hx.eqv hy.eqv, fun _ hE => sum_of_eqv_elements_is_eqv hx hy hE⟩

theorem interleave_pairwise_sum (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : Eqv y') {A A' : saturation_set → Γ}
    {B B' : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add (pair_height_add A B) (pair_height_add A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨⟨a, b, -⟩, a', b', -⟩ := And.intro (indep_pair_iff_probabilistic_independence_bounds_3.1 u) (indep_pair_iff_probabilistic_independence_bounds_3.1 u')
  exact (pythagorean_indep_families i (hx.valid_implies_well_formed A a) (hy.valid_implies_well_formed B b) (sum_of_eqv_elements_is_eqv hx hy u)
    ((hx.eqv.span_implies a).mono (array_satisfies_property_with_shift _ _)) ((hy.eqv.span_implies b).mono (Z_satisfies_property_with_shift _ _))
    ((hx'.span_implies a').mono (array_satisfies_property_with_shift _ _)) ((hy'.span_implies b').mono (Z_satisfies_property_with_shift _ _))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem pairwise_le_monotone (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x')
    (h₂ : Le y y') : Le (iterate_R_ge_two x y) (iterate_R_ge_two x' y') := fun E E' hE => by
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  have s := shift u i fun c => c
  obtain ⟨p, q, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (double_update_comb_eq hE)
  simp only [iterate_R_ge_two, Prod.fst_add, Prod.snd_add]
  rw [interleave_pairwise_sum hx hy hx' hy' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨s.1, u', s.2⟩), h₁ _ _ p, h₂ _ _ q,
    interleave_pairwise_sum hx hy hx' hy' hE]

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem projection_of_interleaved_sum (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : eqv_and_measurable_structure y') {A A' : saturation_set → Γ}
    {B B' : saturation_set → Δ} (h : proper_analytic_action_data (pair_height_add (pair_height_add A B) (pair_height_add A' B'))) :
    preserves_truncation (pair_height_add A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (double_update_comb_eq h)
  obtain ⟨⟨a, a', -⟩, b, b', -⟩ := And.intro (indep_pair_iff_probabilistic_independence_bounds_3.1 u) (indep_pair_iff_probabilistic_independence_bounds_3.1 u')
  have theta_composed_with_alpha := (fixed_set_of_cocycle_nonempty_closed (pair_height_add A A')).1.box _
    ((hx.eqv.span_implies a).mono (array_satisfies_property_with_shift _ _)) _ ((hx'.span_implies a').mono (Z_satisfies_property_with_shift _ _))
  have spec_inclusion_to_invertible_subalgebra := (fixed_set_of_cocycle_nonempty_closed (pair_height_add B B')).1.box _
    ((hy.eqv.span_implies b).mono (array_satisfies_property_with_shift _ _)) _ ((hy'.eqv.span_implies b').mono (Z_satisfies_property_with_shift _ _))
  rw [interleave_pairwise_sum hx hy hx' hy'.eqv h, op_commutativity, projection_ignores_independent_summand i.symm (fun _ _ e => e)
    (sum_of_eqv_elements_is_eqv hy hy' u') spec_inclusion_to_invertible_subalgebra theta_composed_with_alpha, preserves_truncation]
  exact katet_metric_space.proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed _).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed _).2) theta_composed_with_alpha

omit [Fintype Γ] [W.IsDense] in
theorem proj_invariant_under_addition (A A' : saturation_set → Γ) (u : W.M.F) :
    preserves_truncation (pair_height_add (fun ω => A ω + A' ω) A') u = preserves_truncation (pair_height_add A A') u :=
  barycenter_eq_of_equivalent (fun _ _ e => by simp_all) (fun _ _ e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; simp_all) u

theorem le_of_pairwise_le_left (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : eqv_and_measurable_structure y')
    (h : Le (iterate_R_ge_two x y) (iterate_R_ge_two x' y')) : Le x x' := fun A A' hA => by
  obtain ⟨F, hF, i⟩ := integer_module_rank_bound (Δ × Δ) hA.1
  have u : proper_analytic_action_data (pair_height_add (pair_height_add A fun ω => (F ω).1) (pair_height_add A' fun ω => (F ω).2)) :=
    double_update_comb_eq (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hF, i.symm⟩)
  obtain ⟨v, w, j⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 u
  have s := shift v j fun c => c
  have e := congrArg (preserves_truncation (pair_height_add (fun ω => A ω + A' ω) A')) (h _ _ u)
  simp only [iterate_R_ge_two, Prod.fst_add, Prod.snd_add] at e
  rwa [projection_of_interleaved_sum hx hy hx' hy' (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨s.1, w, s.2⟩), proj_invariant_under_addition,
    projection_of_interleaved_sum hx hy hx' hy' u] at e

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
