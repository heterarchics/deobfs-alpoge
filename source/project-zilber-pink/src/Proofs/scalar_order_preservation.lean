module

public import Proofs.pointwise_limit_ordering_2
import Proofs.stochastic_independence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds renaming_stabilizer_and_projections
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def prod_swap_add_equiv (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem scalar_mult_preserves_equidistribution {x : (saturation_set → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun E => c • x E :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.valid_implies_well_formed E hE).smul c⟩

variable [W.IsDense] {x y : (saturation_set → Γ) → W.M.F}
theorem nested_pairing_identity (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (meet_ladder W c x))
    (hy' : eqv_and_measurable_structure (meet_ladder W c y)) {E E' V V' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add (pair_height_add E E') (pair_height_add V V'))) :
    preserves_truncation (pair_height_add E V) ((x E' ⊞₂ c • gamma_condition W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • gamma_condition W fun ω => V ω + V' ω)) = meet_ladder W c x E ⊞₂ meet_ladder W c y V := by
  have part : ∀ {A A' : saturation_set → Γ} {z : (saturation_set → Γ) → W.M.F}, eqv_and_measurable_structure z → proper_analytic_action_data (pair_height_add A A') →
      (fun u => is_nonpositive_on_special_set u ∧ stabilizer_of_coloring (pair_height_add A A') u) (z A' ⊞₂ c • gamma_condition W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : proper_analytic_action_data (pair_height_add A' fun ω => A ω + A' ω) := u.comp (equiv_is_measurable (prod_swap_add_equiv Γ).toEquiv)
      ⟨sum_of_eqv_elements_is_eqv hz (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable c) t, ((eqv_of_eqv_pair hz.eqv (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable c).eqv).span_implies t).mono
        (measurable_function_is_renaming (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := dist_bound_independent_pair_projection h.indep_2 (array_satisfies_property_with_shift E E') (array_satisfies_property_with_shift V V') (part hx h.prod_fst_x).2
    (part hy h.snd).2 (part hx h.prod_fst_x).1 (equiv_map_expansion hx.eqv c h.prod_fst_x ▸ hx'.valid_implies_well_formed E h.prod_fst_x.prod_fst_x)
  rw [← equiv_map_expansion hx.eqv c h.prod_fst_x, ← equiv_map_expansion hy.eqv c h.snd,
    (zero_iff_projection_zero _).1 (hy'.valid_implies_well_formed V h.snd.prod_fst_x)] at bound
  simpa using bound

theorem order_preserved_under_scaling (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (meet_ladder W c x))
    (hy' : eqv_and_measurable_structure (meet_ladder W c y)) (h : Le x y) : Le (meet_ladder W c x) (meet_ladder W c y) := fun E V h_proper_analytic_20 => by
  have F := scalar_mult_preserves_equidistribution constant_map_is_equimeasurable (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := integer_module_rank_bound (Γ × Γ) h_proper_analytic_20.1
  have all : proper_analytic_action_data (pair_height_add (pair_height_add E fun ω => (B ω).1) (pair_height_add V fun ω => (B ω).2)) :=
    double_update_comb_eq (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_proper_analytic_20, hB, ind.symm⟩ : proper_analytic_action_data (pair_height_add (pair_height_add E V) B))
  have exists_structure_with_range_property : proper_analytic_action_data (pair_height_add (pair_height_add (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (pair_height_add V fun ω => (B ω).2)) := all.add_shift id
  have step := le_map_equiv_forward (prod_swap_add_equiv Γ) (pairwise_le_monotone hx F hy.eqv F.eqv h (le_constant_map.smul c)) _ _ all
  simp only [iterate_R_ge_two, Function.comp_def, prod_swap_add_equiv, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← nested_pairing_identity hx hy c hx' hy' all, ← nested_pairing_identity hx hy c hx' hy' exists_structure_with_range_property, proj_invariant_under_addition]
  exact congrArg (preserves_truncation (pair_height_add E V)) step

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
