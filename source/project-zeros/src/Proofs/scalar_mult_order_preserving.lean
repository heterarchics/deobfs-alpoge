module

public import Proofs.pointwise_limit_ordering
import Proofs.stochastic_independence

@[expose] public section

open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open normed_smul_metric_space probabilistic_independence_bounds renaming_stabilizer_and_projections
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def box_encoding_g (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem scalar_mult_preserves_equidistribution {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun E => c • x E :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.apply_satisfies E hE).smul c⟩

variable [W.IsDense] {x y : (product_finite_type → Γ) → W.M.F}
theorem nested_pairing_identity (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (meet_ladder W c x))
    (hy' : eqv_and_measurable_structure (meet_ladder W c y)) {E E' V V' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair (shifted_pair E E') (shifted_pair V V'))) :
    preserves_truncation (shifted_pair E V) ((x E' ⊞₂ c • kernel_quotient_path_construction W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • kernel_quotient_path_construction W fun ω => V ω + V' ω)) = meet_ladder W c x E ⊞₂ meet_ladder W c y V := by
  have part : ∀ {A A' : product_finite_type → Γ} {z : (product_finite_type → Γ) → W.M.F}, eqv_and_measurable_structure z → uniform_random_variable (shifted_pair A A') →
      (fun u => is_nonpositive_on_special_set u ∧ stabilizer_of_coloring (shifted_pair A A') u) (z A' ⊞₂ c • kernel_quotient_path_construction W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : uniform_random_variable (shifted_pair A' fun ω => A ω + A' ω) := u.comp (equiv_is_valid (box_encoding_g Γ).toEquiv)
      ⟨sum_of_eqv_elements_is_eqv hz (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable c) t, ((eqv_of_eqv_pair hz.eqv (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable c).eqv).span_implies t).mono
        (loc_composed_measurable (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := dist_bound_independent_pair_projection h.indep_2 (indep_left E E') (indep_left V V') (part hx h.fst_2).2
    (part hy h.snd).2 (part hx h.fst_2).1 (equiv_map_expansion hx.eqv c h.fst_2 ▸ hx'.apply_satisfies E h.fst_2.fst_2)
  rw [← equiv_map_expansion hx.eqv c h.fst_2, ← equiv_map_expansion hy.eqv c h.snd,
    (zero_iff_projection_zero _).1 (hy'.apply_satisfies V h.snd.fst_2)] at bound
  simpa using bound

theorem order_preserved_under_scaling (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (c : ℝ≥0) (hx' : eqv_and_measurable_structure (meet_ladder W c x))
    (hy' : eqv_and_measurable_structure (meet_ladder W c y)) (h : Le x y) : Le (meet_ladder W c x) (meet_ladder W c y) := fun E V h_proper_analytic_38 => by
  have F := scalar_mult_preserves_equidistribution constant_map_is_equimeasurable (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := exists_independent_rename (Γ × Γ) h_proper_analytic_38.1
  have all : uniform_random_variable (shifted_pair (shifted_pair E fun ω => (B ω).1) (shifted_pair V fun ω => (B ω).2)) :=
    double_update_comb_eq (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_proper_analytic_38, hB, ind.symm⟩ : uniform_random_variable (shifted_pair (shifted_pair E V) B))
  have quotient_shifted_product : uniform_random_variable (shifted_pair (shifted_pair (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (shifted_pair V fun ω => (B ω).2)) := all.add_shift id
  have step := le_map_equiv_forward (box_encoding_g Γ) (pairwise_le_monotone hx F hy.eqv F.eqv h (le_constant_map.smul c)) _ _ all
  simp only [iterate_reduction, Function.comp_def, box_encoding_g, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← nested_pairing_identity hx hy c hx' hy' all, ← nested_pairing_identity hx hy c hx' hy' quotient_shifted_product, proj_invariant_under_addition]
  exact congrArg (preserves_truncation (shifted_pair E V)) step

end entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
