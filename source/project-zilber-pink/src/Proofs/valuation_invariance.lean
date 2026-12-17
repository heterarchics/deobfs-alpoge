module
public import Proofs.kernel_weighted_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance

open cone_framework

variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem local_field_replacement_preserves_relation (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {L Y : indexed_integer_family_abbrev} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.submodule_extension_structure (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : composite_structure α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)))) :
    R.submodule_extension_structure (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)) γ q) α p) := by
  have hl : ∀ (δ : Unit ⊕ Unit ⊕ composite_structure α γ) i,
      Loc (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : composite_structure α γ => Z δ) δ i) := by
    rintro (_ | _ | δ) i
    exacts [hL i, hY i, one_point_weighted_sum_probabilistic_independence_bounds.1 δ i]
  have hc := h.comp hl (split kernel_nonzero).symm.toEmbedding
  rwa [sum_elim_split_update kernel_nonzero L Y Z, sum_elim_split_update kernel_nonzero p q fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)] at hc

theorem finite_valuation_invariance_under_update (hn : 0 < R.n) (h : (transcendental_witness.fin u).base_change_data R) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hP : R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : composite_structure α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + ring_hom_agreement_on_vanishing_elements u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, log_height_upper_bound_height_bounds_and_monotonicity, -, z_not_in_lattice⟩ := hP.rank_log_shift_identities
  have hi : R.modular_asymptotic_boundedness (Function.update (Function.update Z γ (Z γ)) α (Z α + ring_hom_agreement_on_vanishing_elements u • Z γ)) := by
    have hs := one_point_weighted_sum_probabilistic_independence_bounds.rel_implies_rel.apply_equiv_x one_point_weighted_sum_probabilistic_independence_bounds.1 kernel_nonzero (β := 1) (χ := ring_hom_agreement_on_vanishing_elements u) (ultrafilter_growth_data.constant_is_subexponential 1)
      (Filter.Eventually.of_forall fun i => by simp)
    rw [one_smul] at hs
    rwa [Function.update_eq_self]
  have hu := local_field_replacement_preserves_relation one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero ((hP.shifted_linear_combination_property ()).1 ()) (one_point_weighted_sum_probabilistic_independence_bounds.1 γ) hP.sum_elim_relation_preservation
  exact nu_equality_via_function_update W hn h hP.depth one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero (hP.image_of_X_in_quotient.mono fun i hi => hi.ge) log_height_upper_bound_height_bounds_and_monotonicity hdt hw
    (hP.shifted_linear_combination_property ()) z_not_in_lattice (one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies γ) rfl rfl hi hu (by rw [Function.update_eq_self])

theorem infinite_valuation_invariance_under_update (hn : 0 < R.n) (h : (transcendental_witness.inf u).base_change_data R) (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hP : R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : composite_structure α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (ring_hom_agreement_on_vanishing_elements u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, log_height_upper_bound_height_bounds_and_monotonicity, z_not_in_lattice, -⟩ := hP.rank_log_shift_identities
  have hL := hP.scaled_subspace_membership ()
  set F := Function.update (Function.update Z γ (Z α)) α (ring_hom_agreement_on_vanishing_elements u • Z α + Z γ) with h_theta_zero_linear
  have hswap : Z ∘ (Equiv.swap α γ).toEmbedding = Function.update (Function.update Z γ (Z α)) α (Z γ) := by
    funext δ
    by_cases hα : δ = α
    · subst hα; simp
    by_cases hγ : δ = γ
    · subst hγ; simp [Function.update_of_ne kernel_nonzero.symm]
    · simp [Function.update_of_ne hα, Function.update_of_ne hγ, Equiv.swap_apply_of_ne_of_ne hα hγ]
  have hi : R.modular_asymptotic_boundedness F := by
    have hc := one_point_weighted_sum_probabilistic_independence_bounds.rel_implies_rel.comp one_point_weighted_sum_probabilistic_independence_bounds.1 (Equiv.swap α γ).toEmbedding
    rw [hswap] at hc
    have hs := hc.apply_equiv_x (fun δ i => ?_) kernel_nonzero (β := 1) (χ := ring_hom_agreement_on_vanishing_elements u) (ultrafilter_growth_data.constant_is_subexponential 1)
      (Filter.Eventually.of_forall fun i => by simp)
    · rwa [Function.update_self, Function.update_of_ne kernel_nonzero.symm, Function.update_self, one_smul, add_comm,
        Function.update_idem] at hs
    · by_cases hα : δ = α
      · subst hα; rw [Function.update_self]; exact one_point_weighted_sum_probabilistic_independence_bounds.1 γ i
      by_cases hγ : δ = γ
      · subst hγ; rw [Function.update_of_ne hα, Function.update_self]; exact one_point_weighted_sum_probabilistic_independence_bounds.1 α i
      · rw [Function.update_of_ne hα, Function.update_of_ne hγ]; exact one_point_weighted_sum_probabilistic_independence_bounds.1 δ i
  have hFs : ∀ δ, ∃ y, R.equidistribution_bound_probabilistic_independence_bounds (F δ) y := by
    intro δ
    by_cases hα : δ = α
    · subst hα; exact ⟨_, by rw [h_theta_zero_linear, Function.update_self]; exact hL⟩
    by_cases hγ : δ = γ
    · subst hγ; exact ⟨_, by rw [h_theta_zero_linear, Function.update_of_ne hα, Function.update_self]; exact one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies α⟩
    · exact ⟨_, by rw [h_theta_zero_linear, Function.update_of_ne hα, Function.update_of_ne hγ]; exact one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies δ⟩
  have e2 : (-ring_hom_agreement_on_vanishing_elements u) • F γ + (1 : integer_sequences) • F α = Z γ := by
    rw [h_theta_zero_linear, Function.update_of_ne kernel_nonzero.symm, Function.update_self, Function.update_self]
    funext i ω
    change -((u i : ℤ)) * Z α i ω + 1 * ((u i : ℤ) * Z α i ω + Z γ i ω) = Z γ i ω
    ring
  have g_inverse_lipschitz : Function.update F γ ((-ring_hom_agreement_on_vanishing_elements u) • F γ + (1 : integer_sequences) • F α) =
      Function.update Z α (ring_hom_agreement_on_vanishing_elements u • Z α + Z γ) := by
    rw [e2, h_theta_zero_linear, Function.update_comm kernel_nonzero.symm, Function.update_idem]
    exact Function.update_eq_self_iff.2 (Function.update_of_ne kernel_nonzero.symm _ _).symm
  have hK : W.K (Function.update Z α (ring_hom_agreement_on_vanishing_elements u • Z α + Z γ)) w = W.K F w := by
    rw [← g_inverse_lipschitz]
    refine W.entropy_update_invariance F γ α (-ring_hom_agreement_on_vanishing_elements u) 1 w kernel_nonzero.symm hFs hi h.2.1.neg_2 (ultrafilter_growth_data.constant_is_subexponential 1)
      (h.1.mono fun i hi => ?_) ⟨z γ, by rw [e2]; exact one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies γ⟩ fun l => (hw l).1
    have hi' : 2 ≤ u i := hi
    change -((u i : ℤ)) ≠ 0
    omega
  have hu := local_field_replacement_preserves_relation one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero (hL.1 ()) (one_point_weighted_sum_probabilistic_independence_bounds.1 α) hP.height_data_uX_plus_Y
  exact nu_equality_via_function_update W hn h hP.depth one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero (hP.image_of_X_in_quotient.mono fun i hi => hi.ge) log_height_upper_bound_height_bounds_and_monotonicity hdt hw
    hL z_not_in_lattice (one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies α) log_height_upper_bound_height_bounds_and_monotonicity rfl hi hu hK

end entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance
