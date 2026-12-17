module

public import Proofs.kernel_measure_equality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance

open cone_framework

variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ} {u : ℕ → ℕ}

theorem relation_update_swap (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {L Y : indexed_integer_family_abbrev} (hL : ∀ i, Loc (L i)) (hY : ∀ i, Loc (Y i))
    {p q : ℝ} (h : R.good_data_structure_galois_lattice_torsion (Sum.elim (fun _ : Unit => L) (Sum.elim (fun _ : Unit => Y) fun δ : lie_lattice_structured_proposition α γ => Z δ))
      (Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)))) :
    R.good_data_structure_galois_lattice_torsion (Function.update (Function.update Z γ Y) α L)
      (Function.update (Function.update (fun δ => R.weight_function_sieve_bilinear_intersection_axioms (z δ)) γ q) α p) := by
  rw [← split_compose_update kernel_nonzero, ← split_compose_update kernel_nonzero]
  refine h.comp ?_ _
  rintro (_ | _ | δ)
  exacts [hL, hY, morphism_evaluation_at_points.1 δ]

theorem measure_invariant_under_update (hn : 0 < R.n) (h : (place_type_measure_minkowski_constructions.fin u).density_condition_good_points_density R) (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hP : R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : lie_lattice_structured_proposition α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.fin u) (W.K (Function.update Z α (Z α + const_nat_is_pred u • Z γ)) w) = W.ν (.fin u) (W.K Z w) := by
  obtain ⟨hdt, log_height_upper_bound_height_bounds_and_monotonicity, -, z_not_in_lattice⟩ := hP.depth_identities
  have hL := hP.X_plus_u_smul_Y_height ()
  have fg_implies_finite_span := (smooth_nonvanishing_theta_structure.is_good_family_intro morphism_evaluation_at_points).shear_map kernel_nonzero (β := 1) (χ := const_nat_is_pred u) (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (by simp)
    ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at fg_implies_finite_span
  refine measure_equality_via_intermediate_config W hn h hP.depth morphism_evaluation_at_points kernel_nonzero (hP.image_of_X_in_quotient.mono fun _ h => h.ge) log_height_upper_bound_height_bounds_and_monotonicity hdt hw hL z_not_in_lattice (morphism_evaluation_at_points.implies_pointwise γ) rfl
    (by rw [Function.update_eq_self]; rfl) fg_implies_finite_span.2 ?_ rfl
  have un := relation_update_swap morphism_evaluation_at_points kernel_nonzero (hL.1 ()) (morphism_evaluation_at_points.1 γ) hP.height_data_X_plus_uY
  rwa [Function.update_eq_self] at un

theorem measure_invariance_under_update (hn : 0 < R.n) (h : (place_type_measure_minkowski_constructions.inf u).density_condition_good_points_density R) (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ)
    (hP : R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : lie_lattice_structured_proposition α γ => Z δ) (z α) (z γ) (fun δ => z δ) u)
    {w : σ × Fin R.n → ℝ≥0} (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν (.inf u) (W.K (Function.update Z α (const_nat_is_pred u • Z α + Z γ)) w) = W.ν (.inf u) (W.K Z w) := by
  obtain ⟨hdt, log_height_upper_bound_height_bounds_and_monotonicity, z_not_in_lattice, -⟩ := hP.depth_identities
  have hL := hP.u_smul_X_plus_Y_height ()
  have fg_implies_finite_span : smooth_nonvanishing_theta_structure R (Function.update (Function.update Z γ (Z α)) α (const_nat_is_pred u • Z α + Z γ)) := by
    have swap_two_variables := ((smooth_nonvanishing_theta_structure.is_good_family_intro morphism_evaluation_at_points).comp (Equiv.swap α γ).toEmbedding).shear_map kernel_nonzero (β := 1) (χ := const_nat_is_pred u)
      (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (by simp) ⟨_, by simpa [add_comm] using hL⟩
    convert swap_two_variables using 1
    funext δ
    by_cases h₁ : δ = α
    · simp [h₁, add_comm]
    · by_cases h₂ : δ = γ
      · simp [h₂, kernel_nonzero.symm]
      · simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne]
  refine measure_equality_via_intermediate_config W hn h hP.depth morphism_evaluation_at_points kernel_nonzero (hP.image_of_X_in_quotient.mono fun _ h => h.ge) log_height_upper_bound_height_bounds_and_monotonicity hdt hw hL z_not_in_lattice (morphism_evaluation_at_points.implies_pointwise α) log_height_upper_bound_height_bounds_and_monotonicity
    rfl fg_implies_finite_span.2 (relation_update_swap morphism_evaluation_at_points kernel_nonzero (hL.1 ()) (morphism_evaluation_at_points.1 α) hP.height_data_uX_plus_Y) ?_
  have shear_map := W.K_update_invariance _ γ α (-const_nat_is_pred u) 1 w kernel_nonzero.symm fg_implies_finite_span.1 fg_implies_finite_span.2 h.2.1.int_neg_primrec (ultrafilter_growth_data.const_ultrafilter_limit_independence 1)
    (h.1.mono fun i (hi : 2 ≤ u i) => by simp; omega) ⟨_, by simpa [kernel_nonzero.symm] using morphism_evaluation_at_points.implies_pointwise γ⟩ fun l => (hw l).1
  refine Eq.trans (congrArg (W.K · w) ?_) shear_map
  rw [Function.update_comm kernel_nonzero, Function.update_idem]
  simp [kernel_nonzero.symm, place_type_measure_minkowski_constructions.eval_2]

end entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance
