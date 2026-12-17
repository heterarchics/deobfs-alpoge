import Statements.ZilberPinkHeights
import Proofs.fast_growing_witness
import Proofs.bounded_algebraic_definability

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace pure_shimura_structures

variable {n : ℕ}

def toL (L : ZilberPinkHeights.PureShimura.LieLattice n) : almost_complex_lattice_automorphic.structure_alt_jac n := ⟨L.c, L.alt, L.jac⟩
def tuple_to_lie_lattice (L : almost_complex_lattice_automorphic.structure_alt_jac n) : ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem tuple_to_lie_lattice_to_tuple_id (L : almost_complex_lattice_automorphic.structure_alt_jac n) : toL (tuple_to_lie_lattice L) = L := rfl
theorem lie_lattice_to_tuple_to_lie_lattice_id (L : ZilberPinkHeights.PureShimura.LieLattice n) : tuple_to_lie_lattice (toL L) = L := rfl

def toD (D : ZilberPinkHeights.MixedShimura.Datum n) : automorphic_transfer_framework.theta_structure_torus_fourier_theta_series n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def tuple_to_mixed_shimura_datum (D : automorphic_transfer_framework.theta_structure_torus_fourier_theta_series n) : ZilberPinkHeights.MixedShimura.Datum n := ⟨tuple_to_lie_lattice D.L, D.w, D.u, D.deg, D.exists_commute, D.low⟩
theorem tuple_to_mixed_shimura_datum_to_tuple_id (D : automorphic_transfer_framework.theta_structure_torus_fourier_theta_series n) : toD (tuple_to_mixed_shimura_datum D) = D := rfl
theorem mixed_shimura_datum_extended_roundtrip (D : ZilberPinkHeights.MixedShimura.Datum n) : tuple_to_mixed_shimura_datum (toD D) = D := rfl

section pure
variable (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem special_mu_set : ZilberPinkHeights.PureShimura.periodPoints L = almost_complex_lattice_automorphic.special_mu_set (toL L) := rfl
theorem dom : ZilberPinkHeights.PureShimura.hermitianDomain L J₀ = almost_complex_lattice_automorphic.affine_set (toL L) J₀ := rfl
theorem good_dim : ZilberPinkHeights.PureShimura.complexDimension L J₀ = almost_complex_lattice_automorphic.good_dim (toL L) J₀ := rfl
theorem witt_vector_algebra_map : ZilberPinkHeights.PureShimura.Special L J₀ Γ = almost_complex_lattice_automorphic.schneider_transcendence_height (toL L) J₀ Γ := rfl
theorem is_form_eq_base : ZilberPinkHeights.PureShimura.IsForm L J₀ Γ = almost_complex_lattice_automorphic.modular_form_structure (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkHeights.PureShimura.Closed L J₀ Γ = almost_complex_lattice_automorphic.ring_like_structure_on_relation (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Closed almost_complex_lattice_automorphic.ring_like_structure_on_relation
  rewrite [is_form_eq_base L J₀ Γ]
  exact rfl

theorem subvariety_eq_base : ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ = almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Subvariety almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkHeights.PureShimura.chains L J₀ Γ = almost_complex_lattice_automorphic.irreducible_chain_indices (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.chains almost_complex_lattice_automorphic.irreducible_chain_indices
  rewrite [subvariety_eq_base L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ = almost_complex_lattice_automorphic.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.krullDimension almost_complex_lattice_automorphic.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkHeights.PureShimura.defect L J₀ Γ = almost_complex_lattice_automorphic.codimension_irreducible_component_dimension_3 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.defect almost_complex_lattice_automorphic.codimension_irreducible_component_dimension_3
  rewrite [witt_vector_algebra_map L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem optimal_eq_base : ZilberPinkHeights.PureShimura.Optimal L J₀ Γ = almost_complex_lattice_automorphic.is_maximal_irreducible_in (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.PureShimura.Optimal almost_complex_lattice_automorphic.is_maximal_irreducible_in
  rewrite [subvariety_eq_base L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkHeights.PureShimuraBounds.Comp L J₀ Γ = fast_growing_bounds_algebraic.supported_on_finset (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkHeights.PureShimuraBounds.Comp fast_growing_bounds_algebraic.supported_on_finset
  rewrite [subvariety_eq_base L J₀ Γ]
  exact rfl

theorem tag_of : ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ = fast_growing_bounds_algebraic.tag_of (toL L) J₀ := rfl
theorem index : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ = fast_growing_bounds_algebraic.witt_eval2_map_commute (toL L) J₀ Γ := rfl
theorem small : ZilberPinkHeights.PureShimuraBounds.Small L = fast_growing_bounds_algebraic.choice_admissibility (toL L) := rfl
theorem auxiliary_analytic_bound : ZilberPinkHeights.PureShimuraBounds.ComplexityAtMost L J₀ Γ = fast_growing_bounds_algebraic.lattice_invariant_set (toL L) J₀ Γ := rfl
theorem fg : ZilberPinkHeights.PureShimuraBounds.FinitelyGeneratedOfDegree = fast_growing_bounds_algebraic.graded_finite_generation := rfl
theorem entropy_bound_function : ZilberPinkHeights.PureShimuraBounds.ackermannBound = fast_growing_bounds_algebraic.entropy_bound_function := rfl

theorem iterated_power_tower_bounded_height_finiteness (k x : ℕ) : ZilberPinkHeights.PureShimuraBounds.iteratedTower k x = fast_growing_bounds_algebraic.iterated_power_tower_bounded_height_finiteness k x := by
  induction k with
  | zero => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, fast_growing_bounds_algebraic.iterated_power_tower_bounded_height_finiteness]
  | succ k ih => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, fast_growing_bounds_algebraic.iterated_power_tower_bounded_height_finiteness, ih]

theorem om : ZilberPinkHeights.PureShimuraBounds.towerBound = fast_growing_bounds_algebraic.saturation_set := by
  funext a b c d
  unfold ZilberPinkHeights.PureShimuraBounds.towerBound fast_growing_bounds_algebraic.saturation_set
  exact iterated_power_tower_bounded_height_finiteness _ _

variable {r : ℕ} (θ : Fin r → ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ)

theorem cone : ZilberPinkHeights.PureShimuraBounds.cone L J₀ θ = fast_growing_bounds_algebraic.span_membership_set (toL L) J₀ θ := rfl
theorem cut_out_over_field_unfold : ZilberPinkHeights.PureShimuraBounds.CutOutOverField L J₀ θ = fast_growing_bounds_algebraic.polynomially_defined_subset (toL L) J₀ θ := rfl
theorem cut_out_over_integers_unfold : ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers L J₀ θ = fast_growing_bounds_algebraic.polynomially_definable_set (toL L) J₀ θ := rfl

theorem make_system (R : ℕ) (ζ : ℂ) : ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ Γ R ζ ↔ fast_growing_bounds_algebraic.zeta_separation_structure (toL L) J₀ θ Γ R ζ := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩⟩
  · have f := h.form
    rewrite [is_form_eq_base L J₀ Γ] at f
    exact f
  · rewrite [is_form_eq_base L J₀ Γ]
    exact h.form

theorem few_optimal_unfold : ZilberPinkHeights.PureShimuraBounds.FewOptimal L J₀ Γ θ = fast_growing_bounds_algebraic.bounded_separated_set_def (toL L) J₀ Γ θ := by
  funext K ω ω' V
  unfold ZilberPinkHeights.PureShimuraBounds.FewOptimal fast_growing_bounds_algebraic.bounded_separated_set_def
  rewrite [optimal_eq_base L J₀ Γ, comp L J₀ Γ, cut_out_over_field_unfold L J₀ θ, witt_vector_algebra_map L J₀ Γ, auxiliary_analytic_bound L J₀ Γ]
  exact rfl

theorem model_bound_unfold : ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ = fast_growing_bounds_algebraic.field_degree_height_bound (toL L) J₀ θ Γ := by
  funext ζ C κ
  unfold ZilberPinkHeights.PureShimuraBounds.ModelBound fast_growing_bounds_algebraic.field_degree_height_bound
  rewrite [closed L J₀ Γ, few_optimal_unfold L J₀ Γ θ, cut_out_over_field_unfold L J₀ θ, fg]
  exact rfl

theorem iterate_bound_main : ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ = fast_growing_bounds_algebraic.bounded_degree_with_algebraic_independence (toL L) J₀ θ Γ := by
  funext c
  unfold ZilberPinkHeights.PureShimuraBounds.OptimalHeights fast_growing_bounds_algebraic.bounded_degree_with_algebraic_independence
  rewrite [closed L J₀ Γ, optimal_eq_base L J₀ Γ, dim L J₀ Γ, cut_out_over_integers_unfold L J₀ θ, cone L J₀ θ]
  exact rfl

theorem body (M s : ℕ) (ζ : ℂ) :
    (ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ M) (ZilberPinkHeights.PureShimuraBounds.ackermannBound s) ζ ∧
      ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ ζ (ZilberPinkHeights.PureShimuraBounds.towerBound n (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)))
        (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)) ∧
      ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => ZilberPinkHeights.PureShimuraBounds.ackermannBound^[12] (b + s)) ↔
    (fast_growing_bounds_algebraic.zeta_separation_structure (toL L) J₀ θ (Γ ⊓ fast_growing_bounds_algebraic.tag_of (toL L) J₀ M) (fast_growing_bounds_algebraic.entropy_bound_function s) ζ ∧
      fast_growing_bounds_algebraic.field_degree_height_bound (toL L) J₀ θ Γ ζ (fast_growing_bounds_algebraic.saturation_set n (fast_growing_bounds_algebraic.entropy_bound_function (fast_growing_bounds_algebraic.entropy_bound_function s))) (fast_growing_bounds_algebraic.entropy_bound_function (fast_growing_bounds_algebraic.entropy_bound_function s)) ∧
      fast_growing_bounds_algebraic.bounded_degree_with_algebraic_independence (toL L) J₀ θ Γ fun b => fast_growing_bounds_algebraic.entropy_bound_function^[12] (b + s)) := by
  rewrite [model_bound_unfold L J₀ Γ θ, iterate_bound_main L J₀ Γ θ, om, entropy_bound_function, tag_of L J₀]
  exact and_congr (make_system L J₀ _ θ _ _) Iff.rfl

end pure

theorem closed_subvarieties_eq_reference : @ZilberPinkHeights.OptimalSubvarieties.Closed = @theta_series_lie_algebra.ring_like_structure_on_relation := rfl
theorem subvariety_eq_reference : @ZilberPinkHeights.OptimalSubvarieties.Subvariety = @theta_series_lie_algebra.is_irreducible_component_irreducible_component_dimension_3 := rfl
theorem optimal_eq_reference : @ZilberPinkHeights.OptimalSubvarieties.Optimal = @theta_series_lie_algebra.is_maximal_irreducible_in := rfl

section extended_siegel_domain
variable (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem period_points_eq_reference : ZilberPinkHeights.MixedShimura.periodPoints D = automorphic_transfer_framework.special_mu_set (toD D) := rfl
theorem hermitian_domain_eq_reference : ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ = automorphic_transfer_framework.affine_set (toD D) μ₀ := rfl
theorem complex_dimension_eq_reference : ZilberPinkHeights.MixedShimura.complexDimension D μ₀ = automorphic_transfer_framework.good_dim (toD D) μ₀ := rfl
theorem arithmetic_eq_reference : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ = automorphic_transfer_framework.galois_scheme_definitions (toD D) μ₀ Γ := rfl
theorem special_eq_reference : ZilberPinkHeights.MixedShimura.Special D μ₀ Γ = automorphic_transfer_framework.schneider_transcendence_height (toD D) μ₀ Γ := rfl
theorem is_form_eq_reference : ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ = automorphic_transfer_framework.modular_form_structure (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem forms_eq_reference : ZilberPinkHeights.MixedShimura.forms D μ₀ Γ = automorphic_transfer_framework.eval_family_on_support (toD D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms automorphic_transfer_framework.eval_family_on_support
  rewrite [is_form_eq_reference D μ₀ Γ]
  exact rfl

theorem optimal_within_eq_reference : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ = diophantine_approximation_bounds_7.good_pair_relation (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.MixedShimuraBounds.OptimalWithin diophantine_approximation_bounds_7.good_pair_relation
  rewrite [forms_eq_reference D μ₀ Γ]
  exact rfl

theorem forms_no_gamma_eq_reference : ZilberPinkHeights.MixedShimura.forms D μ₀ = automorphic_transfer_framework.eval_family_on_support (toD D) μ₀ := funext fun Γ => forms_eq_reference D μ₀ Γ
theorem optimal_within_no_gamma_eq_reference : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ = diophantine_approximation_bounds_7.good_pair_relation (toD D) μ₀ := funext fun Γ => optimal_within_eq_reference D μ₀ Γ
theorem index_eq_reference : ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ = diophantine_approximation_bounds_7.witt_eval2_map_commute (toD D) μ₀ Γ := rfl
theorem small_eq_reference : ZilberPinkHeights.MixedShimuraBounds.Small D = diophantine_approximation_bounds_7.choice_admissibility (toD D) := rfl
theorem ackermann_bound_eq_quotient : ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound = diophantine_approximation_bounds_7.Q.entropy_bound_function := rfl

variable {κ : Type} (θ : (Fin n → ℂ) → κ → ℂ)

theorem cut_out_over_integers_eq_quotient : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ = diophantine_approximation_bounds_7.Q.polynomially_definable_set (toD D) μ₀ θ := rfl
theorem equations_eq_quotient : ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ = diophantine_approximation_bounds_7.Q.subgroup_congruence_condition (toD D) μ₀ Γ θ := rfl

theorem heights_at_most_eq_quotient : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ = diophantine_approximation_bounds_7.Q.finite_classification_bound (toD D) μ₀ Γ θ := by
  funext c
  unfold ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost diophantine_approximation_bounds_7.Q.finite_classification_bound
  rewrite [forms_no_gamma_eq_reference D μ₀, optimal_within_no_gamma_eq_reference D μ₀, cut_out_over_integers_eq_quotient D μ₀ θ]
  exact rfl

theorem model_iff_quotient_model [Fintype κ] (R : ℕ) : ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ R ↔ diophantine_approximation_bounds_7.Q.presentation_data_descent_data_frobenius_lifting (toD D) μ₀ Γ θ R := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩⟩
  · have f := h.form
    rewrite [is_form_eq_reference D μ₀ Γ] at f
    exact f
  · have f := h.cl
    rewrite [forms_eq_reference D μ₀ Γ] at f
    exact f
  · rewrite [is_form_eq_reference D μ₀ Γ]
    exact h.form
  · rewrite [forms_eq_reference D μ₀ Γ]
    exact h.cl

theorem model_conditions_iff_quotient_conditions [Fintype κ] (N s : ℕ) :
    (ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ (fun ω => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s)) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ fun b => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s)) ↔
    (diophantine_approximation_bounds_7.witt_eval2_map_commute (toD D) μ₀ Γ (diophantine_approximation_bounds_7.Q.entropy_bound_function s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      diophantine_approximation_bounds_7.Q.presentation_data_descent_data_frobenius_lifting (toD D) μ₀ Γ θ (diophantine_approximation_bounds_7.Q.entropy_bound_function s) ∧
      diophantine_approximation_bounds_7.Q.subgroup_congruence_condition (toD D) μ₀ Γ θ (fun ω => diophantine_approximation_bounds_7.Q.entropy_bound_function (ω + s)) ∧
      diophantine_approximation_bounds_7.Q.finite_classification_bound (toD D) μ₀ Γ θ fun b => diophantine_approximation_bounds_7.Q.entropy_bound_function (b + s)) := by
  rewrite [index_eq_reference D μ₀ Γ, equations_eq_quotient D μ₀ Γ θ, heights_at_most_eq_quotient D μ₀ Γ θ, ackermann_bound_eq_quotient]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (model_iff_quotient_model D μ₀ Γ θ _) Iff.rfl))

end extended_siegel_domain

def pure_shimura_model_heights_pure_shimura_structures : Prop := fast_growing_bounds_algebraic.holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ Γ, fast_growing_bounds_algebraic.witt_eval2_map_commute L J₀ Γ s →
  ∃ (r : ℕ) (θ : Fin r → almost_complex_lattice_automorphic.period_domain_seminorm_axiom_bundle L J₀ → ℂ), ∃ ζ,
    fast_growing_bounds_algebraic.zeta_separation_structure L J₀ θ (Γ ⊓ fast_growing_bounds_algebraic.tag_of L J₀ M) (fast_growing_bounds_algebraic.entropy_bound_function s) ζ ∧
      fast_growing_bounds_algebraic.field_degree_height_bound L J₀ θ Γ ζ (fast_growing_bounds_algebraic.saturation_set n (fast_growing_bounds_algebraic.entropy_bound_function (fast_growing_bounds_algebraic.entropy_bound_function s))) (fast_growing_bounds_algebraic.entropy_bound_function (fast_growing_bounds_algebraic.entropy_bound_function s)) ∧
      fast_growing_bounds_algebraic.bounded_degree_with_algebraic_independence L J₀ θ Γ fun b => fast_growing_bounds_algebraic.entropy_bound_function^[12] (b + s)

def pure_shimura_any_model_bounds_pure_shimura_structures : Prop := fast_growing_bounds_algebraic.holds_free_lattice_evaluation fun {n} L J₀ M s => ∀ Γ, fast_growing_bounds_algebraic.witt_eval2_map_commute L J₀ Γ s →
  ∀ (r : ℕ) (θ : Fin r → almost_complex_lattice_automorphic.period_domain_seminorm_axiom_bundle L J₀ → ℂ) ζ, fast_growing_bounds_algebraic.zeta_separation_structure L J₀ θ (Γ ⊓ fast_growing_bounds_algebraic.tag_of L J₀ M) s ζ → ∃ ξ,
    fast_growing_bounds_algebraic.zeta_separation_structure L J₀ θ (Γ ⊓ fast_growing_bounds_algebraic.tag_of L J₀ M) (fast_growing_bounds_algebraic.entropy_bound_function s) ξ ∧
      fast_growing_bounds_algebraic.field_degree_height_bound L J₀ θ Γ ξ (fast_growing_bounds_algebraic.saturation_set n (fast_growing_bounds_algebraic.entropy_bound_function (fast_growing_bounds_algebraic.entropy_bound_function s))) (fast_growing_bounds_algebraic.entropy_bound_function (fast_growing_bounds_algebraic.entropy_bound_function s)) ∧
      fast_growing_bounds_algebraic.bounded_degree_with_algebraic_independence L J₀ θ Γ fun b => fast_growing_bounds_algebraic.entropy_bound_function^[12] (b + s)

theorem pure_model_heights_from_hypothesis (h : fast_growing_bounds_algebraic.main_hypothesis_statement_fast_growing_bounds_algebraic) : pure_shimura_model_heights_pure_shimura_structures := fun n L J₀ M s a b c d e Γ i => by
  obtain ⟨r, θ, ζ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i
  exact ⟨r, θ, ζ, m, u, v⟩

theorem pure_any_model_bounds_from_hypothesis (h : fast_growing_bounds_algebraic.prop_fast_growing_bounds_algebraic) : pure_shimura_any_model_bounds_pure_shimura_structures := fun n L J₀ M s a b c d e Γ i r θ ζ g => by
  obtain ⟨ξ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i r θ ζ g
  exact ⟨ξ, m, u, v⟩

theorem pure_shimura_bounds_iff_model_heights : ZilberPinkHeights.PureShimuraBounds.ModelHeights ↔ pure_shimura_model_heights_pure_shimura_structures :=
  ⟨fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (tuple_to_lie_lattice L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body (tuple_to_lie_lattice L) J₀ Γ θ M s ζ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body L J₀ Γ θ M s ζ).mpr m⟩⟩

theorem pure_shimura_bounds_iff_any_model_bounds : ZilberPinkHeights.PureShimuraBounds.AnyModelBounds ↔ pure_shimura_any_model_bounds_pure_shimura_structures :=
  ⟨fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (tuple_to_lie_lattice L) J₀ M s a b c d e Γ i r θ ζ ((make_system (tuple_to_lie_lattice L) J₀ _ θ s ζ).mpr g)
    exact ⟨ξ, (body (tuple_to_lie_lattice L) J₀ Γ θ M s ξ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i r θ ζ ((make_system L J₀ _ θ s ζ).mp g)
    exact ⟨ξ, (body L J₀ Γ θ M s ξ).mpr m⟩⟩

theorem extended_siegel_domain : ZilberPinkHeights.MixedShimuraBounds.Models.Heights ↔ diophantine_approximation_bounds_7.Q.measure_minkowski_constructions :=
  ⟨fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (tuple_to_mixed_shimura_datum D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (model_conditions_iff_quotient_conditions (tuple_to_mixed_shimura_datum D) μ₀ Λ θ N s).mp m⟩,
   fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (toD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (model_conditions_iff_quotient_conditions D μ₀ Λ θ N s).mpr m⟩⟩

theorem iff : ZilberPinkHeights.Statement ↔ pure_shimura_model_heights_pure_shimura_structures ∧ pure_shimura_any_model_bounds_pure_shimura_structures ∧ diophantine_approximation_bounds_7.Q.measure_minkowski_constructions :=
  and_congr pure_shimura_bounds_iff_model_heights (and_congr pure_shimura_bounds_iff_any_model_bounds extended_siegel_domain)

theorem of (a : fast_growing_bounds_algebraic.main_hypothesis_statement_fast_growing_bounds_algebraic) (b : fast_growing_bounds_algebraic.prop_fast_growing_bounds_algebraic) (c : diophantine_approximation_bounds_7.Q.measure_minkowski_constructions) : ZilberPinkHeights.Statement :=
  iff.mpr ⟨pure_model_heights_from_hypothesis a, pure_any_model_bounds_from_hypothesis b, c⟩

end pure_shimura_structures
