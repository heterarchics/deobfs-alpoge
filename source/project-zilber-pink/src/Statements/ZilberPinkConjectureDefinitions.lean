import Statements.ZilberPinkConjecture
import Proofs.fast_growing_bounds_algebraic_2
import Proofs.diophantine_approximation_5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace shimura_variety_tuple_representations

variable {n : ℕ}

def toL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : almost_complex_lattice_automorphic.structure_alt_jac n := ⟨L.c, L.alt, L.jac⟩
def tuple_to_lie_lattice (L : almost_complex_lattice_automorphic.structure_alt_jac n) : ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem tuple_to_lie_lattice_to_tuple_id (L : almost_complex_lattice_automorphic.structure_alt_jac n) : toL (tuple_to_lie_lattice L) = L := rfl
theorem lie_lattice_to_tuple_to_lie_lattice_id (L : ZilberPinkConjecture.PureShimura.LieLattice n) : tuple_to_lie_lattice (toL L) = L := rfl

def toD (D : ZilberPinkConjecture.MixedShimura.Datum n) : automorphic_transfer_framework.theta_structure_torus_fourier_theta_series n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def tuple_to_mixed_shimura_datum (D : automorphic_transfer_framework.theta_structure_torus_fourier_theta_series n) : ZilberPinkConjecture.MixedShimura.Datum n := ⟨tuple_to_lie_lattice D.L, D.w, D.u, D.deg, D.exists_commute, D.low⟩
theorem tuple_to_mixed_shimura_datum_to_tuple_id (D : automorphic_transfer_framework.theta_structure_torus_fourier_theta_series n) : toD (tuple_to_mixed_shimura_datum D) = D := rfl
theorem mixed_shimura_datum_extended_roundtrip (D : ZilberPinkConjecture.MixedShimura.Datum n) : tuple_to_mixed_shimura_datum (toD D) = D := rfl

section pure
variable (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem special_mu_set : ZilberPinkConjecture.PureShimura.periodPoints L = almost_complex_lattice_automorphic.special_mu_set (toL L) := rfl
theorem dom : ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ = almost_complex_lattice_automorphic.affine_set (toL L) J₀ := rfl
theorem good_dim : ZilberPinkConjecture.PureShimura.complexDimension L J₀ = almost_complex_lattice_automorphic.good_dim (toL L) J₀ := rfl
theorem arithmetic_via_tuple : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ = almost_complex_lattice_automorphic.galois_scheme_definitions (toL L) J₀ Γ := rfl
theorem witt_vector_algebra_map : ZilberPinkConjecture.PureShimura.Special L J₀ Γ = almost_complex_lattice_automorphic.schneider_transcendence_height (toL L) J₀ Γ := rfl
theorem is_form_eq_base : ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ = almost_complex_lattice_automorphic.modular_form_structure (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkConjecture.PureShimura.Closed L J₀ Γ = almost_complex_lattice_automorphic.ring_like_structure_on_relation (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Closed almost_complex_lattice_automorphic.ring_like_structure_on_relation
  rewrite [is_form_eq_base L J₀ Γ]
  exact rfl

theorem subvariety_eq_base : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ = almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Subvariety almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkConjecture.PureShimura.chains L J₀ Γ = almost_complex_lattice_automorphic.irreducible_chain_indices (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.chains almost_complex_lattice_automorphic.irreducible_chain_indices
  rewrite [subvariety_eq_base L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ = almost_complex_lattice_automorphic.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.krullDimension almost_complex_lattice_automorphic.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkConjecture.PureShimura.defect L J₀ Γ = almost_complex_lattice_automorphic.codimension_irreducible_component_dimension_3 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.defect almost_complex_lattice_automorphic.codimension_irreducible_component_dimension_3
  rewrite [witt_vector_algebra_map L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem optimal_eq_base : ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ = almost_complex_lattice_automorphic.is_maximal_irreducible_in (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.PureShimura.Optimal almost_complex_lattice_automorphic.is_maximal_irreducible_in
  rewrite [subvariety_eq_base L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem pure_shimura_atypical_eq : ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ = almost_complex_lattice_automorphic.defect_condition (toL L) J₀ Γ := by
  funext S V W
  unfold ZilberPinkConjecture.PureShimura.Atypical almost_complex_lattice_automorphic.defect_condition
  rewrite [witt_vector_algebra_map L J₀ Γ, subvariety_eq_base L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem pure_shimura_atypical_finite_eq : ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ = almost_complex_lattice_automorphic.finite_cover_exists_irreducible_component_dimension_3 (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.AtypFinite almost_complex_lattice_automorphic.finite_cover_exists_irreducible_component_dimension_3
  rewrite [witt_vector_algebra_map L J₀ Γ, subvariety_eq_base L J₀ Γ, pure_shimura_atypical_eq L J₀ Γ]
  exact rfl

theorem sound : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ = almost_complex_lattice_automorphic.structural_properties (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.WellDefined almost_complex_lattice_automorphic.structural_properties
  rewrite [witt_vector_algebra_map L J₀ Γ, subvariety_eq_base L J₀ Γ, chains L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkConjecture.PureShimuraBounds.Comp L J₀ Γ = fast_growing_bounds_algebraic.supported_on_finset (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.PureShimuraBounds.Comp fast_growing_bounds_algebraic.supported_on_finset
  rewrite [subvariety_eq_base L J₀ Γ]
  exact rfl

theorem cut : ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight L J₀ Γ = fast_growing_bounds_algebraic.involutive_structure (toL L) J₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight fast_growing_bounds_algebraic.involutive_structure
  rewrite [is_form_eq_base L J₀ Γ]
  exact rfl

theorem pure_shimura_bounds_optimal_bound_eq : ZilberPinkConjecture.PureShimuraBounds.OptimalBound L J₀ Γ = fast_growing_bounds_algebraic.bounded_finiteness_of_irreducible_components (toL L) J₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.PureShimuraBounds.OptimalBound fast_growing_bounds_algebraic.bounded_finiteness_of_irreducible_components
  rewrite [closed L J₀ Γ, cut L J₀ Γ, optimal_eq_base L J₀ Γ, comp L J₀ Γ]
  exact rfl

theorem pure_shimura_conjunction_eq :
    (ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ ∧
      (∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V → {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ) =
    (almost_complex_lattice_automorphic.structural_properties (toL L) J₀ Γ ∧
      (∀ V, almost_complex_lattice_automorphic.is_irreducible_component_irreducible_component_dimension_3 (toL L) J₀ Γ V → {W | almost_complex_lattice_automorphic.is_maximal_irreducible_in (toL L) J₀ Γ V W}.Finite) ∧
        almost_complex_lattice_automorphic.finite_cover_exists_irreducible_component_dimension_3 (toL L) J₀ Γ) := by
  rewrite [sound L J₀ Γ, subvariety_eq_base L J₀ Γ, optimal_eq_base L J₀ Γ, pure_shimura_atypical_finite_eq L J₀ Γ]
  exact rfl

end pure

theorem closed_subvarieties_eq_reference : @ZilberPinkConjecture.OptimalSubvarieties.Closed = @theta_series_lie_algebra.ring_like_structure_on_relation := rfl
theorem subvariety_eq_reference : @ZilberPinkConjecture.OptimalSubvarieties.Subvariety = @theta_series_lie_algebra.is_irreducible_component_irreducible_component_dimension_3 := rfl
theorem optimal_eq_reference : @ZilberPinkConjecture.OptimalSubvarieties.Optimal = @theta_series_lie_algebra.is_maximal_irreducible_in := rfl
theorem optimal_subvarieties_zilber_pink_holds_field_equals_definition : @ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds = @theta_series_lie_algebra.small_leading_coefficient := rfl

section extended_siegel_domain
variable (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem period_points_eq_reference : ZilberPinkConjecture.MixedShimura.periodPoints D = automorphic_transfer_framework.special_mu_set (toD D) := rfl
theorem hermitian_domain_eq_reference : ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ = automorphic_transfer_framework.affine_set (toD D) μ₀ := rfl
theorem complex_dimension_eq_reference : ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ = automorphic_transfer_framework.good_dim (toD D) μ₀ := rfl
theorem arithmetic_eq_reference : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ = automorphic_transfer_framework.galois_scheme_definitions (toD D) μ₀ Γ := rfl
theorem special_eq_reference : ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ = automorphic_transfer_framework.schneider_transcendence_height (toD D) μ₀ Γ := rfl
theorem is_form_eq_reference : ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ = automorphic_transfer_framework.modular_form_structure (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem forms_eq_reference : ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ = automorphic_transfer_framework.eval_family_on_support (toD D) μ₀ Γ := by
  unfold ZilberPinkConjecture.MixedShimura.forms automorphic_transfer_framework.eval_family_on_support
  rewrite [is_form_eq_reference D μ₀ Γ]
  exact rfl

theorem mixed_shimura_bounds_forms_le_eq : ZilberPinkConjecture.MixedShimuraBounds.formsLe D μ₀ Γ = diophantine_approximation_bounds_7.approximation_class_diophantine_approximation_bounds_8 (toD D) μ₀ Γ := by
  funext δ
  unfold ZilberPinkConjecture.MixedShimuraBounds.formsLe diophantine_approximation_bounds_7.approximation_class_diophantine_approximation_bounds_8
  rewrite [is_form_eq_reference D μ₀ Γ]
  exact rfl

theorem mixed_shimura_bounds_cut_out_in_weight_eq : ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight D μ₀ Γ = diophantine_approximation_bounds_7.involutive_structure (toD D) μ₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight diophantine_approximation_bounds_7.involutive_structure
  rewrite [mixed_shimura_bounds_forms_le_eq D μ₀ Γ]
  exact rfl

theorem optimal_within_eq_reference : ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ₀ Γ = diophantine_approximation_bounds_7.good_pair_relation (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin diophantine_approximation_bounds_7.good_pair_relation
  rewrite [forms_eq_reference D μ₀ Γ]
  exact rfl

theorem mixed_shimura_bounds_comp_eq : ZilberPinkConjecture.MixedShimuraBounds.Comp D μ₀ Γ = diophantine_approximation_bounds_7.supported_on_finset (toD D) μ₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.MixedShimuraBounds.Comp diophantine_approximation_bounds_7.supported_on_finset
  rewrite [forms_eq_reference D μ₀ Γ]
  exact rfl

theorem mixed_shimura_bounds_optimal_bound_eq : ZilberPinkConjecture.MixedShimuraBounds.OptimalBound D μ₀ Γ = diophantine_approximation_bounds_7.bounded_finiteness_of_irreducible_components (toD D) μ₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalBound diophantine_approximation_bounds_7.bounded_finiteness_of_irreducible_components
  rewrite [forms_eq_reference D μ₀ Γ, mixed_shimura_bounds_cut_out_in_weight_eq D μ₀ Γ, optimal_within_eq_reference D μ₀ Γ, mixed_shimura_bounds_comp_eq D μ₀ Γ]
  exact rfl

theorem model_conditions_iff_quotient_conditions :
    ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) =
    theta_series_lie_algebra.small_leading_coefficient (automorphic_transfer_framework.affine_set (toD D) μ₀) (automorphic_transfer_framework.eval_family_on_support (toD D) μ₀ Γ) (automorphic_transfer_framework.schneider_transcendence_height (toD D) μ₀ Γ) (automorphic_transfer_framework.Eqv (toD D) Γ)
      (automorphic_transfer_framework.good_dim (toD D) μ₀ - Module.finrank ℚ (toD D).u) := by
  rewrite [forms_eq_reference D μ₀ Γ, special_eq_reference D μ₀ Γ, hermitian_domain_eq_reference D μ₀, complex_dimension_eq_reference D μ₀, optimal_subvarieties_zilber_pink_holds_field_equals_definition]
  exact rfl

end extended_siegel_domain

theorem pure_shimura_zilber_pink_iff : ZilberPinkConjecture.PureShimura.ZilberPink ↔ almost_complex_lattice_automorphic.main_subgroup_property :=
  ⟨fun h n L J₀ Γ a b => (pure_shimura_conjunction_eq (tuple_to_lie_lattice L) J₀ Γ).mp (h n (tuple_to_lie_lattice L) J₀ Γ a b),
   fun h n L J₀ Γ a b => (pure_shimura_conjunction_eq L J₀ Γ).mpr (h n (toL L) J₀ Γ a b)⟩

theorem mixed_shimura_zilber_pink_iff : ZilberPinkConjecture.MixedShimura.ZilberPink ↔ automorphic_transfer_framework.main_subgroup_property :=
  ⟨fun h n D μ₀ Γ a b => (model_conditions_iff_quotient_conditions (tuple_to_mixed_shimura_datum D) μ₀ Γ).mp (h n (tuple_to_mixed_shimura_datum D) μ₀ Γ a b),
   fun h n D μ₀ Γ a b => (model_conditions_iff_quotient_conditions D μ₀ Γ).mpr (h n (toD D) μ₀ Γ a b)⟩

theorem pure_shimura_bounds_effective_bound_iff : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound ↔ fast_growing_bounds_algebraic.uniform_bounded_finiteness :=
  ⟨fun h n L J₀ Γ s a b c => (congrFun (pure_shimura_bounds_optimal_bound_eq (tuple_to_lie_lattice L) J₀ Γ) _).mp (h n (tuple_to_lie_lattice L) J₀ Γ s a b c),
   fun h n L J₀ Γ s a b c => (congrFun (pure_shimura_bounds_optimal_bound_eq L J₀ Γ) _).mpr (h n (toL L) J₀ Γ s a b c)⟩

theorem mixed_shimura_bounds_effective_bound_iff : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound ↔ diophantine_approximation_bounds_7.uniform_bounded_finiteness :=
  ⟨fun h n D μ₀ Γ s a b c => (congrFun (mixed_shimura_bounds_optimal_bound_eq (tuple_to_mixed_shimura_datum D) μ₀ Γ) _).mp (h n (tuple_to_mixed_shimura_datum D) μ₀ Γ s a b c),
   fun h n D μ₀ Γ s a b c => (congrFun (mixed_shimura_bounds_optimal_bound_eq D μ₀ Γ) _).mpr (h n (toD D) μ₀ Γ s a b c)⟩

theorem iff : ZilberPinkConjecture.Statement ↔ almost_complex_lattice_automorphic.main_subgroup_property ∧ automorphic_transfer_framework.main_subgroup_property ∧ fast_growing_bounds_algebraic.uniform_bounded_finiteness ∧ diophantine_approximation_bounds_7.uniform_bounded_finiteness :=
  and_congr pure_shimura_zilber_pink_iff (and_congr mixed_shimura_zilber_pink_iff (and_congr pure_shimura_bounds_effective_bound_iff mixed_shimura_bounds_effective_bound_iff))

end shimura_variety_tuple_representations
