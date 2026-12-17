import Proofs.tower_equidistribution_conjectures
import Proofs.idempotent_support_lattice
import Proofs.algebra_extension_graded

open MeasureTheory
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2 entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ}

private def level_set_of_degree_map (P : sieve_parameter_conditions) (D : ℕ) (H : Set (B → ℕ)) : Set (growth_parameters B) :=
  {ω | ∃ h ∈ H, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β}

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem digit_function_exists (P : sieve_parameter_conditions) (D : ℕ) {ω : growth_parameters B} (hω : ω ∈ P.band_bounded_set) :
    ∃ h : B → ℕ, ∀ β, main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β = h β := by
  refine ⟨fun β => (main_structure_unitary_approximation_setup.floor_difference (p := p) P D ω β).toNat, fun β => ?_⟩
  have boolean_component_weight := (hω.1 β).2
  have hx := (hω.2 β).1
  simp only [psi_beta] at boolean_component_weight
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  simp only [main_structure_unitary_approximation_setup.floor_difference]
  omega

private theorem evaluation_in_sigma_algebra (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) {E : Set (growth_parameters B)}
    (hE : MeasurableSet E) :
    X.e E ∈ stabilizer_subalgebra_unitary_approximation_setup (X.kernel_sub P) (X.M P) :=
  ⟨(X.measure_axioms.2.2.2.2 _).1 (X.C.cell_is_decomposable P.measurableSet_P_band_measure_sets_2) E hE,
    (X.measure_axioms.2.2.2.2 _).1 (X.C.cell_is_decomposable (P.measurableSet_P_band_measure_sets_2.diff P.measurableSet_P_band_measure_sets_5)) E hE⟩

private def evaluation_as_measure_class (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) (E : Set (growth_parameters B)) : (X.omega_construction P).tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  algebra_extension_graded.base_tag_true (X.le_M P) (X.e E)

private theorem evaluation_cell_decomposition (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) {E : Set (growth_parameters B)}
    (hE : MeasurableSet E) :
    Sub.map_algEndo (evaluation_as_measure_class X P E) ⊤ = X.alg_ev_map P (X.C.cell (E ∩ P.lower_bound_set)) := by
  have hM : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) := P.measurableSet_P_band_measure_sets_2
  have cut : (X.M P).map_algEndo (X.e E) = X.C.cell (E ∩ P.lower_bound_set) := by
    rw [main_structure_unitary_approximation_setup.M, ← X.measure_axioms.2.2.2.1 P.lower_bound_set hM, ← Sub.map_algEndo_mul, ← X.measure_axioms.2.1 E P.lower_bound_set hE hM,
      X.measure_axioms.2.2.2.1 _ (hE.inter hM)]
  rw [← algebra_extension_graded.map_a_is_top (X.le_M P), evaluation_as_measure_class,
    algebra_extension_graded.map_comap_commute (evaluation_in_sigma_algebra X P hE) le_rfl, cut]

private theorem conditional_measure_le_total (X : main_structure_unitary_approximation_setup p Ω j κ) (P : sieve_parameter_conditions) {S : Ω.Sub Unit}
    (hS : X.C.is_orthogonal_at_level S) {E : Set (growth_parameters B)} (hE : MeasurableSet E) :
    (X.alg_ev_map P S).map_algEndo (evaluation_as_measure_class X P E) ≤ X.alg_ev_map P S := by
  have hM : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) := P.measurableSet_P_band_measure_sets_2
  have key : ∀ T : Ω.Sub Unit, X.C.is_orthogonal_at_level T → T.map_algEndo (X.e E) ≤ T := fun T hT =>
    (X.measure_axioms.2.2.2.2 T).1 hT E hE
  have hMk : (X.M P).map_algEndo (X.e E) ≤ X.M P := key _ (X.C.cell_is_decomposable hM)
  have h_field_le : (X.kernel_sub P).map_algEndo (X.e E) ≤ X.kernel_sub P :=
    key _ (X.C.cell_is_decomposable (hM.diff P.measurableSet_P_band_measure_sets_5))
  have hSM : (S ⊓ X.M P).map_algEndo (X.e E) ≤ S ⊓ X.M P :=
    le_inf ((submodule_rank_support.sub_map_le_of_le _ inf_le_left).trans (key S hS))
      ((submodule_rank_support.sub_map_le_of_le _ inf_le_right).trans hMk)
  rw [main_structure_unitary_approximation_setup.alg_ev_map, ← algebra_extension_graded.map_meet_join_eq (X.le_M P) S, evaluation_as_measure_class,
    algebra_extension_graded.map_comap_commute (evaluation_in_sigma_algebra X P hE) (sup_le inf_le_right (X.le_M P))]
  exact (quotient_subspace_map (X.le_M P) Unit).mono
    ((Sub.gc_map_comap_algEndo (X.e E)).l_sup.trans_le (sup_le_sup hSM h_field_le))

theorem measure_consistency_conjecture_power_of_two_bounds_2 : measure_consistency_conjecture_power_of_two_bounds_3 := by
  intro p _ B _ _ j Ω κ X P D G hG S hS i
  have hM : MeasurableSet (P.lower_bound_set : Set (growth_parameters B)) := P.measurableSet_P_band_measure_sets_2
  have hK : MeasurableSet (P.lower_bound_set \ P.band_bounded_set : Set (growth_parameters B)) := hM.diff P.measurableSet_P_band_measure_sets_5
  have not_indep_x : Measurable (main_structure_unitary_approximation_setup.floor_difference (p := p) P D : growth_parameters B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  have last_component_2 : ∀ H : Set (B → ℕ), MeasurableSet (level_set_of_degree_map (p := p) P D H) := fun H =>
    not_indep_x (MeasurableSet.of_discrete (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))
  set E := level_set_of_degree_map (p := p) P D {i}
  set F := level_set_of_degree_map (p := p) P D {i}ᶜ
  have hE : MeasurableSet E := last_component_2 _
  have hF : MeasurableSet F := last_component_2 _
  have one : evaluation_as_measure_class X P E + evaluation_as_measure_class X P Eᶜ = 1 := by
    rw [evaluation_as_measure_class, evaluation_as_measure_class,
      ← algebra_extension_graded.mulVec_add_2 (evaluation_in_sigma_algebra X P hE) (evaluation_in_sigma_algebra X P hE.compl),
      ← X.measure_axioms.2.2.1 _ _ hE hE.compl disjoint_compl_right, Set.union_compl_self, X.measure_axioms.1,
      algebra_extension_graded.mulVec_one_x]
  have h_alg_endo_bound : Sub.map_algEndo (evaluation_as_measure_class X P E) ⊤ ≤ G.sub_2 {i} := by
    rw [evaluation_cell_decomposition X P hE, hG]
    exact (quotient_subspace_map (X.le_M P) Unit).mono
      (X.C.cell_monotone_ae (hE.inter hM) hE Set.inter_subset_left.eventuallyLE)
  have sub : Eᶜ ∩ P.lower_bound_set ⊆ F ∩ P.lower_bound_set ∪ P.lower_bound_set \ P.band_bounded_set := by
    rintro ω ⟨hω, h_cond⟩
    by_cases hR : ω ∈ P.band_bounded_set
    · obtain ⟨h, algebra_extension_property_valuation_approximation_main⟩ := digit_function_exists (p := p) P D hR
      refine Or.inl ⟨⟨h, fun hi => hω ⟨i, rfl, fun β => ?_⟩, algebra_extension_property_valuation_approximation_main⟩, h_cond⟩
      rw [algebra_extension_property_valuation_approximation_main β, Set.mem_singleton_iff.1 hi]
    · exact Or.inr ⟨h_cond, hR⟩
  have cells : X.C.cell (Eᶜ ∩ P.lower_bound_set) ⊓ X.M P ≤ X.C.cell F ⊓ X.M P ⊔ X.kernel_sub P := by
    rw [main_structure_unitary_approximation_setup.M, main_structure_unitary_approximation_setup.kernel_sub, ← X.C.cell_inter_inf _ _ hF hM, ← X.C.cell_additive _ _ (hF.inter hM) hK]
    exact inf_le_left.trans
      (X.C.cell_monotone_ae (hE.compl.inter hM) ((hF.inter hM).union hK) sub.eventuallyLE)
  have relation_holds_pointwise : Sub.map_algEndo (evaluation_as_measure_class X P Eᶜ) ⊤ ≤ G.sub_2 {i}ᶜ := by
    rw [evaluation_cell_decomposition X P hE.compl, hG, algebra_extension_graded.map_le_iff_le_sup]
    exact cells
  have idempotent_empty_set_is_zero : G.probability_x ∅ = 0 := by simp [orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x]
  have derivation_zero_on_adjoin_top : G.π i * evaluation_as_measure_class X P Eᶜ = 0 := by
    rw [← submodule_rank_support.sub_map_top_iff_eq_zero, ← le_bot_iff, Sub.map_algEndo_mul]
    refine (submodule_rank_support.sub_map_le_of_le _ relation_holds_pointwise).trans (le_of_eq ?_)
    rw [orthogonal_idempotent_decomposition_unitary_approximation_setup.sub_2, ← Sub.map_algEndo_mul, ← G.indicator_singleton_x, G.indicator_mul_inter, Set.inter_compl_self, idempotent_empty_set_is_zero,
      submodule_rank_support.sub_map_top_iff_eq_zero]
  have h_compl_measure_zero : G.probability_x {i}ᶜ * evaluation_as_measure_class X P E = 0 := by
    rw [← submodule_rank_support.sub_map_top_iff_eq_zero, ← le_bot_iff, Sub.map_algEndo_mul]
    refine (submodule_rank_support.sub_map_le_of_le _ h_alg_endo_bound).trans (le_of_eq ?_)
    rw [orthogonal_idempotent_decomposition_unitary_approximation_setup.sub_2, ← Sub.map_algEndo_mul, G.indicator_mul_inter, Set.compl_inter_self, idempotent_empty_set_is_zero,
      submodule_rank_support.sub_map_top_iff_eq_zero]
  have split : G.π i + G.probability_x {i}ᶜ = 1 := by
    rw [← G.indicator_singleton_x, ← G.indicator_disjoint_union disjoint_compl_right, Set.union_compl_self, G.indicator_univ_2]
  have eq : G.π i = evaluation_as_measure_class X P E :=
    calc G.π i = G.π i * (evaluation_as_measure_class X P E + evaluation_as_measure_class X P Eᶜ) := by rw [one, mul_one]
      _ = G.π i * evaluation_as_measure_class X P E := by rw [mul_add, derivation_zero_on_adjoin_top, add_zero]
      _ = (G.π i + G.probability_x {i}ᶜ) * evaluation_as_measure_class X P E := by rw [add_mul, h_compl_measure_zero, add_zero]
      _ = evaluation_as_measure_class X P E := by rw [split, one_mul]
  rw [eq]
  exact conditional_measure_le_total X P hS hE

end bounded_height_framework.power_of_two_bounds_2
