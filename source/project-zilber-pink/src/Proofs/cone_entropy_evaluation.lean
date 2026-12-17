module
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_eval_invariance
public import Proofs.cone_independence_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] (η : linear_recurrence_and_polynomial_bounds p W.M) (s : OnePoint (positive_valuation_set p))

theorem cone_eval_invariant_under_symmetry {g : equiv_relabeling_as_monodromy_matrix} (hg : ∀ s', g • η.box_sum_over_finite_set s' = η.box_sum_over_finite_set s') (z : W.M.F) :
    martingale_type_via_monotone_linear_growth.derivation_image s (g • z) η = martingale_type_via_monotone_linear_growth.derivation_image s z η :=
  cone_eval_invariant_under_stabilizer η s hg z

theorem cone_entropy_nonneg {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : saturation_set → Δ} (hT : Loc T) (hη : ∀ s', stabilizer_of_coloring T (η.box_sum_over_finite_set s'))
    {R : (saturation_set → Γ) → W.M.F} (hR : eqv_and_measurable_structure R) (h_matrix_eq : Le R R) {E : saturation_set → Γ} (hE : proper_analytic_action_data E) :
    0 ≤ fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (R E)) η := by
  haveI : Infinite (OnePoint (positive_valuation_set p)) :=
    Infinite.of_injective (fun x : positive_valuation_set p => (x : OnePoint (positive_valuation_set p))) OnePoint.coe_injective
  refine ge_of_tendsto (martingale_type_via_monotone_linear_growth.projection_tendsto (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (R E)) η) (Filter.Eventually.of_forall fun s' => ?_)
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity]
  exact nonneg_pairing_probabilistic_independence_bounds_3 hR h_matrix_eq hE ((hη s').coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hT)

theorem cone_eval_le_conditional {Δ : Type} {T : saturation_set → Δ} (hT : Loc T) (hη : ∀ s', stabilizer_of_coloring T (η.box_sum_over_finite_set s')) {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u) :
    martingale_type_via_monotone_linear_growth.derivation_image s u η ≤ martingale_type_via_monotone_linear_growth.derivation_image s (preserves_truncation T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have not_indep_x : DependsOn (pair_height_add T (coordinate_projection_probabilistic_independence_bounds I₂)) ((I₁ ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro x y hxy
    show (T x, coordinate_projection_probabilistic_independence_bounds I₂ x) = (T y, coordinate_projection_probabilistic_independence_bounds I₂ y)
    refine Prod.ext (hI₁ fun i hi => hxy i ?_) (funext fun i => hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h => congrArg Prod.snd h).indep_implies_determined not_indep_x
  have h_depends_on_5 : DependsOn T ((I₁ ∪ I₂ : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact cone_eval_monotonicity η s h_depends_on_5 w_mem fun g hg => cone_eval_invariant_under_symmetry η s (fun s' => hη s' g hg) u

theorem cone_eval_monotone_infiltration {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : saturation_set → Δ} (hT : Loc T) (hη : ∀ s', stabilizer_of_coloring T (η.box_sum_over_finite_set s'))
    {L : saturation_set → Γ} {Y : saturation_set → Θ} (hL : proper_analytic_action_data L) (subfield_gen_canonical_le : Indep L Y) (h_le_smul_symm : measurable_wrt L T) (h_covering_3 : measurable_wrt Y T)
    {x R : (saturation_set → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (hR : eqv_and_measurable_structure R) (hxR : eqv_and_measurable_structure fun E => x E ⊞₂ R E) (hle : Le x R)
    (h_matrix_eq : Le R R) {z' : W.M.F} (hz' : is_nonpositive_on_special_set z') (h_stabilizer_3 : stabilizer_of_coloring Y z') :
    martingale_type_via_monotone_linear_growth.derivation_image s (x L ⊞₂ z') η ≤ martingale_type_via_monotone_linear_growth.derivation_image s (R L ⊞₂ z') η := by
  have hfix : ∀ {tiling_type : Type} {Z : saturation_set → tiling_type} {u v : W.M.F}, stabilizer_of_coloring Z u → stabilizer_of_coloring Z v → stabilizer_of_coloring Z (u ⊞₂ v) :=
    fun hu boolean_component_weight => (fixed_set_of_cocycle_nonempty_closed _).1.box _ hu _ boolean_component_weight
  obtain ⟨A, hA, h_transpose_eq⟩ := integer_module_rank_bound Γ hT
  have h_log_discr_bound : measurable_wrt (pair_height_add L Y) T := fun ω ω' h => Prod.ext (h_le_smul_symm ω ω' h) (h_covering_3 ω ω' h)
  have a_jl_decomposition : Indep A L := h_transpose_eq.mono (fun _ _ h => h) h_le_smul_symm
  have poly_degree_bound : Indep (pair_height_add A L) Y := ((h_transpose_eq.mono (fun _ _ h => h) h_log_discr_bound).shift_associativity subfield_gen_canonical_le).1
  have indep_pair_add_translation : proper_analytic_action_data (pair_height_add (fun ω => L ω + -A ω) A) := (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hL, hA, a_jl_decomposition.symm⟩).add_shift fun a => -a
  have h_witness_60 : proper_analytic_action_data (fun ω => L ω + -A ω) := indep_pair_add_translation.prod_fst_x
  have hV : ∀ {u : W.M.F}, stabilizer_of_coloring A u → stabilizer_of_coloring (pair_height_add A L) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have h_approximation_4 : ∀ {u : W.M.F}, stabilizer_of_coloring L u → stabilizer_of_coloring (pair_height_add A L) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have h_stabilizer_mono : ∀ {u : W.M.F}, stabilizer_of_coloring (fun ω => L ω + -A ω) u → stabilizer_of_coloring (pair_height_add A L) u := fun h => h.mono fun ω ω' h => by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have h_indep_family_2 : ∀ {tiling_type : Type} {Z : saturation_set → tiling_type} {u : W.M.F}, measurable_wrt Z T → stabilizer_of_coloring Z u → stabilizer_of_coloring T u := fun one_point_weighted_sum_probabilistic_independence_bounds h => h.mono one_point_weighted_sum_probabilistic_independence_bounds
  have A_factorial_bound := hR.eqv.span_implies h_witness_60
  have implies_E := hR.valid_implies_well_formed _ h_witness_60
  have product_sum_eval := hR.valid_implies_well_formed _ hL
  have e1 : x L ⊞₂ R (fun ω => L ω + -A ω) = x A ⊞₂ R (fun ω => L ω + -A ω) := by
    have h := hle A (fun ω => L ω + -A ω) indep_pair_add_translation.swap
    have hsum : (fun ω => A ω + (L ω + -A ω)) = L := funext fun ω => by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω => L ω + -A ω) ⊞₂ R A := by
    have h := h_matrix_eq (fun ω => L ω + -A ω) A indep_pair_add_translation
    have hsum : (fun ω => L ω + -A ω + A ω) = L := funext fun ω => by abel
    rwa [hsum] at h
  have s1 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η s (x L ⊞₂ z') (R fun ω => L ω + -A ω)
  have p1 := cone_entropy_nonneg η hT hη hR h_matrix_eq h_witness_60
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω => L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω) := by
    rw [op_commutativity (x L) z', ← (dist_add_indep_eq poly_degree_bound.symm hz' h_stabilizer_3 (h_approximation_4 (hx.eqv.span_implies hL)) (h_stabilizer_mono A_factorial_bound)).2, e1]
  have s2 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η s (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) (R A)
  have p2 := cone_entropy_nonneg η hT hη hR h_matrix_eq hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (dist_add_indep_eq poly_degree_bound.symm hz' h_stabilizer_3 (hfix (hV (hx.eqv.span_implies hA)) (h_stabilizer_mono A_factorial_bound)) (hV (hR.eqv.span_implies hA))).2,
      op_commutativity (x A), ← (dist_add_indep_eq indep_pair_add_translation.indep_2 implies_E A_factorial_bound (hx.eqv.span_implies hA) (hR.eqv.span_implies hA)).2,
      op_commutativity (x A) (R A), (dist_add_indep_eq indep_pair_add_translation.indep_2 implies_E A_factorial_bound (hR.eqv.span_implies hA) (hx.eqv.span_implies hA)).2, ← e2,
      ← (dist_add_indep_eq a_jl_decomposition.symm product_sum_eval (hR.eqv.span_implies hL) (hR.eqv.span_implies hA) (hx.eqv.span_implies hA)).2,
      (dist_add_indep_eq poly_degree_bound.symm hz' h_stabilizer_3 (h_approximation_4 (hR.eqv.span_implies hL)) (hV (hfix (hR.eqv.span_implies hA) (hx.eqv.span_implies hA)))).2,
      op_commutativity (z' ⊞₂ R L), op_commutativity (R A) (x A)]
  have hu : stabilizer_of_coloring T (z' ⊞₂ R L) := hfix (h_indep_family_2 h_covering_3 h_stabilizer_3) (h_indep_family_2 h_le_smul_symm (hR.eqv.span_implies hL))
  have h_loc_2 : Loc (pair_height_add A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h => Prod.ext (h₁ fun i hi => h i ?_) (h₂ fun i hi => h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, stabilizer_of_coloring A u → stabilizer_of_coloring (pair_height_add A T) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, stabilizer_of_coloring T u → stabilizer_of_coloring (pair_height_add A T) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have det_function_exists : exists_coloring_stabilizer_probabilistic_independence_bounds_3 ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.span_implies hA)) (hsnd hu)).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer h_loc_2
  have cancellation_mod_three := cone_eval_le_conditional η s hT hη det_function_exists
  rw [projection_ignores_independent_summand h_transpose_eq (fun _ _ h => h) (hxR.valid_implies_well_formed A hA) (hxR.eqv.span_implies hA) hu,
    (show preserves_truncation T (z' ⊞₂ R L) = z' ⊞₂ R L from proj_of_mem_eq_self ((fixed_set_of_cocycle_nonempty_closed T).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed T).2) hu)] at cancellation_mod_three
  rw [r1] at s1
  rw [r2] at s2
  rw [op_commutativity (R L) z']
  linarith

theorem cone_lower_bound_via_symmetries {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : saturation_set → Γ'} {Y : saturation_set → Γ}
    {joint_eigenvector : saturation_set → Fin N → Γ} (hYW : proper_analytic_action_data (pair_height_add Y joint_eigenvector)) (h_one_le_pow_10 : Indep L (pair_height_add Y joint_eigenvector)) {z : W.M.F} (hz : is_nonpositive_on_special_set z)
    (z_not_in_lattice : stabilizer_of_coloring L z) {e : (saturation_set → Γ) → W.M.F} (he : eqv_and_measurable_structure e) (c : ℝ≥0) (σ : Fin N → equiv_relabeling_as_monodromy_matrix)
    (h_sigma_f_alg_map : ∀ j, loc_action (σ j) L = L) (sigma_y_prime_eq : ∀ j, loc_action (σ j) Y = fun ω => Y ω + joint_eigenvector ω j)
    (h_sigma_eta : ∀ j s', σ j • η.box_sum_over_finite_set s' = η.box_sum_over_finite_set s') :
    martingale_type_via_monotone_linear_growth.derivation_image s (z ⊞₂ e Y) η - c * fin_sum_inclusion (gamma_condition W Y) (e Y) - p_adic_norm_formula (e Y) * dist η (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (c • gamma_condition W joint_eigenvector)) / √(N : ℝ) ≤
      martingale_type_via_monotone_linear_growth.derivation_image s z η :=
  cone_dist_bound η s hN hYW h_one_le_pow_10 hz z_not_in_lattice he c σ h_sigma_f_alg_map sigma_y_prime_eq h_sigma_eta

end additive_combinatorics_sieve.Cone
