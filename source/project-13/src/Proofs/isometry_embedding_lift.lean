import Proofs.witt_vector_frobenius_8
import Proofs.witt_frobenius_iterate
import Proofs.witt_vector_row_invariance
import Proofs.matrix_row_update_split
import Proofs.witt_vector_frobenius
import Proofs.witt_vector_frobenius_7
import Proofs.shifted_submodule_measure
import Proofs.convex_comb_norm_bounds

namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski

theorem action_property_top_level : action_property :=
  full_main_result_action_property product_formula_property_holds p_adic_approximation_odd_step_holds main_result_12 witt_transfer_property_holds
      base_case_property_witt_vector_fundamentals_3
    level_induction_main_result

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle

namespace bounded_height_framework.algebraic_number_theory_minkowski

theorem fibre_transfer_hypothesis_top_level : fibre_transfer_hypothesis :=
  full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.main_result_placeholder_fiber_degree_bound_chain full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.convolution_shift_property_main full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.quadratic_form_identities_main
      full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.distance_bound_via_quadratic_form
    full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.weighted_convolution_inner_product_lower_bound full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations.distance_sum_bound_fiber_degree_bound_chain_3

end bounded_height_framework.algebraic_number_theory_minkowski

section

open Filter
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 alg_closure_zmod_p_probabilistic_independence_bounds Core)

namespace inc_property
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (c : Core W) {n : ℕ}

theorem phi_is_isometry_isometry_lift_structure_preservation : finite_strict_complete_distance.preserves_length c.φ := c.log_cubed_bound

theorem tor_commutes_with_map (N : filtration_pair c.W'.M) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (x : c.W'.M.F) :
    c.map_2 (units_to_order_iso (N.tor p D t) • x) = units_to_order_iso ((N.map (phi_is_isometry_isometry_lift_structure_preservation c)).tor p D t) • c.map_2 x := by
  rw [← N.torus_map_commutes_with_homomorphism (phi_is_isometry_isometry_lift_structure_preservation c)]
  exact map_field_element_smul_units (phi_is_isometry_isometry_lift_structure_preservation c) _ x

theorem distance_preserved_under_embedding_isometry_lift_structure_preservation {x y : c.W'.M.F} {δ : ℝ} : witt_congruence_pair (c.map_2 x) (c.map_2 y) δ ↔ witt_congruence_pair x y δ :=
  preserved_under_map_module_map_teichmuller_2 (phi_is_isometry_isometry_lift_structure_preservation c)

theorem neighborhood_maps_under_embedding (N : filtration_pair c.W'.M) {x : c.W'.M.F} (h : N.good_matrix_predicate x) :
    (N.map (phi_is_isometry_isometry_lift_structure_preservation c)).good_matrix_predicate (c.map_2 x) :=
  (probabilistic_independence_bounds.isometry_preserves_ternary_relation_iff c.φ ((phi_is_isometry_isometry_lift_structure_preservation c) Unit)).2 h

theorem relation_preserved_under_embedding_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : morphism_family_type c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → product_finite_type → ZMod (p ^ n)} {l : A} {N : filtration_pair c.W'.M} (h : tor_semi_invariance_property ζ ξ Z l N) :
    tor_semi_invariance_property (restrict_coeval c ζ) (fun Z w a => c.map_2 (ξ Z w a)) Z l (N.map (phi_is_isometry_isometry_lift_structure_preservation c)) := by
  refine ⟨fun a => neighborhood_maps_under_embedding c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← tor_commutes_with_map]
  exact (distance_preserved_under_embedding_isometry_lift_structure_preservation c).2 hD

variable [NeZero p]

theorem relation_preserved_under_map_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : morphism_family_type c.W' n} (h : xi_structure ζ ξ) :
    xi_structure (restrict_coeval c ζ) fun Z w a => c.map_2 (ξ Z w a) where
  base E a hE := congrArg c.map_2 (h.base E a hE)
  pull Z L w a morphism_evaluation_at_points hL hw := congrArg c.map_2 (h.pull Z L w a morphism_evaluation_at_points hL hw)
  r_equivariance_under_sl2z Z w a g morphism_evaluation_at_points hw := (c.map_preserves_group_smul g _).symm.trans (congrArg c.map_2 (h.r_equivariance_under_sl2z Z w a g morphism_evaluation_at_points hw))
  congr Z w w' a morphism_evaluation_at_points hw hd := congrArg c.map_2 (h.congr Z w w' a morphism_evaluation_at_points hw hd)
  normalized_weyl_element Z l morphism_evaluation_at_points := by
    obtain ⟨_, hN⟩ := h.normalized_weyl_element Z l morphism_evaluation_at_points
    exact ⟨_, relation_preserved_under_embedding_isometry_lift_structure_preservation c hN⟩
  exists_independent_single_family := by
    intro _ B _ _ _ _ Z Z' morphism_evaluation_at_points hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.exists_independent_single_family (B := B) Z Z' morphism_evaluation_at_points hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, relation_preserved_under_embedding_isometry_lift_structure_preservation c k, relation_preserved_under_embedding_isometry_lift_structure_preservation c k'⟩
  shear_map E a α γ i χ ne hE hl := congrArg c.map_2 (h.shear_map E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem comp_homomorphism_commutes {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom c.W'.M.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length φ)
    (x : Ω.F) :
    finite_strict_complete_distance.cone_maps_to_cone (c.φ.comp φ) (h.comp (phi_is_isometry_isometry_lift_structure_preservation c) Unit) x = c.map_2 (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x) :=
        step_function_structure_entropy_decomposition_determinant.ext rfl

def lift_data {ζ : greedy_basis_inductive c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → product_finite_type → ZMod (p ^ n)}
    (b : multi_block_zeta_structure ζ κ j E) : multi_block_zeta_structure (restrict_coeval c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  log_cubed_bound β := (b.log_cubed_bound β).comp (phi_is_isometry_isometry_lift_structure_preservation c)
  greedy_orthogonal_outside β β' N N' ne hN hN' := by
    rw [comp_homomorphism_commutes c (b.log_cubed_bound β), comp_homomorphism_commutes c (b.log_cubed_bound β'), (c.map_preserves_gram_and_norm _ _).1,
        b.greedy_orthogonal_outside β β' N N' ne hN hN']
  h_index_le_j β y i hi := by rw [comp_homomorphism_commutes c (b.log_cubed_bound β), b.h_index_le_j β y i hi]; rfl
  pair_element_is_X β i hi := by rw [comp_homomorphism_commutes c (b.log_cubed_bound β), b.pair_element_is_X β i hi]; rfl

theorem preserved_under_embedding_isometry_lift_structure_preservation {ζ : greedy_basis_inductive c.W' n} {ξ : morphism_family_type c.W' n} {κ : ℝ}
    (h : frobenius_convergence_condition ζ ξ κ) :
    frobenius_convergence_condition (restrict_coeval c ζ) (fun Z w a => c.map_2 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨lift_data c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (preserved_under_map_module_map_teichmuller_2 (phi_is_isometry_isometry_lift_structure_preservation c)).2 (hD x hx)
  rw [map_field_element_smul_units (phi_is_isometry_isometry_lift_structure_preservation c), witt_poly_commutes_hom _ _ (phi_is_isometry_isometry_lift_structure_preservation c)] at key
  exact key

end inc_property

theorem module_instance_algebraic_number_theory_minkowski : inc_property := fun _ _ _ _ c _ _ _ _ =>
  ⟨inc_property.relation_preserved_under_map_isometry_lift_structure_preservation c, inc_property.preserved_under_embedding_isometry_lift_structure_preservation c⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space probabilistic_independence_bounds

private def dense_subring_structure_construction {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}
    {n : ℕ} {η l : ℝ}
    (T : algebraic_cocycle_data D n η l) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : tower_data_probabilistic_independence_bounds W n l η where
  G := T.G
  q := T.q
  f := T.f
  S_G_at_zero_is_zero E _ := T.S_G_at_zero_is_zero E
  S_G_is := T.S_G_is
  h_le_refl j hj := T.g_monotone_in_gamma j j le_rfl hj
  g_negation_symmetry j hj E hE := by simpa using T.S_G_unit_scaling_invariant j hj (-1) E hE
  cocycle_well_defined j hj E E' _ _ := T.cocycle_well_defined j hj E E'
  g_monotone_in_gamma := T.g_bounded_by_lambda_W
  norm_moment_bound j hj E hE := ⟨(T.S_G_dense_approximation_value j hj E hE).2, canonical_submodule_pair.T_G_in_set T (by linarith [h.prime_bound]) hj hE⟩
  lift_interpolation_properties j hj α hα := by
    simpa only [canonical_submodule_pair.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  tower_eval_le_scaled j hj α hα := by
    simpa only [canonical_submodule_pair.convex_comb_distance_identity _ _ hα.1] using (T.lift_interpolation_properties j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  convex_comb_T_G_bounds _ hj _ hα _ hE := canonical_submodule_pair.convex_comb_T_G_bounds T hj h hα hE
  h_eqv_measurable := T.h_eqv_measurable
  q_satisfies_indexed_norm_entropy_fiber_3 := T.q_satisfies_indexed_norm_entropy_fiber_3
  cocycle_norm_bound := T.cocycle_norm_bound
  lifted_G_satisfies_condition := T.lifted_G_satisfies_condition
  f_eval_valuation_le_one := T.lifted_G_le_W
  norm_sq_eq_log_p := T.norm_sq_eq_log_p
  moment_bound j hj E₁ E₂ hE := (T.lift_output_integrality j hj 1 le_rfl E₁ E₂ hE).2.2.2
  p_div_congruence j hj _ _ _ _ hE hs := canonical_submodule_pair.convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.convolution_shift_compat_mod_congruence (y := modular_function_space.mul (upper_endpoint_nnreal η l) (T.G j))
      (T.cocycle_action j hj) hE hs
  truncated_statement_p7 _ hj _ hr _ _ hE := canonical_submodule_pair.truncated_statement_p7 T hj hE h.prime_bound hr
  h_nonpositive_field j hj ρ hρ E hE := ⟨(T.lift_q_distance_bound j hj ρ hρ).1.top_and_satisfy E hE,
      (T.lift_q_distance_bound j hj ρ hρ).2 E hE⟩
  prob_indep_bound_4 j hj ϱ h_kernel_cond E E' hE := by
    have line : probabilistic_independence_bounds.span_scaled_element E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [probabilistic_independence_bounds.span_scaled_element, Int.cast_natCast]
    exact line ▸ T.cocycle_shift_bound j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 h_kernel_cond) E E' hE
  truncated_statement_alpha_bound _ hj _ _ s _ _ _ hk hc hα hα₁ hE := canonical_submodule_pair.truncated_statement_alpha_bound T hj hE hk hc h hα hα₁ s
  distance_approximation_bound_convolution_shift_and_tower_norm_bounds _ hj _ _ s _ _ hk hc hE := canonical_submodule_pair.distance_approximation_bound_convolution_shift_and_tower_norm_bounds T hj hE hk hc s

section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def union_of_intervals (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, shift_join η l

private theorem union_of_sets_is_open : IsOpen (union_of_intervals η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem union_subset_of_members (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) : union_of_intervals η Λ ⊆ support_interval p :=
  Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem positive_measure_of_nonempty (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero : Λ.Nonempty) : 0 < energy_sum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) kernel_nonzero
  obtain ⟨-, eta_pos, eta_lt_quarter, q_times_H1_times_exp_le_H1_pi, -⟩ := h.par l hl
  have lo_positive_row_ops_weighted_comb : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have h_lo_lt_hi : lo η l < hi_embedding η l := by rw [lo, hi_embedding]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem bound_on_union_of_sets (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) lam where
  pf := integrable_indicator_set union_of_sets_is_open.measurableSet (union_subset_of_members hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_witness_18, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_witness_18))
  pos := (partition_sum_bounds h hl).1 ▸ positive_measure_of_nonempty h kernel_nonzero

omit [NeZero p] in
private theorem sieve_diagonal_identity (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) :
    inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) = energy_sum η Λ ∧ integral_single p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) = gap_sum η Λ :=
  ⟨(partition_sum_bounds h hl).1, (partition_sum_bounds h hl).2.1⟩

open Classical in
private theorem distance_squared_upper_bound_algebraic_number_theory_minkowski [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D) (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ)
    (L : ∀ l : Λ, step_finite_decomposition D η l) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) lam)
    (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : uniform_random_variable (fun ω α => E α ω)) :
    dist (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) n E a) (measure_minkowski_constructions.pairing_map 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * eval_option_pl_u η)) := by
  obtain ⟨-, -, of_target⟩ := partition_sum_bounds h hl
  have link : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_2 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction j.2 hE)).symm
  have steps : approximation_transfer_3 p (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) :=
      approximation_transfer_3.finsum_x fun l hl => (integrable_charfunc (hI l hl)).smul _
  rw [S.comb_equals_ideal_map_of_weighted_sum hI 𝒥 link hE a]
  exact (S.squared_distance_bound_for_ideal_maps ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left of_target (by positivity))

end Windows

open Classical in
theorem main_result_algebraic_number_theory_minkowski_3 : existence_implies_main_algebraic_number_theory_minkowski := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_2 (exists_nontrivial_element_zmod_alg_closure p) W
  obtain ⟨D⟩ := exp_tower_bound (W := c.W')
  obtain ⟨S⟩ := zeta_function_exists D hp
  have h : ∀ l ∈ Λ, probabilistic_independence_bounds.sieve_parameter_conditions p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, step_finite_decomposition D η l := fun l => (sorted_enumeration_exists (h l l.2)).some
  choose T hT using fun l : Λ => dense_truncation_existence (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := jacket_existence_for_large_prime h hd T hp ⟨h0, h4⟩
  obtain ⟨h_j, hK', e'⟩ := c.lift_jungle_with_property 𝒥 hK
  have hw : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ := ⟨h, hd⟩
  refine ⟨h_j, ⟨hK', fun kernel_nonzero hI lam is_homogeneous => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.log_cubed_bound Unit, c.g, c.F, dense_subring_structure_construction (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.map_2 (e l j E hE))⟩⟩
  have ok := bound_on_union_of_sets hw kernel_nonzero hI is_homogeneous
  obtain ⟨ξ, hξ⟩ := sc p W c D S (union_of_intervals η Λ) lam m union_of_sets_is_open (union_subset_of_members hI) ok
  obtain ⟨sum_lo_sq_times, sum_lo_times⟩ := sieve_diagonal_identity hw is_homogeneous
  have zeta := S.weighted_sum_is_homomorphism (n := m + 1) ok.pf ok.le
  rw [sum_lo_sq_times, sum_lo_times] at zeta
  rw [sum_lo_sq_times] at hξ
  refine ⟨restrict_coeval c (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller (union_of_intervals η Λ)) (m + 1)), ξ, restrict_preserves_module_map_teichmuller_2 c zeta, hξ, fun E a hE => ?_⟩
  have pairing_map : measure_minkowski_constructions.pairing_map h_j E a = c.map_2 (measure_minkowski_constructions.pairing_map 𝒥 E a) := e' _ _
  rw [pairing_map]
  exact (congrArg (· ^ 2) (c.core_map_is_isometry.dist_eq _ _)).trans_le
    (distance_squared_upper_bound_algebraic_number_theory_minkowski S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok is_homogeneous E a hE)

end bounded_height_framework.algebraic_number_theory_minkowski

end

end
