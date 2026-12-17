module
public import Proofs.filter_inner_product_bounds
public import Proofs.zeta_map_complementary_subgroups
import Proofs.low_filtration_decomposition
import Proofs.truncation_filtration

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

structure valid_encoding_structure_conditional_midpoint_protocol (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : approximation_transfer_3 p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < inner_product_module_map_teichmuller p γ γ

namespace zeta_function_structure
variable (S : zeta_function_structure D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def weight_majorant_definition (m d : ℕ) : W.M.F :=
  box_finset_sum (Finset.range d) (fun l => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m))) ⊞₂
    lam • indexed_module_construction W (variable_set_upto_n (p ^ (m + 1)) ι d)

open Classical in
def conditional_majorant_definition (N : cost_structure p m) : W.M.F :=
  if N.FG then S.canonical_lift_to_function γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ N then S.canonical_lift_to_function γ ι (N ⊓ low p m h.choose) ⊞₂ S.weight_majorant_definition γ lam ι m h.choose else 0

variable {γ lam ι} {N C : cost_structure p m} {d : ℕ}
theorem fg_s_implies_s_eq (h : N.FG) : S.conditional_majorant_definition γ lam ι N = S.canonical_lift_to_function γ ι N := ite_eq_left h

variable [W.IsDense] (ok : valid_encoding_structure_conditional_midpoint_protocol p γ lam)
include ok

open conditional_lift_independence low_filtration_decomposition

omit ok in
private theorem co_range_satisfaction_and_bound (hγ : approximation_transfer_3 p γ) (m d : ℕ) :
    is_nonpositive_on_special_set (box_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m))) ∧
      stabilizer_of_fixed_point (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (m + 1)) ι d)) (box_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m))) :=
  partial_sum_support_and_property (fun l => co_in_cone S hγ (zmod_nat_indep l) lam) d

private theorem approximation_properties (m d : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) ∧
    is_nonpositive_on_special_set (S.weight_majorant_definition γ lam ι m d) ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) (S.weight_majorant_definition γ lam ι m d) ∧
    ∀ u, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) u → lam * inner_product_form u (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (variable_set_upto_n (p ^ (m + 1)) ι d))) ≤
      inner_product_form u (S.canonical_lift_to_function γ ι (low p m d)) +
        inner_product_form u (box_finset_sum (Finset.range d) fun l => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m))) →
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.co_range_satisfaction_and_bound (lam := lam) (ι := ι) ok.pf m d
  have := free_complement_inequality (B := .identity_basis (variable_set_upto_n (p ^ (m + 1)) ι d)) ⟨cN, membership_iff_independent_family_triangular_decomposition.2 (cF.atom_in_empty_support (reindex_depends_on _))⟩
    (membership_iff_independent_family_triangular_decomposition.2 (property_holds_on_truncated_submodule S ok.pf le_rfl)) (sup_of_g_and_co_equals_scaled_module S ok.pf ok.le d)
  simpa only [weight_majorant_definition, eq_independent_family_triangular_decomposition, membership_iff_independent_family_triangular_decomposition, top_eq_of_construction] using this

theorem approximation_and_bound (m d : ℕ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) ∧ is_nonpositive_on_special_set (S.weight_majorant_definition γ lam ι m d) ∧
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) (S.weight_majorant_definition γ lam ι m d) :=
  (S.approximation_properties ok m d).imp_right fun h => h.imp_right And.left

theorem below_low_2 (h : N ≤ low p m d) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (S.canonical_lift_to_function γ ι (low p m d)) (S.weight_majorant_definition γ lam ι m d) (S.canonical_lift_to_function γ ι N) := by
  refine (S.approximation_properties ok m d).2.2.2 _ (property_holds_on_truncated_submodule S ok.pf h) ?_
  rw [dist_symm_normed_cone_structure, S.fg_pairing_eq_scalar_bot ok.pf h, S.fg_eq_scalar_mul_bot ok.pf ok.pf h, ← mul_assoc, ← weight_addition_identity_low_filtration_decomposition_2 ok.pf ok.le, add_mul]
  exact add_le_add_right (orthogonal_complement_bound_low_filtration_decomposition S ok.pf h) _

private theorem box_product_step (h : single_finsupp_probabilistic_independence_bounds d ∈ C) : S.canonical_lift_to_function γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.weight_majorant_definition γ lam ι m (d + 1) =
    S.canonical_lift_to_function γ ι (C ⊓ low p m d) ⊞₂ S.weight_majorant_definition γ lam ι m d := by
  have h_predicate_holds := co_dominates_g S ok.pf ok.le (zmod_nat_indep (ι := ι) (m := m) d)
  have f₁ := norm_bound_on_truncated_submodule (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.co_range_satisfaction_and_bound (lam := lam) (ι := ι) ok.pf m d).2
  have order_bound := property_holds_on_truncated_submodule (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have h_support_bound := (S.co_range_satisfaction_and_bound (lam := lam) (ι := ι) ok.pf m (d + 1)).2.atom_in_empty_support (reindex_depends_on _)
  have flat : independent_family_independent_family_triangular_decomposition (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) :=
    pi_conjugate_pair_of_members (Z := fun l => teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) (finset_v_l_satisfies_property _) fun l _ => co_in_cone S ok.pf (zmod_nat_indep l) lam
  have stabilizer_implies_pull := (((config_range_nonempty_closed _).1.box _ f₁ _ f₂).atom_in_empty_support (reindex_depends_on _)).mono
    ((succ_union _ d).ge.trans' Finset.subset_union_left)
  have h_mono_3 := ((indexed_set_nonempty_closed _).1.smul lam _ ((satisfies_probabilistic_independence_bounds_2 (W := W) ⟨_, reindex_depends_on _⟩).atom_in_empty_support (reindex_depends_on _))).mono
    ((succ_union (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [weight_majorant_definition, weight_majorant_definition, inf_add_assoc_with_span order_bound h_support_bound, inf_add_assoc_with_span (f₁.atom_in_empty_support (reindex_depends_on _)) (f₂.atom_in_empty_support (reindex_depends_on _)),
    low_succ_decompose h, span_decomposition_of_submodule S ok.pf inf_le_right, Finset.range_add_one, flat.good_set_insert Finset.notMem_range_self,
    (pythagorean_independent_families (v_d_indep_complement d) h_predicate_holds.phi_satisfies_property h_predicate_holds.nonpos_on_special h_predicate_holds.box h_predicate_holds.fix h_predicate_holds.fix' f₁ f₂).2.2,
    S.g_top_plus_co_eq_scaled_W ok.pf ok.le (zmod_nat_indep d), dim_v_d_eq_dim_complement, add2_comm (lam • kernel_quotient_path_construction W _), ← inf_add_assoc_with_span stabilizer_implies_pull h_mono_3, ← smul_sup_x,
    succ_union, ← outer_measure_decomposition (disjoint_singleton_2 _ d)]

private theorem box_product_stabilizes_beyond_d (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.canonical_lift_to_function γ ι (C ⊓ low p m d') ⊞₂ S.weight_majorant_definition γ lam ι m d' = S.canonical_lift_to_function γ ι (C ⊓ low p m d) ⊞₂ S.weight_majorant_definition γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.box_product_step ok (h d' hd), ih]

theorem decomposition_x (h : ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) :
    S.conditional_majorant_definition γ lam ι C = S.canonical_lift_to_function γ ι (C ⊓ low p m d) ⊞₂ S.weight_majorant_definition γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C := ⟨d, h⟩
  rw [conditional_majorant_definition, ite_eq_right (eventually_in_submodule.eventually_in_submodule_implies_not_fg (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.box_product_stabilizes_beyond_d ok ex.choose_spec (le_max_left _ d), S.box_product_stabilizes_beyond_d ok h (le_max_right _ d)]

theorem fg_satisfaction_and_bound (h : fg_or_eventually N) :
    is_nonpositive_on_special_set (S.conditional_majorant_definition γ lam ι N) ∧ ∃ d, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (variable_set_upto_n (p ^ (m + 1)) ι d) (S.conditional_majorant_definition γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := fg_iff_bounded_support.1 h
    rw [S.fg_s_implies_s_eq h]
    exact ⟨(S.lift_properties_for_fg_elements ok.pf h).1, d, property_holds_on_truncated_submodule S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨H_dominates_image, phi_satisfies_property, on⟩ := S.approximation_and_bound (ι := ι) ok m d
    rw [S.decomposition_x ok hd]
    refine ⟨?_, d, (indexed_set_nonempty_closed _).1.box _ (property_holds_on_truncated_submodule S ok.pf inf_le_right) _ on⟩
    simpa using (orthogonal_complement_add_preserves_norm H_dominates_image ⟨(S.lift_properties_for_fg_elements ok.pf (low_is_fg d)).1, _, property_holds_on_truncated_submodule S ok.pf le_rfl⟩ ⟨phi_satisfies_property, _, on⟩
      (S.lift_properties_for_fg_elements ok.pf (fg_downward_closed (low_is_fg d) inf_le_right)).1 (S.below_low_2 ok inf_le_right) 1).2

private theorem complement_sup_eq_zero (m d : ℕ) : S.weight_majorant_definition γ lam ι m d ⊞₂ S.canonical_lift_to_function γ ι (low p m d) = 0 := (S.approximation_and_bound ok m d).1.symm

private theorem below_low (h : N ≤ low p m d) :
    normed_smul_metric_space.sieve_parameter_conditions (S.weight_majorant_definition γ lam ι m d) (S.canonical_lift_to_function γ ι (low p m d)) (S.canonical_lift_to_function γ ι N) :=
  ((S.approximation_and_bound ok m d).1.mirror_eq_alternate_char.1 (S.below_low_2 ok h)).symm

private theorem pairing_below_low_formula_weighted_sum_generators_2 (h : N ≤ low p m d) : inner_product_form (S.canonical_lift_to_function γ ι N) (S.weight_majorant_definition γ lam ι m d) = -(inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥) := by
  rw [← S.fg_eq_scalar_mul_bot ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.below_low ok h)

omit ok [W.IsDense] in
private theorem fg_C_stabilization_exists (hN : N.FG) (hC : eventually_in_submodule C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C := by
  obtain ⟨d, hd⟩ := fg_iff_bounded_support.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (low_monotone_in_d_low_filtration_decomposition_2 (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem two_C_filters_cofinal {C' : cost_structure p m} (hC : eventually_in_submodule C) (hC' : eventually_in_submodule C') :
    ∃ d, (∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C) ∧ ∀ l, d ≤ l → single_finsupp_probabilistic_independence_bounds l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem mol_lattice_identity (hN : N.FG) (hC : eventually_in_submodule C) :
    S.conditional_majorant_definition γ lam ι N ⊞₂ S.conditional_majorant_definition γ lam ι C = S.conditional_majorant_definition γ lam ι (N ⊔ C) ⊞₂ S.conditional_majorant_definition γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, tail_span⟩ := fg_C_stabilization_exists hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.fg_s_implies_s_eq hN, S.fg_s_implies_s_eq (fg_downward_closed hN inf_le_left), S.decomposition_x ok tail_span,
    S.decomposition_x ok fun l hl => Submodule.mem_sup_right (tail_span l hl), sup_inf_assoc_of_le _ hd,
    ← normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (S.complement_sup_eq_zero ok m d) (S.below_low ok hd) (S.below_low ok inf_le_right),
    S.fg_sup_metric_identity ok.pf hN (fg_downward_closed (low_is_fg d) inf_le_right), inf, add2_comm (S.canonical_lift_to_function γ ι (N ⊔ _)),
    normed_smul_metric_space.sieve_parameter_conditions.shift_assoc (S.complement_sup_eq_zero ok m d) (S.below_low ok (inf_le_left.trans hd)) (S.below_low ok sup), add2_comm]

private theorem mol_lattice_identity_filters {C' : cost_structure p m} (hC : eventually_in_submodule C) (hC' : eventually_in_submodule C') :
    S.conditional_majorant_definition γ lam ι C ⊞₂ S.conditional_majorant_definition γ lam ι C' = S.conditional_majorant_definition γ lam ι (C ⊔ C') ⊞₂ S.conditional_majorant_definition γ lam ι (C ⊓ C') := by
  obtain ⟨d, tail_span, in_submodule⟩ := two_C_filters_cofinal hC hC'
  have H_dominates_image := S.complement_sup_eq_zero (ι := ι) ok m d
  have two : ∀ {A A' : cost_structure p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.canonical_lift_to_function γ ι A ⊞₂ S.weight_majorant_definition γ lam ι m d) ⊞₂ (S.canonical_lift_to_function γ ι A' ⊞₂ S.weight_majorant_definition γ lam ι m d) =
        (S.canonical_lift_to_function γ ι A ⊞₂ S.canonical_lift_to_function γ ι A') ⊞₂ (S.weight_majorant_definition γ lam ι m d ⊞₂ S.weight_majorant_definition γ lam ι m d) := fun hA hA' =>
    (coordinate_projection_support.bilinear_cross_swap H_dominates_image H_dominates_image (S.below_low ok hA) (S.below_low ok hA') (S.below_low ok hA) (S.below_low ok hA')
      (zero_mem_congruence_set H_dominates_image)).symm
  rw [S.decomposition_x ok tail_span, S.decomposition_x ok in_submodule, S.decomposition_x ok fun l hl => Submodule.mem_sup_left (tail_span l hl),
    S.decomposition_x ok fun l hl => Submodule.mem_inf.2 ⟨tail_span l hl, in_submodule l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, low_distrib_over_sup tail_span in_submodule, inf_inf_distrib_right,
    S.fg_sup_metric_identity ok.pf (fg_downward_closed (low_is_fg d) inf_le_right) (fg_downward_closed (low_is_fg d) inf_le_right)]

private theorem pairing_self_intersection_formula (hN : N.FG) (hC : eventually_in_submodule C) :
    inner_product_form (S.conditional_majorant_definition γ lam ι N) (S.conditional_majorant_definition γ lam ι C) = -(inner_product_module_map_teichmuller p γ γ * log_relative_index N C) := by
  obtain ⟨d, hd, tail_span⟩ := fg_C_stabilization_exists hN hC
  rw [S.fg_s_implies_s_eq hN, S.decomposition_x ok tail_span,
    normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right (S.complement_sup_eq_zero ok m d) (S.below_low ok inf_le_right) (S.below_low ok hd), S.pairing_below_low_formula_weighted_sum_generators_2 ok hd,
    S.fg_distance_formula ok.pf hN (fg_downward_closed (low_is_fg d) inf_le_right), fg_subtraction_formula hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem pairing_two_elements_formula {C' : cost_structure p m} (hC : eventually_in_submodule C) (hC' : eventually_in_submodule C') :
    inner_product_form (S.conditional_majorant_definition γ lam ι C) (S.conditional_majorant_definition γ lam ι C') = inner_product_module_map_teichmuller p γ γ * log_relative_index ⊤ (C ⊔ C') := by
  obtain ⟨d, tail_span, in_submodule⟩ := two_C_filters_cofinal hC hC'
  have H_dominates_image := S.complement_sup_eq_zero (ι := ι) ok m d
  have fg : ∀ A : cost_structure p m, (A ⊓ low p m d).FG := fun _ => fg_downward_closed (low_is_fg d) inf_le_right
  have par : ∀ A : cost_structure p m, normed_smul_metric_space.sieve_parameter_conditions (S.weight_majorant_definition γ lam ι m d) (S.canonical_lift_to_function γ ι (low p m d)) (S.canonical_lift_to_function γ ι (A ⊓ low p m d)) :=
    fun _ => S.below_low ok inf_le_right
  have self : inner_product_form (S.weight_majorant_definition γ lam ι m d) (S.weight_majorant_definition γ lam ι m d) = inner_product_module_map_teichmuller p γ γ * log_relative_index (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (zero_mem_congruence_set H_dominates_image), dist_symm_normed_cone_structure, S.pairing_below_low_formula_weighted_sum_generators_2 ok le_rfl, neg_neg]
  rw [S.decomposition_x ok tail_span, S.decomposition_x ok in_submodule, normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right H_dominates_image (par C') ((par C).box H_dominates_image (zero_mem_congruence_set H_dominates_image)),
    dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (_ ⊞₂ _), normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right H_dominates_image (par C) (par C'), normed_smul_metric_space.sieve_parameter_conditions.inner_add_le_right H_dominates_image (par C) (zero_mem_congruence_set H_dominates_image),
    self, dist_symm_normed_cone_structure (S.weight_majorant_definition γ lam ι m d), S.pairing_below_low_formula_weighted_sum_generators_2 ok inf_le_right, S.pairing_below_low_formula_weighted_sum_generators_2 ok inf_le_right,
    S.fg_distance_formula ok.pf (fg C') (fg C), top_subtraction_formula fun l hl => Submodule.mem_sup_left (tail_span l hl), low_distrib_over_sup tail_span in_submodule,
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (distance_modular_law (fg C) (fg C'))]
  ring

theorem mass_instance_construction : zeta_modular_properties m (inner_product_module_map_teichmuller p γ γ) (S.conditional_majorant_definition γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.fg_s_implies_s_eq Submodule.fg_bot).trans (S.lift_of_bottom_is_zero ok.pf)
  top := by
    rw [S.decomposition_x ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.approximation_and_bound ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.fg_s_implies_s_eq hN, S.fg_s_implies_s_eq hN', S.fg_s_implies_s_eq (hN.sup hN'), S.fg_s_implies_s_eq (fg_downward_closed hN inf_le_left), S.fg_sup_metric_identity ok.pf hN hN']
    · exact S.mol_lattice_identity ok hN hN'
    · rw [add2_comm, sup_comm, inf_comm, S.mol_lattice_identity ok hN' hN]
    · exact S.mol_lattice_identity_filters ok hN hN'
  inner_product_formula N N' hN hN' := by rw [S.fg_s_implies_s_eq hN, S.fg_s_implies_s_eq hN', S.fg_distance_formula ok.pf hN hN']
  pairing_self_intersection_formula N C hN hC := S.pairing_self_intersection_formula ok hN hC
  pairing_two_elements_formula C C' hC hC' := S.pairing_two_elements_formula ok hC hC'

end zeta_function_structure
end entropy_decomposition_determinant.module_map_teichmuller
