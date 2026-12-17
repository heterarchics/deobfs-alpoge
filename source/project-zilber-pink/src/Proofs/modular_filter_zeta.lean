module
public import Proofs.weighted_structure_lifting
public import Proofs.cone_map_cauchy_sequence
public import Proofs.zeta_map_lattice_span
import Proofs.teichmuller_lift_properties

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ support_interval p) {lam : ℝ≥0} (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam)
namespace zeta_measure_structure
include hU hI ok

theorem section_property_of_construction (m : ℕ) (ι : ℕ ↪ ℕ) : zeta_flatness_and_base m (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι) :=
  ⟨S.mass_lower_bound_instance ok, S.cone_image_nonempty_weighted_sum_generators_3 ok, S.cone_element_satisfies_property ok, fun g => (S.lift_to_extended_index hU hI ok g).1,
    fun g => (S.lift_to_extended_index hU hI ok g).2⟩

theorem extension_homomorphism_existence (m : ℕ) (ι : ℕ ↪ ℕ) :
    ∃ (Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)) (X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U))) (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4)
      (hφ : finite_strict_complete_distance.preserves_length φ),
      ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N :=
  module_map_teichmuller.extension_homomorphism_existence (S.section_property_of_construction hU hI ok m ι) (S.elim_tag_construction_is_admissible ok) fun l _ hj => S.exists_complement_with_bounds ok l hj

omit hU hI in
private theorem g_smul_identity {m : ℕ} (ι : ℕ ↪ ℕ) (g : equiv_relabeling_as_monodromy_matrix) {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two a i) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (loc_action g (theta_specialization ι a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _), S.constructed_object_at_coordinate_equals_G ok.pf ha hi]
  exact (S.G_satisfies_property ok.pf hi).eqv g _ (coordinate_of_element_is_polynomial (ι := ι) ha)

omit hU hI in
private theorem separated_embeddings_orthogonality {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : theta_function_properties_trace_identities_and_valuation_bounds p m}
    {N' : theta_function_properties_trace_identities_and_valuation_bounds p m'} (hN : fg_or_eventually N) (hN' : fg_or_eventually N') :
    fin_sum_inclusion (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι' N') = 0 := by
  obtain ⟨valid_implies_well_formed, d, on⟩ := S.limit_has_two_properties (ι := ι) ok hN
  obtain ⟨-, d', h_valid_index⟩ := S.limit_has_two_properties (ι := ι') ok hN'
  exact inner_disjoint_support_zero (disjoint_of_avoiding h _ _ d d') valid_implies_well_formed on h_valid_index

variable [NeZero p]

omit hU hI in
private theorem G_evaluation_via_single {m n : ℕ} (hm : m < n) {L : saturation_set → ZMod (p ^ n)}
    (hL : proper_analytic_action_data fun ω (_ : Unit) => L ω) {i : Fin n} (hi : (i : ℕ) ≤ m) :
    S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (i + 1) (truncated_composition_in_kernel p (m + 1) ∘ L) =
      S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.single_support_cone_pairing_decomposition ok.pf hL, ← S.G_up_compatibility (Nat.succ_le_succ hi) hm]

theorem fin_curry_equiv {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ)
    (E : σ × Bool → saturation_set → ZMod (p ^ n)) (hj : ∀ β, j β < n) (hE : proper_analytic_action_data fun ω α => E α ω) :
    Nonempty (multi_block_zeta_structure (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) n) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := exists_disjoint_pair hj hE
  choose Ω X φ hφ e using fun β => S.extension_homomorphism_existence hU hI ok (j β) (ι β)
  have move : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule ((W.act.hom g).comp (φ β)) ((hφ β).comp (W.log_bound_invariant g) Unit)
      ((X β).ζ N) = g • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam (ι β) N := fun β N hN => by rw [← e β N hN]; rfl
  have aeval_composition_eval_inverse : ∀ β, loc_action g (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p (j β))) = truncated_composition_in_kernel p (j β + 1) ∘ E (β, true) :=
    fun β => by rw [theta_specialization, eval_single_probabilistic_independence_bounds]; exact hg β true
  refine ⟨⟨Ω, X, fun β => (W.act.hom g).comp (φ β), fun β => (hφ β).comp (W.log_bound_invariant g),
    fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [move β N hN, move β' N' hN', smul_preserves_distance]
    exact S.separated_embeddings_orthogonality ok (fun l l' h => ne (sep β β' l l' h)) hN hN'
  · rw [move β _ (.inl (is_fg_module_map_teichmuller_3 _ _)), S.g_smul_identity ok _ g (teichmuller_lift_add_smul _) (Nat.succ_le_succ hi),
      ← S.G_evaluation_via_single ok (hj β) (linear_combination_preserves_property_module_map_teichmuller hE β y) hi]
    refine congrArg _ (funext fun ω => ?_)
    have h0 := congrFun (hg β false) ω
    have h1 := congrFun (hg β true) ω
    simp only [theta_specialization, binary_form_additive, eval_smul_probabilistic_independence_bounds_3, eval_single_probabilistic_independence_bounds, loc_action, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Bool.toNat_false, Bool.toNat_true] at h0 h1 ⊢
    rw [reduction_additive (hj β), residue_map_multiplicative_valuation_subring_residue_4 (hj β), h0, h1]
  · rw [move β _ (.inl (is_fg_module_map_teichmuller_3 _ _)), S.g_smul_identity ok _ g teichmuller_lift_one_module_map_teichmuller (Nat.succ_le_succ hi), aeval_composition_eval_inverse]
    exact S.G_evaluation_via_single ok (hj β) (component_preserves_property hE β) hi

theorem exact (n : ℕ) : global_zeta_properties (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) n) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) :=
  ⟨ok.pos, ⟨_, _, S.property_row_ops_weighted_comb ok.pf ok.le⟩, fun _ a hE => S.has_property_weighted_sum_generators ok.pf hE a,
    fun j E hj hE => S.fin_curry_equiv hU hI ok j E hj hE⟩

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
