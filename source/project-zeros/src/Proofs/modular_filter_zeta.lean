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
  (hU : IsOpen U) (hI : U ⊆ open_interval_one_to_p p) {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
namespace zeta_measure_structure
include hU hI ok

theorem section_property_of_construction (m : ℕ) (ι : ℕ ↪ ℕ) : zeta_flatness_and_base m (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) (S.modular_filter_def (combined_subspace U) lam ι) :=
  ⟨S.mass_lower_bound_instance ok, S.cone_image_nonempty_weighted_sum_generators_3 ok, S.cone_element_satisfies_property ok, fun g => (S.pred_B hU hI ok g).1,
    fun g => (S.pred_B hU hI ok g).2⟩

theorem extension_homomorphism_existence (m : ℕ) (ι : ℕ ↪ ℕ) :
    ∃ (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) (X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))) (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4)
      (hφ : finite_strict_complete_distance.preserves_length φ),
      ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N :=
  module_map_teichmuller.extension_homomorphism_existence (S.section_property_of_construction hU hI ok m ι) (S.cauchy_seq_property_of_cone_map ok) fun l _ hj => S.cone_image_coverage ok l hj

omit hU hI in
private theorem g_smul_identity {m : ℕ} (ι : ℕ ↪ ℕ) (g : equiv_relabeling_as_monodromy_matrix) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.modular_filter_def (combined_subspace U) lam ι (span_scaled_element a i) = S.G (combined_subspace U) (m + 1) i (loc_action g (teichmuller_rep_eval ι a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 _ _), S.constructed_object_at_coordinate_equals_G ok.pf ha hi]
  exact (S.G_satisfies_property ok.pf hi).eqv g _ (coordinate_of_element_is_polynomial (ι := ι) ha)

omit hU hI in
private theorem distinct_embeddings_orthogonality_weighted_sum_generators {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : cost_structure p m}
    {N' : cost_structure p m'} (hN : fg_or_eventually N) (hN' : fg_or_eventually N') :
    inner_product_form (S.modular_filter_def (combined_subspace U) lam ι N) (S.modular_filter_def (combined_subspace U) lam ι' N') = 0 := by
  obtain ⟨apply_satisfies, d, on⟩ := S.limit_has_two_properties (ι := ι) ok hN
  obtain ⟨-, d', h_valid_index⟩ := S.limit_has_two_properties (ι := ι') ok hN'
  exact inner_disjoint_support_zero (disjoint_images h _ _ d d') apply_satisfies on h_valid_index

variable [NeZero p]

omit hU hI in
private theorem section_G_equals_single_basis {m n : ℕ} (hm : m < n) {L : product_finite_type → ZMod (p ^ n)}
    (hL : uniform_random_variable fun ω (_ : Unit) => L ω) {i : Fin n} (hi : (i : ℕ) ≤ m) :
    S.G (combined_subspace U) (m + 1) (i + 1) (residual_map p (m + 1) ∘ L) =
      S.truncation_defect (combined_subspace U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.single_eq_G ok.pf hL, ← S.G_up_compatibility (Nat.succ_le_succ hi) hm]

theorem fin_curry_equiv {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ)
    (E : σ × Bool → product_finite_type → ZMod (p ^ n)) (hj : ∀ β, j β < n) (hE : uniform_random_variable fun ω α => E α ω) :
    Nonempty (multi_block_zeta_structure (S.truncation_defect (combined_subspace U) n) (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := cardinality_injection_bound hj hE
  choose Ω X φ hφ e using fun β => S.extension_homomorphism_existence hU hI ok (j β) (ι β)
  have move : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule ((W.act.hom g).comp (φ β)) ((hφ β).comp (W.log_bound_invariant g) Unit)
      ((X β).ζ N) = g • S.modular_filter_def (combined_subspace U) lam (ι β) N := fun β N hN => by rw [← e β N hN]; rfl
  have relation_G_section : ∀ β, loc_action g (teichmuller_rep_eval (ι β) (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p (j β))) = residual_map p (j β + 1) ∘ E (β, true) :=
    fun β => by rw [teichmuller_rep_eval, eval_single_probabilistic_independence_bounds]; exact hg β true
  refine ⟨⟨Ω, X, fun β => (W.act.hom g).comp (φ β), fun β => (hφ β).comp (W.log_bound_invariant g),
    fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [move β N hN, move β' N' hN', smul_preserves_distance]
    exact S.distinct_embeddings_orthogonality_weighted_sum_generators ok (fun l l' h => ne (sep β β' l l' h)) hN hN'
  · rw [move β _ (.inl (is_fg_module_map_teichmuller_3 _ _)), S.g_smul_identity ok _ g (teichmuller_lift_add_smul _) (Nat.succ_le_succ hi),
      ← S.section_G_equals_single_basis ok (hj β) (linear_combination_preserves_property_module_map_teichmuller hE β y) hi]
    refine congrArg _ (funext fun ω => ?_)
    have h0 := congrFun (hg β false) ω
    have h1 := congrFun (hg β true) ω
    simp only [teichmuller_rep_eval, binary_form_additive, eval_smul_probabilistic_independence_bounds_3, eval_single_probabilistic_independence_bounds, loc_action, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Bool.toNat_false, Bool.toNat_true] at h0 h1 ⊢
    rw [reduction_additive (hj β), reduction_multiplicative_probabilistic_independence_bounds (hj β), h0, h1]
  · rw [move β _ (.inl (is_fg_module_map_teichmuller_3 _ _)), S.g_smul_identity ok _ g teichmuller_lift_one_module_map_teichmuller (Nat.succ_le_succ hi), relation_G_section]
    exact S.section_G_equals_single_basis ok (hj β) (component_preserves_property hE β) hi

theorem exact (n : ℕ) : global_zeta_properties (S.truncation_defect (combined_subspace U) n) (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) :=
  ⟨ok.pos, ⟨_, _, S.property_row_ops_weighted_comb ok.pf ok.le⟩, fun _ a hE => S.has_property_weighted_sum_generators ok.pf hE a,
    fun j E hj hE => S.fin_curry_equiv hU hI ok j E hj hE⟩

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
