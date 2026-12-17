module
public import Proofs.coevaluation_restriction_lift
public import Proofs.cone_image_generators
public import Proofs.sieve_modular_bounds
import Proofs.teichmuller_lift_independence

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_function_structure D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ support_interval p) {lam : ℝ≥0} (ok : valid_encoding_structure_conditional_midpoint_protocol p (indicator_nnreal_module_map_teichmuller U) lam)
namespace zeta_function_structure
include hU hI ok

theorem sweep_map_well_defined (m : ℕ) (ι : ℕ ↪ ℕ) : zeta_flatness_and_base m (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι) where
  tozeta_modular_properties := S.mass_instance_construction ok
  flat := S.cone_image_nonempty_weighted_sum_generators_2 ok
  normal := S.cone_image_implies_property ok
  base g := (S.sieve_main_bound hU hI ok g).1
  zeta_flatness g := (S.sieve_main_bound hU hI ok g).2

theorem sweep_map_factorization (m : ℕ) (ι : ℕ ↪ ℕ) : ∃ (Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : Ω.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2) (hφ : finite_strict_complete_distance.preserves_length φ),
      ∀ N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone φ (hφ Unit) (X.ζ N) = S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N :=
  module_map_teichmuller.sweep_map_factorization (S.sweep_map_well_defined hU hI ok m ι) (S.holds_for_tag_elim ok) fun l _ hj => S.exists_good_approximant ok l hj

omit hU hI in
private theorem sweep_map_scalar_action {m : ℕ} (ι : ℕ ↪ ℕ) (g : equiv_relabeling_as_monodromy_matrix) {a : finsupp_zmod_p_pow p m} (ha : is_initial_value a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι (span_scaled_element a i) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (loc_rename g (teichmuller_rep_eval ι a)) := by
  rw [S.fg_s_implies_s_eq (component_is_fg a i), S.lift_of_component ok.pf ha hi, (S.S_G_is ok.pf hi).eqv g _ (single_eval_is_measurable ha)]

omit hU hI in
private theorem sweep_map_orthogonality {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : cost_structure p m} {N' : cost_structure p m'}
    (hN : fg_or_eventually N) (hN' : fg_or_eventually N') : inner_product_form (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι N) (S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam ι' N') = 0 :=
  let ⟨n, _, on⟩ := S.fg_satisfaction_and_bound ok hN
  let ⟨_, _, h_valid_index⟩ := S.fg_satisfaction_and_bound ok hN'
  inner_prod_disjoint_supports (disjoint_supports_for_distinct_embeddings h _ _ _ _) n on h_valid_index

variable [NeZero p]

omit hU hI in
private theorem sweep_map_G_identity {m n : ℕ} (hm : m < n) {L : product_finite_type → ZMod (p ^ n)} (hL : uniform_random_variable fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (i + 1) (submodule_transfer_map p (m + 1) ∘ L) =
      S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.fst_divisor_height_single ok.pf hL, ← S.S_G_up_compatibility (Nat.succ_le_succ hi) hm]

theorem fin_curry_equiv {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → product_finite_type → ZMod (p ^ n))
    (hj : ∀ β, j β < n) (hE : uniform_random_variable fun ω α => E α ω) :
    Nonempty (multi_block_zeta_structure (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) n) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := pairwise_disjoint_renamings hj hE
  choose Ω X φ hφ e using fun β => S.sweep_map_factorization hU hI ok (j β) (ι β)
  have log_cubed_bound : ∀ β, finite_strict_complete_distance.preserves_length ((W.act.hom g).comp (φ β)) := fun β => (hφ β).comp (W.log_bound_invariant g)
  have val : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.cone_maps_to_cone _ (log_cubed_bound β Unit) ((X β).ζ N) = g • S.conditional_majorant_definition (indicator_nnreal_module_map_teichmuller U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  refine ⟨⟨Ω, X, _, log_cubed_bound, fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [val β N hN, val β' N' hN', smul_invariant_pairing]
    exact S.sweep_map_orthogonality ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
  · rw [val β _ (.inl (component_is_fg _ _)), S.sweep_map_scalar_action ok _ g (linear_element_satisfies_property _) (Nat.succ_le_succ hi),
      ← S.sweep_map_G_identity ok (hj β) (linear_combination_preserves_independence_module_map_teichmuller hE β y) hi]
    congr 1
    funext ω
    have Z := congrFun (hg β false) ω
    have X := congrFun (hg β true) ω
    simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
    simp only [teichmuller_rep_eval, eval_poly_add_gl2_transform_polynomials, eval_smul_probabilistic_independence_bounds_2, eval_single_basis, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cast_zmod_add (hj β), cast_zmod_mul (hj β), Z, X]
  · rw [val β _ (.inl (component_is_fg _ _)), S.sweep_map_scalar_action ok _ g one_satisfies_property_module_map_teichmuller (Nat.succ_le_succ hi),
      ← S.sweep_map_G_identity ok (hj β) (projection_preserves_independence_module_map_teichmuller hE β) hi, teichmuller_rep_eval, eval_single_basis, ← hg β true, Bool.toNat_true]

theorem exact (n : ℕ) : global_zeta_properties (S.weighted_sum_of_generators (indicator_nnreal_module_map_teichmuller U) n) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) where
  pos := ok.pos
  zeta := ⟨_, _, S.weighted_sum_is_homomorphism ok.pf ok.le⟩
  normal _ a hE := S.weighted_sum_has_property_weighted_sum_generators ok.pf hE a
  blocks := S.fin_curry_equiv hU hI ok

end zeta_function_structure
end entropy_decomposition_determinant.module_map_teichmuller
