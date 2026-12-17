module
public import Proofs.galois_action_preservation
public import Proofs.probability_rename_factorization
public import Proofs.setoid_kernel_lattice
public import Proofs.step_function_lattice_metric
public import Proofs.lattice_step_functions
public import Proofs.normed_cone_structure

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace span_monotonicity_homomorphism

theorem span_monotone_in_submodule_span_decomposition_and_domain_preservation {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive U ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem span_preserved_under_hom {R : Type} [CommRing R] {M N : matroid_structure_entropy_decomposition_determinant_4 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive U ι S) : matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.eval_map_commutes_group_action_estimates]; exact .map t ha
  | comap t _ hb => rw [φ.reindex_t_app]; exact .comap t hb

end span_monotonicity_homomorphism

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem dense_approximation_with_step (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset pair_index_type_entropy_decomposition_determinant) (y' : h.W.M.F), dist y y' < ε ∧ h.finite_step_range_condition y' ∧
      ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I) Unit (y'.step a) := by
  classical
  have hD := step_function_structure_entropy_decomposition_determinant.finite_step_dense_sublattice_is_dense (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.sub_module_closure_inductive S})
    (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen h.W.top_in) (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot Unit) (fun _ ha _ hb => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ha hb)
    (fun a ε hε => by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      exact ⟨b, hb, hd⟩)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I) Unit S.1 := fun S => by
    obtain ⟨a, ha⟩ := S.2
    exact exists_finite_index_realization (W := h.W) (ha ▸ hw a)
  choose J left_kernel_of_one_minus_eps using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a => ?_⟩
  exact span_monotonicity_homomorphism.span_monotone_in_submodule_span_decomposition_and_domain_preservation
    (membership_monotone_in_index_probabilistic_independence_bounds (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (left_kernel_of_one_minus_eps ⟨y'.step a, a, rfl⟩)

theorem sum_over_galois_extension_identity
    (hip : ∀ (I J : Finset pair_index_type_entropy_decomposition_determinant), Disjoint I J → ∀ (y u : h.W.M.F), h.finite_step_range_condition y → h.finite_step_range_condition u →
      (∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I) Unit (y.step a)) →
      (∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, fin_sum_inclusion y (h.galois_action_on_W σ u) = Fintype.card h.D * y.step_mean * u.step_mean)
    (p : h.W.M.F) (hp : global_stabilizer p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, fin_sum_inclusion y (h.galois_action_on_W σ p) = Fintype.card h.D * y.step_mean * p.step_mean := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q =>
    ∑ σ : L ≃ₐ[ℚ] L, fin_sum_inclusion q.1 (h.galois_action_on_W σ q.2) - Fintype.card h.D * q.1.step_mean * q.2.step_mean
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ => ?_).sub ?_
    · exact normed_smul_metric_space.continuous_inner_product_identities_2.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.galois_action_preserves_distance σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (step_function_structure_entropy_decomposition_determinant.norm_on_step_function_is_continuous.comp continuous_fst)).mul
        (step_function_structure_entropy_decomposition_determinant.norm_on_step_function_is_continuous.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨I, y', hyy', h_stabilizer_12, h_approx_bound_11⟩ := dense_approximation_with_step h y hε
    obtain ⟨J, q, hpq, lie_basis_def, h_extra_44⟩ := dense_approximation_with_step h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := entropy_decomposition_determinant.renaming_invariance_probability.disjoint_rename_move (I ∪ J)
    have h_sub_module_closure : ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure h.W.F I') Unit ((g • q).step a) := fun a => by
      rw [step_commutes_with_action_probabilistic_independence_bounds]
      exact span_monotonicity_homomorphism.span_preserved_under_hom _ (fun S hS => membership_preserved_under_move hf ho hS)
        (span_monotonicity_homomorphism.span_monotone_in_submodule_span_decomposition_and_domain_preservation (membership_monotone_in_index_probabilistic_independence_bounds Finset.subset_union_right) (h_extra_44 a))
    have huF : h.finite_step_range_condition (g • q) := by
      refine ⟨(lie_basis_def.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨q.step a, ⟨a, rfl⟩, (step_commutes_with_action_probabilistic_independence_bounds g q a).symm⟩
      · rw [step_commutes_with_action_probabilistic_independence_bounds]
        exact (lie_basis_def.2 a).multiplicative_action_instance g
    have h_param : Disjoint I I' := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' h_param y' (g • q) h_stabilizer_12 huF h_approx_bound_11 h_sub_module_closure
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hz]
      ring
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        exact dist_smul g p q
      rw [Prod.dist_eq]
      exact max_lt hyy' (hpu ▸ hpq)
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff] at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end additive_combinatorics_sieve.Field.galois_sum_pairing_approximation
