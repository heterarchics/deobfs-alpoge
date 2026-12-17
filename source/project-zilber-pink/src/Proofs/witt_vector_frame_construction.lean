import Proofs.witt_vector_p_adic_approx

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

section Blocks
open entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {Dg : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : base_change_data p (indicator_nnreal_module_map_teichmuller U) lam)
include ok

private theorem g_smul_identity {m : ℕ} (ι : ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix) {a : localization_at_prime_derivation_existence_localization p m} (ha : is_initial_value a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι (height_inv_real_le_two a i) = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) i (loc_action g (theta_specialization ι a)) := by
  rw [S.fg_case_simplifies (is_fg_module_map_teichmuller_3 a i), S.constructed_object_at_coordinate_equals_G ok.pf ha hi, (S.G_satisfies_property ok.pf hi).eqv g _ (coordinate_of_element_is_polynomial ha)]

private theorem separated_embeddings_orthogonality {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : theta_function_properties_trace_identities_and_valuation_bounds p m} {N' : theta_function_properties_trace_identities_and_valuation_bounds p m'}
    (hN : fg_or_eventually N) (hN' : fg_or_eventually N') : fin_sum_inclusion (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι N) (S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.limit_has_two_properties ok hN
  let ⟨_, _, h_valid_index⟩ := S.limit_has_two_properties ok hN'
  probabilistic_independence_bounds.inner_disjoint_support_zero (disjoint_of_avoiding h _ _ _ _) (S.limit_has_two_properties ok hN).1 on h_valid_index

variable [NeZero p]

private theorem G_evaluation_via_single {m n : ℕ} (hm : m < n) {L : saturation_set → ZMod (p ^ n)} (hL : proper_analytic_action_data fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (i + 1) (probabilistic_independence_bounds.truncated_composition_in_kernel p (m + 1) ∘ L) =
      S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.single_support_cone_pairing_decomposition ok.pf hL, ← S.G_up_compatibility (Nat.succ_le_succ hi) hm]

private def construct_instance_witt_vector_fundamentals {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → saturation_set → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : proper_analytic_action_data fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, loc_action g (probabilistic_independence_bounds.submodule_finite_support_basis (p ^ (j β + 1)) (ι β (Bool.toNat b))) = probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) ∘ E (β, b))
    (Ω : σ → finite_strict_complete_distance.{0} (positive_valuation_set p)) (X : ∀ β, equivariant_zeta_structure (j β) (Ω β) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)))
    (φ : ∀ β, (Ω β).tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4) (hφ : ∀ β, finite_strict_complete_distance.preserves_length (φ β))
    (e : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule (φ β) (hφ β Unit) ((X β).ζ N) = S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam (ι β) N) :
    multi_block_zeta_structure (S.multiset_product_of_family (indicator_nnreal_module_map_teichmuller U) n) (inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U)) j E :=
  have val : ∀ β N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.log_bound_invariant g)) Unit) ((X β).ζ N) =
      g • S.modular_filter_def (indicator_nnreal_module_map_teichmuller U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), theta_log_map := fun β => (hφ β).comp (W.log_bound_invariant g)
    multidim_character_sum := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', smul_preserves_distance]
      exact separated_embeddings_orthogonality S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    h_index_le_j := fun β y i hi => by
      rw [val β _ (.inl (is_fg_module_map_teichmuller_3 _ _)), g_smul_identity S ok _ g (teichmuller_lift_add_smul _) (Nat.succ_le_succ hi),
        ← G_evaluation_via_single S ok (hj β) (linear_combination_preserves_property_module_map_teichmuller hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [theta_specialization, binary_form_additive, eval_smul_probabilistic_independence_bounds_3, eval_single_probabilistic_independence_bounds, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        probabilistic_independence_bounds.reduction_additive (hj β), probabilistic_independence_bounds.residue_map_multiplicative_valuation_subring_residue_4 (hj β), Z, X]
    pair_element_is_X := fun β i hi => by
      rw [val β _ (.inl (is_fg_module_map_teichmuller_3 _ _)), g_smul_identity S ok _ g teichmuller_lift_one_module_map_teichmuller (Nat.succ_le_succ hi),
        ← G_evaluation_via_single S ok (hj β) (component_preserves_property hE β) hi, theta_specialization, eval_single_probabilistic_independence_bounds, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem of_witt_vector_fundamentals_2 (z : witt_vector_over_Zp p) : matrix_factorization_of_submodule (embedding_matrix z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [embedding_matrix] at this

private theorem teichmuller_diag_property {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_over_Zp p) :
    matrix_factorization_of_submodule (single_entry_matrix_algebraic_number_theory_minkowski β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [single_entry_matrix_algebraic_number_theory_minkowski] at this

private def one_point_case_split_teichmuller_lift_aggregation {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem indicator_matrix_multiplication_identity {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : witt_vector_over_Zp p) :
    embedding_matrix z * (one_point_case_split_teichmuller_lift_aggregation β).map (Int.cast : ℤ → witt_vector_over_Zp p) = single_entry_matrix_algebraic_number_theory_minkowski β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, embedding_matrix, single_entry_matrix_algebraic_number_theory_minkowski, one_point_case_split_teichmuller_lift_aggregation, h]

private theorem sum_over_projective_line_teichmuller_lift_aggregation {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → saturation_set → ZMod q)
    (b : Bool) (ω : saturation_set) : ∑ α, ((one_point_case_split_teichmuller_lift_aggregation β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [one_point_case_split_teichmuller_lift_aggregation]

end Action

theorem witt_inductive_existence_witt_vector_fundamentals_2 : witt_inductive_existence_witt_vector_fundamentals_3 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree uniform_height_bound_for_genus_at_least_two ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := exists_disjoint_pair hj hE
  choose Ω X φ hφ e using fun β => S.extension_homomorphism_existence hU hI ok (j β) (ι β)
  refine ⟨construct_instance_witt_vector_fundamentals S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨index_map_2, neg_varpi_le_xi⟩ := full (j β)
  obtain ⟨c, hc⟩ := uniform_height_bound_for_genus_at_least_two (j β) index_map_2 (ι β) (Ω β) (X β) (φ β) (hφ β) neg_varpi_le_xi (e β) z
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E α ω) := truncation_preserves_property_module_map_teichmuller hE fun _ => hj β
  have h_lift_preserves_pair : proper_analytic_action_data fun ω b => probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E (β, b) ω) :=
    one_point_weighted_sum_probabilistic_independence_bounds.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have h_point_eq : ∀ b ω, bool_indexed_family_zmod (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p (j β))) (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p (j β))) 0 b (g.1.symm ω) =
      probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [bool_indexed_family_zmod, theta_specialization, probabilistic_independence_bounds.eval_single_probabilistic_independence_bounds] using this
  have hV0 : proper_analytic_action_data fun ω b => bool_indexed_family_zmod (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p (j β))) (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p (j β))) 0 b ω := by
    convert h_lift_preserves_pair.loc_action g⁻¹ using 1
    funext ω b
    simp [← h_point_eq, Equiv.Perm.inv_def]
  have rhs : ξ E (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • index_map_2 (bool_indexed_family_zmod (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p (j β))) (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p (j β))) 0) (embedding_matrix z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = index_map_2 (fun α ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E α ω)) (single_entry_matrix_algebraic_number_theory_minkowski β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ index_map_2 hξ neg_varpi_le_xi E (single_entry_matrix_algebraic_number_theory_minkowski β z) hE (teichmuller_diag_property β z) trivial).symm
      _ = index_map_2 (fun α ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E α ω)) (embedding_matrix z * (one_point_case_split_teichmuller_lift_aggregation β).map (Int.cast : ℤ → witt_vector_over_Zp p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [indicator_matrix_multiplication_identity]
      _ = index_map_2 (fun b ω => ∑ α, ((one_point_case_split_teichmuller_lift_aggregation β b α : ℤ) : ZMod (p ^ (j β + 1))) * probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E α ω))
          (embedding_matrix z) (Pi.single ((), Fin.last (j β)) 1) :=
          (neg_varpi_le_xi.2.pull _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds (by convert h_lift_preserves_pair using 1; funext ω b; exact sum_over_projective_line_teichmuller_lift_aggregation β (fun α ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E α ω)) b ω) (of_witt_vector_fundamentals_2 z)).symm
      _ = index_map_2 (fun b => loc_action g (bool_indexed_family_zmod (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p (j β))) (theta_specialization (ι β) (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p (j β))) 0 b))
          (embedding_matrix z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (sum_over_projective_line_teichmuller_lift_aggregation β (fun α ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (j β + 1) (E α ω)) b ω).trans (h_point_eq b ω).symm
      _ = _ := (neg_varpi_le_xi.2.r_equivariance_under_sl2z _ _ _ g hV0 (of_witt_vector_fundamentals_2 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have Z_satisfies_relation := (transported_distance_eq (W.log_bound_invariant g)).2 (hD x hx)
  rw [map_field_element_smul_units (W.log_bound_invariant g), units_map_commutes_with_witt_vector_map _ _ (W.log_bound_invariant g)] at Z_satisfies_relation
  beta_reduce
  rw [rhs]
  exact Z_satisfies_relation

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
