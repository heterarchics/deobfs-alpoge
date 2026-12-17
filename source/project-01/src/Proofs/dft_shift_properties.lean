import Proofs.witt_vector_rep_conditions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework_2.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace dft_shift_operator

variable {p m : ℕ}

theorem dft_linear_map_coefficient (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → localization_at_prime_derivation_existence_localization p m) :
    G_composition ι (∑ k, c k • u k) = fun ω => ∑ k, c k * G_composition ι (u k) ω := by
  funext ω
  let L : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => G_composition ι a ω
      map_add' := fun a b => congrFun (probabilistic_independence_bounds.form_translation_formula ι a b) ω
      map_smul' := fun r a => congrFun (probabilistic_independence_bounds.vandermonde_smul_C ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem index_ne_zero_2 {A : Type} [Fintype A] (k : A) : decode_node A k ≠ 0 := by
  simp [decode_node]

theorem dft_basis_evaluation {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • single_finsupp_probabilistic_independence_bounds (j k') : localization_at_prime_derivation_existence_localization p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, single_finsupp_probabilistic_independence_bounds, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem dft_weighted_sum_at_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • single_finsupp_probabilistic_independence_bounds (decode_node A k) : localization_at_prime_derivation_existence_localization p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (index_ne_zero_2 k).symm]

theorem dft_shift_off_diagonal {a b : ℕ} (u : localization_at_prime_derivation_existence_localization p m) (h : b ≠ a) : (elementary_row_equiv a u).1 (single_finsupp_probabilistic_independence_bounds b) = single_finsupp_probabilistic_independence_bounds b := by
  rw [elementary_row_equiv_apply]
  simp [h]

theorem dft_shift_diagonal_identity {a : ℕ} {u : localization_at_prime_derivation_existence_localization p m} (h : u a = 1) : (elementary_row_equiv a u).1 (single_finsupp_probabilistic_independence_bounds a) = u := by
  rw [elementary_row_equiv_apply]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem dft_shift_preserves_hyp (a : ℕ) (u : localization_at_prime_derivation_existence_localization p m) : sigma_fst_is_type_fn (elementary_row_equiv a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [sigma_fst_is_type_fn, Submodule.mem_map, hyperbolic_fixed_point]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((elementary_row_equiv a u).1 x) a = 0
    rw [elementary_row_equiv_apply]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (elementary_row_equiv a u).1 w = w; rw [elementary_row_equiv_apply, hw, zero_smul, add_zero]⟩

theorem dft_shift_zero_preserves_hyp {a : ℕ} {u : localization_at_prime_derivation_existence_localization p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    sigma_fst_is_type_fn (elementary_row_equiv a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [sigma_fst_is_type_fn, Submodule.mem_map, hyperbolic_fixed_point]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((elementary_row_equiv a u).1 x) 0 = 0
    rw [elementary_row_equiv_apply]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(elementary_row_equiv a (-u)).1 w, ?_, ?_⟩
    · rw [elementary_row_equiv_apply]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (elementary_row_equiv a u).1 ((elementary_row_equiv a (-u)).1 w) = w
      rw [elementary_row_equiv_apply, elementary_row_equiv_apply]
      simp

variable [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem equals_G (S : graded_system D) {γ : ℝ → ℝ≥0} (hγ : approximation_transfer_3 p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : localization_at_prime_derivation_existence_localization p m} (hu : is_initial_value u) :
    S.shifted_embedding_minus γ lam ι (card_product_bound_T u) = S.G γ (m + 1) (m + 1) (G_composition ι u) := by
  rw [show card_product_bound_T u = linear_form_shift u (m + 1) from (succ_eq_span_singleton_module_map_teichmuller_2 u).symm, S.fg_s_implies_s_eq (component_is_fg _ _), S.lift_of_component hγ hu le_rfl]

end dft_shift_operator

open dft_shift_operator in
theorem main_result_witt_vector_fundamentals_2 : dft_shift_operator := by
  intro p_adic_reconstruction_prop_instance move lift_preserves smul_approx_ghost hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : localization_at_prime_derivation_existence_localization p m := ∑ k, c k • single_finsupp_probabilistic_independence_bounds (i k) with h_val_lt_one_9
  set v' : localization_at_prime_derivation_existence_localization p m := ∑ k, c k • single_finsupp_probabilistic_independence_bounds (decode_node A k) with v_def_x
  have ratio_le_sum_cross : v (i l) = 1 := by rw [h_val_lt_one_9, dft_basis_evaluation, hc]
  have hv' : v' (decode_node A l) = 1 := by rw [v_def_x, dft_basis_evaluation, hc]
  have extend_apply : ∀ k, Function.extend (decode_node A) (fun k => ι (i k)) id (decode_node A k) = ι (i k) :=
    fun k => (decode_node A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : pair_index_type_entropy_decomposition_determinant => (n.1, Function.extend (decode_node A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => probabilistic_independence_bounds.valuation_subring_not_mem_iff (p ^ (m + 1)) (decode_node A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [probabilistic_independence_bounds.valuation_subring_not_mem_iff, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, h_cov_result, threshold_3⟩ := renaming_permutation_actions.exists_perm_extending_inj_on _ _ inj fun _ _ => rfl
  have sigma_index_shift : ∀ k, σ (probabilistic_independence_bounds.valuation_subring_not_mem_iff (p ^ (m + 1)) (decode_node A k)) = probabilistic_independence_bounds.valuation_subring_not_mem_iff (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [h_cov_result _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, h_aeval_eq_15, happ, homogeneous_component_preserved_under_move⟩ := size_preserving_perm_gives_renaming σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T threshold_3
  let h : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix := ⟨h₀, ⟨T, h_aeval_eq_15⟩⟩
  have h_homogeneous_2 : ∀ k, probabilistic_independence_bounds.loc_rename h (G_composition (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds (decode_node A k) : localization_at_prime_derivation_existence_localization p m)) = G_composition ι (single_finsupp_probabilistic_independence_bounds (i k)) := by
    intro k
    funext ω
    simp only [G_composition, single_finsupp_probabilistic_independence_bounds, probabilistic_independence_bounds.eval_single_basis, probabilistic_independence_bounds.loc_rename, Function.comp_apply, probabilistic_independence_bounds.coeff_in_W_of_sum_mem,
      Function.Embedding.refl_apply]
    rw [← sigma_index_shift k, ← happ (h₀.symm ω)]
    simp
  have group_convolution_form : probabilistic_independence_bounds.loc_rename h (G_composition (Function.Embedding.refl ℕ) v') = G_composition ι v := by
    rw [v_def_x, h_val_lt_one_9, dft_linear_map_coefficient, dft_linear_map_coefficient]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_homogeneous_2 k]
    rfl
  set g : transfer_structure_congruence p m := elementary_row_equiv (decode_node A l) v'
  have hg0 : g.1 (single_finsupp_probabilistic_independence_bounds 0) = single_finsupp_probabilistic_independence_bounds 0 := dft_shift_off_diagonal v' (index_ne_zero_2 l).symm
  have hg1 : sigma_fst_is_type_fn g (hyp 1 0) = hyp 1 0 := dft_shift_zero_preserves_hyp (index_ne_zero_2 l) (by rw [v_def_x]; exact dft_weighted_sum_at_zero c)
  have morphism_evaluation_at_points : ∀ k, probabilistic_independence_bounds.loc_rename h (G_composition (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) =
      Function.update (fun k => G_composition ι (single_finsupp_probabilistic_independence_bounds (i k) : localization_at_prime_derivation_existence_localization p m)) l (G_composition ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [dft_shift_diagonal_identity hv', Function.update_self, group_convolution_form]
    · rw [dft_shift_off_diagonal v' ((decode_node A).injective.ne hk), Function.update_of_ne hk, h_homogeneous_2 k]
  have h_mem_z_2 : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => Function.update (fun k => G_composition ι (single_finsupp_probabilistic_independence_bounds (i k) : localization_at_prime_derivation_existence_localization p m)) l (G_composition ι v) α ω) := by
    have := (probabilistic_independence_bounds.index_pairing_independence.lifted_eval_independent_family (Function.Embedding.refl ℕ) g (decode_node A)).loc_rename h
    convert this using 1
    funext ω α
    rw [← morphism_evaluation_at_points α]
    rfl
  refine ⟨complexity_bound_b R h g (decode_node A l), ⟨lift_preserves p W D S U lam m hU hI ok R _ h g l h_mem_z_2 hg0 hg1 morphism_evaluation_at_points,
    smul_approx_ghost p_adic_reconstruction_prop_instance move p W D S U lam m hU hI ok R _ h g l h_mem_z_2 hg0 hg1 morphism_evaluation_at_points⟩, ?_, ?_⟩
  · change h • map_field_element R.hφ (R.X.a g • (R.X.coordinate_cell (decode_node A l)).up) = _
    rw [equivariant_zeta_structure.coordinate_cell_up_is_zeta, R.X.action_on_zeta_equiv g (.inl (Submodule.fg_span_singleton _)), card_product_bound_T, map_preserves_span_module_map_teichmuller, Set.image_singleton,
      dft_shift_diagonal_identity hv', R.val _ (.inl (Submodule.fg_span_singleton _)), equals_G S ok.pf lam _ (unit_entry_implies_initial_value hv'),
      equals_G S ok.pf lam _ (unit_entry_implies_initial_value ratio_le_sum_cross), (S.S_G_is ok.pf le_rfl).eqv h _ (single_eval_is_measurable (unit_entry_implies_initial_value hv')), group_convolution_form]
  · change h • map_field_element R.hφ (R.X.a g • (R.X.coordinate_cell (decode_node A l)).eval_composed_with_w_nonzero) = _
    have hneg : h • probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m (Function.Embedding.refl ℕ) (decode_node A l)} =
        probabilistic_independence_bounds.indexed_module_construction W {combined_selection p m ι (i l)} := by
      have e := probabilistic_independence_bounds.partition_block.depends_on_block_move_decomposition (W := W) (B := ⟨h, {combined_selection p m (Function.Embedding.refl ℕ) (decode_node A l)}⟩)
        (B' := probabilistic_independence_bounds.partition_block.identity_basis {combined_selection p m ι (i l)}) (by
          show tree_node_tree_pullback_submodule.move h₀ (sqrt_2 _) = tree_node_tree_pullback_submodule.move (1 : Equiv.Perm product_finite_type) (sqrt_2 _)
          rw [(homogeneous_component_preserved_under_move _).2, Finset.image_singleton, tree_node_tree_pullback_submodule.move_one_eq_id_alt]
          exact congrArg (fun n => sqrt_2 ({n} : Finset pair_index_type_entropy_decomposition_determinant)) (sigma_index_shift l))
      simpa [probabilistic_independence_bounds.partition_block.int_neg_primrec, probabilistic_independence_bounds.partition_block.identity_basis] using e
    rw [equivariant_zeta_structure.single_index_downward_eq_zeta, R.X.action_on_zeta_equiv g (.inr (hyp_preserves_fg 1 _)), dft_shift_preserves_hyp, R.val _ (.inr (hyp_preserves_fg 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (decode_node A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, probabilistic_independence_bounds.smul_add_2, smul_comm h lam,
      (S.co_is_valid ok.pf lam (m + 1)).eqv h _ (single_eval_is_measurable holds_for_l), h_homogeneous_2 l, hneg]

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle
