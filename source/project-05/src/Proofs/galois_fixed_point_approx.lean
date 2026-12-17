module
public import Proofs.alg_indep_specialization
public import Proofs.field_iso_ring_aut_ext
public import Proofs.approximation_monotone_derivation
public import Proofs.differential_shift_matrix
public import Proofs.galois_approximation
public import Proofs.dual_basis_derivations_construction
public import Proofs.ring_hom_linear_transfer
public import Proofs.linear_decomposition_algebraicity
public import Proofs.option_equiv_poly_derivative
public import Proofs.iterated_approximation_transfer
public import Proofs.automorphism_fixed_point
public import Proofs.double_variable_encoding
public import Proofs.galois_descent_integrality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem galois_fixed_point_approximation (h_section_bundle_quotient_2 : polynomial_map_valuation) (h_transfer_10 : derivation_lie_algebra_galois) {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G')
    (hJ' : level_relation 1 G' G'') (hT : derivation_height_bounds G) (bound_result_2 : algebraic_independence_and_fast_growing_iterates G G') (h_zero_locus_line : algebraic_dependence_transfer_derivation_height_main G) (h_le_smul_symm : transfer_of_algebraic_relation G)
    (bounded_lie_approx : iterated_function_field_independence G) (h_applied_result : matrix_eigenvector_invariance G) (S : number_field_setup) (g : ℕ) (θ : S.k) (hS : S.setup_satisfies_conditions g θ)
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.pointed_stalk_hom Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1)))
    (Ψ : S.valuation_data_structure_transcendence_setup g P o ξ T) (σ : S.E ≃ₐ[S.k] S.E) (sigma_sq_le_v : ∀ t ∈ Ψ.V, σ t = t)
    (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree) (h0 : Φ.coeff 0 ≠ 0)
    (hΦs : poly_valuation_lift g Φ) (x : S.G.pointed_stalk_hom S.E) (w : Fin (S.r + 1) → S.E) (hxw : x.compatibility_condition_extension_data_boundedness w)
    (hgen : not_algebraically_independent_wrt_bound (G'' g) ξ T w) (h_diff_at : Polynomial.aeval (S.base_tag_true σ) Φ x ∈ Ψ.H) :
    ∃ (q : S.G.pointed_stalk_hom S.E) (N : ℕ), x - q ∈ Ψ.H ∧ N ≠ 0 ∧ N ∣ (G'' g).factorial ∧ (S.base_tag_true σ ^ N) q = q := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hG' : good_function_structure_probabilistic_independence_bounds G' := hJ'.1
  have hGG' : ∀ b, G b ≤ G' b := fun b => (hG.G_le_f_omega b).trans (by simpa using left_kernel_of_one_minus_eps.2 b)
  obtain ⟨_, ⟨h_adjoin_top, hμ, -, place_log_norm_eq, -, h_remainder_13, -, -⟩, -⟩ := id hS
  set n := Φ.natDegree with n_def
  have hng : n ≤ g := hΦs.1
  have hpg : Ψ.p ≤ g := Ψ.constants.2.1
  let full_theorem_hypotheses_bundle : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) → S.E := fun j =>
    j.elim (algebraMap S.k S.E θ) (Sum.elim (fun mul_e2_eq_self => Ψ.lam mul_e2_eq_self.1 mul_e2_eq_self.2) fun interleave_sequences_arithmetical_definability => (σ ^ (interleave_sequences_arithmetical_definability.1 : ℕ)) (w interleave_sequences_arithmetical_definability.2))
  have triple_sum_card_le : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) =
      Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 := by simp
  obtain ⟨m, Ω₁, _, _, _, W, T', hgm, measurable_g, hspec, hbasis, hsize, h_subsolution⟩ :=
    bound_result_2 (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) _ S.E full_theorem_hypotheses_bundle (by omega)
  let _ : Algebra S.k Ω₁ := ((algebraMap S.E Ω₁).comp (algebraMap S.k S.E)).toAlgebra
  have : IsScalarTower S.k S.E Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap S.E Ω₁).injective
  have preservation : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) ≤ m := by omega
  have h_kernel_membership : g ≤ m := by omega
  have hrm : S.r + 1 ≤ m := by omega
  have base_eval_product : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T').trans preservation
  have h_card_bound_34 : 2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g ≤ G'^[6] g := by
    rw [triple_sum_card_le]
    have h1 : Ψ.p * S.ω.g ≤ G'^[1] g := hG'.entropy_subadditive (i := 0) hpg h_remainder_13
    have h2 : (n + 1) * (S.r + 1) ≤ G'^[2] g :=
      hG'.entropy_subadditive (i := 1) (by have := hG'.iterate_growth_bound_growing_function_iteration_bounds 1 g; omega) (by have := hG'.iterate_growth_bound_growing_function_iteration_bounds 1 g; omega)
    have h3 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) ≤ G'^[3] g := hG'.c_plus_8_le_C (hG'.up h1 (by norm_num)) h2
    have h4 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 ≤ G'^[4] g :=
      hG'.c_plus_8_le_C h3 (by have := hG'.iterate_growth_bound_growing_function_iteration_bounds 3 g; omega)
    have h5 : 2 * (Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1) ≤ G'^[5] g :=
      hG'.entropy_subadditive (by have := hG'.iterate_growth_bound_growing_function_iteration_bounds 4 g; omega) h4
    exact hG'.c_plus_8_le_C h5 (hG'.le_iterate_self 5 g)
  have h_abs_m_bound : m ≤ G'^[7] g := by
    have h1 := hG.le_iterate_self 50 m
    have h2 : G' (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) ≤
        G'^[7] g := by
      have := hG'.1 h_card_bound_34
      rwa [← Function.iterate_succ_apply' G' 6 g] at this
    omega
  have tower_growth_result : ∀ k b, G^[k] b ≤ G'^[k] b := by
    intro k
    induction k with
    | zero => intro b; exact le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih b))
  have hbound : ∀ k, k ≤ 80 → G^[k] m ≤ G'' g := by
    intro k hk
    have h1 : G^[k] m ≤ G'^[k + 7] g := by
      rw [Function.iterate_add_apply]; exact (tower_growth_result k m).trans (hG'.lift_iterate_monotone le_rfl h_abs_m_bound)
    have h2 : G'^[k + 7] g ≤ bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition G' g :=
      hG'.iterate_le_bounded_iterate (by have := hG'.iterate_growth_bound_growing_function_iteration_bounds 99 g; have := hG'.le_iterate_self 99 g; omega)
    exact h1.trans (h2.trans (by simpa using hJ'.2 g))
  have hrel : ∀ h : MvPolynomial _ ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval full_theorem_hypotheses_bundle h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun kernel_nonzero => h_subsolution h hb kernel_nonzero h0
  have h_alg_indep_5 : AlgebraicIndependent S.E fun t : T' => W t := hbasis.1
  have linear_indep_lifts : AlgebraicIndependent ℚ fun t : T' => W t := (S.alg_indep_over_E_iff_Q _).1 h_alg_indep_5
  have h_le_iterate_2 : g ≤ G^[50] m := h_kernel_membership.trans (hG.le_iterate_self 50 m)
  have h_extra_14 : W none = algebraMap S.k Ω₁ θ := by
    rw [algebraic_independence_specialization_galois_descent_and_iterated_approximation W full_theorem_hypotheses_bundle hspec hrel none (by
      obtain ⟨μ, hμ0, mu_factor, mu_property_x⟩ := hμ
      refine ⟨μ, hμ0, mu_factor.mono h_le_iterate_2, ?_⟩
      change aeval (algebraMap S.k S.E ∘ fun _ : Unit => θ) μ = 0
      rw [aeval_algebraMap_apply, mu_property_x, map_zero])]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω₁ θ).symm
  have eval_on_inl : ∀ b a, W (some (Sum.inl (b, a))) = algebraMap S.E Ω₁ (Ψ.lam b a) := fun b a =>
    algebraic_independence_specialization_galois_descent_and_iterated_approximation W full_theorem_hypotheses_bundle hspec hrel _
      ((Ψ.constants.1.2 _ (Ψ.constants.2.2 b a)).mono h_le_iterate_2)
  let build_triple : Fin (n + 1) → Fin (S.r + 1) → Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    fun i l => some (Sum.inr (i, l))
  have hwo : S.ω.base_point_condition o w := relation_preservation_under_scalar_tower S Ψ.sized.1 hgen.1
  have h_subset_orbit : ∀ i, S.ω.base_point_condition o fun l => full_theorem_hypotheses_bundle (build_triple i l) := fun i => algebra_map_preserves_order S (σ ^ (i : ℕ)) hwo
  have h_is_open_w : ∀ i, S.ω.base_point_condition o fun l => W (build_triple i l) := fun i =>
    omega_relation_transfer_via_polynomial S hS W full_theorem_hypotheses_bundle (by have := hG.iterate_growth_bound_growing_function_iteration_bounds 50 m; omega) hrel none h_extra_14 rfl (build_triple i) (h_subset_orbit i)
  have h_compat_exists : ∀ i, ∃ Z : S.G.pointed_stalk_hom Ω₁, Z.compatibility_condition_extension_data_boundedness fun l => W (build_triple i l) := fun i =>
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point S.homogeneous (h_is_open_w i).2.2 ⟨o, (h_is_open_w i).1, by rw [(h_is_open_w i).2.1]; exact one_ne_zero⟩
  choose tree_truncation_data h_bound_41 using h_compat_exists
  have existence_special_eigenvector : ∀ i : Fin (n + 1), ((S.base_tag_true σ ^ (i : ℕ)) x).compatibility_condition_extension_data_boundedness fun l => full_theorem_hypotheses_bundle (build_triple i l) := fun i => by
    rw [automorphism_power_compatibility]; exact equiv_preserves_representation S _ hxw
  have h_log_norm_sum_eq : ∑ i : Fin (n + 1), Φ.coeff i • (S.base_tag_true σ ^ (i : ℕ)) x ∈ Ψ.H := by
    have e : Polynomial.aeval (S.base_tag_true σ) Φ x = ∑ i : Fin (n + 1), Φ.coeff i • (S.base_tag_true σ ^ (i : ℕ)) x := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Fin.sum_univ_eq_sum_range
        (fun i => Φ.coeff i • (S.base_tag_true σ ^ i) x)]
      simp only [LinearMap.smul_apply]
      rfl
    exact e ▸ h_diff_at
  have h_derivation_prop_2 : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p),
      ∑ i : Fin (n + 1), (Φ.coeff i : Ω₁) * ∑ a, Ψ.lam b a • S.derivation_component D (tree_truncation_data i) a = 0 :=
    fun D b => derivation_sum_identity_galois_descent_and_iterated_approximation_3 h_section_bundle_quotient_2 hG h_le_smul_symm bounded_lie_approx S g θ hS Ψ W T' full_theorem_hypotheses_bundle m h_alg_indep_5 hsize hspec h_subsolution preservation h_kernel_membership
      (by omega) tree_truncation_data (fun i => (S.base_tag_true σ ^ (i : ℕ)) x) build_triple h_bound_41 existence_special_eigenvector (fun i => Φ.coeff i)
      (fun i => (hΦs.2 i).trans h_kernel_membership) h_log_norm_sum_eq D b
  let a : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun interleave_sequences_arithmetical_definability => (interleave_sequences_arithmetical_definability.1.castSucc, interleave_sequences_arithmetical_definability.2))
  let b : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun interleave_sequences_arithmetical_definability => (interleave_sequences_arithmetical_definability.1.succ, interleave_sequences_arithmetical_definability.2))
  have hab : ∀ j, full_theorem_hypotheses_bundle (b j) = σ.toRingEquiv (full_theorem_hypotheses_bundle (a j)) := by
    rintro (_ | (mul_e2_eq_self | interleave_sequences_arithmetical_definability))
    · exact (σ.commutes θ).symm
    · exact (sigma_sq_le_v _ (Ψ.constants.2.2 _ _)).symm
    · change (σ ^ ((interleave_sequences_arithmetical_definability.1.succ : Fin (n + 1)) : ℕ)) (w interleave_sequences_arithmetical_definability.2) = σ ((σ ^ ((interleave_sequences_arithmetical_definability.1.castSucc : Fin (n + 1)) : ℕ)) (w interleave_sequences_arithmetical_definability.2))
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ', AlgEquiv.mul_apply]
  have h_card_le_m_2 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤ m := by
    have : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) =
        Ψ.p * S.ω.g + n * (S.r + 1) + 1 := by simp
    rw [this]; rw [triple_sum_card_le] at preservation; nlinarith
  obtain ⟨s₀, hs₀⟩ := exists_subset_norm_bound hG h_zero_locus_line W T' linear_indep_lifts m hsize base_eval_product h_card_le_m_2 full_theorem_hypotheses_bundle hspec hrel σ.toRingEquiv a b hab
  have h_s0_fixes_theta : s₀ (algebraMap S.k Ω₁ θ) = algebraMap S.k Ω₁ θ := by rw [← h_extra_14]; exact hs₀ none
  have h_alg_map_fixes_k : ∀ c : S.k, s₀ (algebraMap S.k Ω₁ c) = algebraMap S.k Ω₁ c := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := h_adjoin_top ▸ IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_s0_fixes_theta
    | algebraMap x => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let s : Ω₁ ≃ₐ[S.k] Ω₁ := AlgEquiv.ofRingEquiv (f := s₀) h_alg_map_fixes_k
  obtain ⟨τ, hτ⟩ := exists_nonsingular_restriction (E := S.E) s₀
  have h_tau_fixed_3 : ∀ b a, τ (Ψ.lam b a) = Ψ.lam b a := fun b' a' => (algebraMap S.E Ω₁).injective (by
    rw [← hτ, ← eval_on_inl]; exact hs₀ (some (Sum.inl (b', a'))))
  have hshift : ∀ i : Fin n, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (tree_truncation_data i.castSucc) = tree_truncation_data i.succ := fun i =>
    gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous _ (h_bound_41 i.castSucc)) (by
      convert h_bound_41 i.succ using 1
      funext l
      exact hs₀ (some (Sum.inr (i, l))))
  have hV := differential_shift_matrix_representation S Ψ.lam Φ hn tree_truncation_data s τ hτ h_tau_fixed_3 hshift h_derivation_prop_2
  obtain ⟨h_complexity_nn, Q₀, prod_monic, ring_aut_extension, h_loc_bound, h_forall_b_y, hframe, h_indep_gen, h_last_4⟩ := ring_aut_extension_modular hG hT h_le_smul_symm S g Ψ W T' full_theorem_hypotheses_bundle m
    h_alg_indep_5 hsize hspec h_subsolution preservation h_kernel_membership hrm (build_triple 0) (tree_truncation_data 0) (h_bound_41 0) (h_is_open_w 0) x w hxw (fun l => by simp [full_theorem_hypotheses_bundle, build_triple])
    (hbound 1 (by norm_num)) hgen
  obtain ⟨q, e, h_partition_block, h_intro_62, h_height_bound_24, h_deformation, hquot⟩ := main_construction_with_dual_basis_and_polynomials hG hT S hS (W ∘ a) (fun t : T' => W t) linear_indep_lifts m
    h_kernel_membership (by
      have h1 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤
          Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [triple_sum_card_le]; simp
      have h2 : Fintype.card T' ≤ Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ T'
      omega) (fun j => hsize (a j)) none h_extra_14 Ψ.lam (fun b' a' => some (Sum.inl (b', a'))) (fun b' a' => eval_on_inl b' a')
    o (fun i : Fin n => tree_truncation_data i.castSucc) (fun i l => some (Sum.inr (i, l))) (fun i => h_bound_41 i.castSucc)
    (fun i => h_is_open_w i.castSucc)
  have h_norm_lower : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have gen_is_alg_2 : ∀ l, IsAlgebraic (gen fun sc_inv_lam_pow_c : Fin q × (Fin n × Fin Ψ.p) => e sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) (h_complexity_nn l) := fun l =>
    algebraicity_via_derivations h_transfer_10 S hn Ψ.lam (fun i : Fin n => tree_truncation_data i.castSucc) (by simpa [h_norm_lower] using hframe) e h_partition_block h_intro_62
      h_deformation (h_complexity_nn l) fun D hD => h_forall_b_y D (by simpa [h_norm_lower] using hD) l
  obtain ⟨common_zero_set_is_bounded, M, hxq, omega1_relation, h_det_eq_2, hMq⟩ := main_galois_descent_result hG hT h_applied_result S W T' full_theorem_hypotheses_bundle m linear_indep_lifts hsize hspec h_subsolution preservation
    hrm σ s₀ a b hab hs₀ (prop_main_implication_group2.companion_matrix_block Φ Ψ.p) (prop_main_implication_group2.companion_matrix_isUnit Ψ.p h0) _ hV e
    h_partition_block h_intro_62 h_height_bound_24 h_deformation hquot (build_triple 0) (tree_truncation_data 0) (h_bound_41 0) h_complexity_nn Q₀ prod_monic ring_aut_extension Ψ.H h_loc_bound T h_indep_gen h_kernel_membership h_last_4 gen_is_alg_2 x
    (by simpa [full_theorem_hypotheses_bundle, build_triple] using hxw)
  refine ⟨common_zero_set_is_bounded, M, hxq, omega1_relation, h_det_eq_2.trans ?_, hMq⟩
  have mem_adjoin_inverse_eval : Fintype.card (Fin n × Fin Ψ.p) ≤ G^[1] m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.entropy_subadditive (i := 0) (hng.trans h_kernel_membership) (hpg.trans h_kernel_membership)
  have h1 : G (Fintype.card (Fin n × Fin Ψ.p)) ≤ G^[30] m := hG.up (hG.iterate_bound_apply_g mem_adjoin_inverse_eval) (by norm_num)
  have h2 : G (Fintype.card (Fin n × Fin Ψ.p)) + G^[30] m ≤ G'' g :=
    (hG.c_plus_8_le_C h1 le_rfl).trans (hbound 31 (by norm_num))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial h2)

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
