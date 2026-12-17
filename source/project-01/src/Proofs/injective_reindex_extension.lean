import Proofs.bounded_degree_transcendence
import Proofs.bounded_degree_dependence
set_option autoImplicit false

open MvPolynomial Set

namespace transcendence_main_conjectures.injective_reindex_bounded_degree
open transcendence_main_conjectures.bounded_degree_dependence (quotient_space_type)
theorem multi_poly_index_map {L μ ν : Type} [Field L] {C : ℕ} {y : ν → L} {e : μ → ν} (he : Function.Injective e) {x : μ → L} (h : y ∘ e = x) {t : L} (v : quotient_space_type C x t) : quotient_space_type C y t := by
  obtain ⟨Q, ⟨d, c⟩, v⟩ := v
  refine ⟨rename e Q, ⟨(totalDegree_rename_le _ _).trans d, fun β => ?_⟩, by rw [aeval_rename, h, v]⟩
  by_cases z : (rename e Q).coeff β = 0
  · rw [z]
    exact Nat.zero_le _
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e Q β z
    rw [coeff_rename_mapDomain e he]
    exact c u

open derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J IntermediateField in
theorem bounded_degree_ratio_representation_injective_reindex_bounded_degree (rel : transcendence_main_conjectures.poly_property_implication) (valuation_derivation_vanishing : transcendence_main_conjectures.bounded_degree_vanishing_implies_membership) (irreducibility_preservation_implies_prime_ideal_consequence : transcendence_main_conjectures.implies_not) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (wd : derivation_frame_existence.primcodable_structure.bounded_coefficient_characterization) (ball_norm_equivalence : transcendence_main_conjectures.bounded_degree_representation_transcendence_main_conjectures) : transcendence_main_conjectures.nontrivial_extension_property := by
  obtain ⟨c₀, h₀, ball_norm_equivalence⟩ := ball_norm_equivalence
  obtain ⟨c₁, h₁, rel⟩ := rel
  obtain ⟨c₂, h₂, valuation_derivation_vanishing⟩ := valuation_derivation_vanishing
  refine ⟨fun σ => 4 * (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1) ^ (c₀ σ + 2 + c₁ (c₀ σ) + c₂ (c₀ σ + c₁ (c₀ σ)) + 1), (bounded_degree_dependence.swap_sum_components h₁ h₂).comp h₀, fun σ => ?_⟩
  obtain ⟨le, ball_norm_equivalence⟩ := ball_norm_equivalence σ
  beta_reduce
  generalize c₀ σ = τ at le ball_norm_equivalence ⊢
  have lc : τ ≤ 4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) := by
    have := bounded_degree_dependence.B_lt_C (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) le_rfl
    omega
  refine ⟨le.trans lc, ?_⟩
  intro k _ _ _ L W _ _ _ _ N hN X ξ cut gen h_convex_comb_3 tag_of ne trivial_type_class
  obtain ⟨w, top, H⟩ := ball_norm_equivalence k L W N hN X ξ cut gen h_convex_comb_3 tag_of ne
  obtain ⟨j₀⟩ := ne
  have nonarchimedean_valuation_sum_bound : ¬ Algebra.IsAlgebraic k W := fun _ => trivial_type_class (eq_bot_of_isAlgClosed_of_isAlgebraic ⊤)
  obtain ⟨n, z, D₀, m, g, poly_size_bound, du, m0, hm, g_at_base, poly_f, r1⟩ := tag_of
  have nN : n ≤ N := by
    obtain ⟨Y, hY⟩ := valuation_transcendence_adjoin_properties.basis_repr_decomposition ξ h_convex_comb_3
    simpa using ((poly_size_bound.1.map' j₀.injective).cardinalMk_le_trdeg.trans hY.cardinalMk_eq_trdeg.ge).trans (Cardinal.mk_set_le Y)
  have fg : field_extension_finitely_generated k W := valuation_transcendence_adjoin_properties.FG_preserved_under_equiv top
  obtain ⟨Y, hY⟩ := valuation_transcendence_adjoin_properties.basis_repr_decomposition w top
  obtain ⟨hn, s, ty⟩ := bounded_degree_dependence.top_index hY poly_size_bound
  obtain ⟨D, G_composition, -⟩ := (main_result_6_2 k W fg (Fin n) _ ty).1
  obtain ⟨eisenstein_lambert_series, left_kernel_of_one_minus_eps⟩ := (main_result_6_2 k W fg (Fin n) z poly_size_bound).2 _ D G_composition
  replace left_kernel_of_one_minus_eps := left_kernel_of_one_minus_eps D₀ ⟨fg, poly_size_bound, fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply⟩
  have gt_implies_trivial_gt : ∀ o : Option (Fin n), full_data_transcendence_bounded_freeness D m (fun _ => 1) (o.elim g (fun i => g * z i) * wronskian_2x2 D z ^ m) := fun o =>
    bounded_degree_dependence.non_degeneracy_transfer_matrix_transcendence (by cases o; exacts [poly_f, r1 _]) left_kernel_of_one_minus_eps
  have pair_zero_eq_eq := mul_ne_zero g_at_base (pow_ne_zero m eisenstein_lambert_series)
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  obtain ⟨π, li⟩ := (Fin.castLE_injective lc).hasLeftInverse
  refine ⟨n, nN.trans hN, m, hm, Sum.elim (w ∘ π) (w ∘ s), fun o => o.elim g (fun i => g * z i) * wronskian_2x2 D z ^ m, fun j => ?_⟩
  obtain ⟨a, b, ha, hb, hw⟩ := H j
  have range_x_subset_elim_x_y := rel τ k N (hN.trans le) X L ξ a b (cut.imp fun T h => ⟨fun A u => (h.1 A u).trans le, h.2⟩) gen ha hb
  have index_three : aeval ξ b ≠ 0 := fun e => trivial_type_class (top.symm.trans (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by
    rw [(_root_.map_eq_zero j).1 ((hw i).trans (by rw [e, div_zero]))]
    exact zero_mem _)))
  have real_span_lie : ∀ θ ∈ card_product_bound_T k w, ∃ A ≠ (0 : MvPolynomial (Fin (n + 1)) k), A.totalDegree ≤ c₁ τ ∧
      aeval (Fin.cons θ (w ∘ s) : Fin (n + 1) → W) A = 0 := fun θ h_aeval => by
    have sp : ∀ x ∈ card_product_bound_T k w, j x ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) := fun x h =>
      Submodule.mem_comap.1 <| (Submodule.span_le (p := Submodule.comap j.toLinearMap (Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b)))).2 (range_subset_iff.2 fun i =>
        show j (w i) ∈ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ b) from Submodule.subset_span ⟨i, (hw i).symm⟩) h
    obtain ⟨A, e_two_arg_function, dA, eA⟩ := range_x_subset_elim_x_y (n + 1) (by simpa using hn) (j ∘ Fin.cons θ (w ∘ s))
      (Fin.cases (sp _ h_aeval) fun i => sp _ (Submodule.subset_span ⟨s i, rfl⟩)) (bounded_degree_dependence.eval_zero_implies_coefficient_zero j ty _)
    exact ⟨A, e_two_arg_function, dA, (_root_.map_eq_zero j).1 ((comp_aeval_apply _ j A).trans eA)⟩
  obtain ⟨d, d0, hd⟩ := valuation_derivation_vanishing (τ + c₁ τ) τ (by omega) m (by omega) k W fg (Fin n) _ D G_composition w (range_comp_subset_range _ _) top fun θ h_aeval =>
    let ⟨_, e_two_arg_function, dA, eA⟩ := real_span_lie θ h_aeval
    bounded_degree_dependence.opt _ _ e_two_arg_function (dA.trans (Nat.le_add_left _ _)) eA
  obtain ⟨κ, -, h1, h2⟩ := bounded_degree_dependence.preserved_under_map_commutation_under_algebra_map (B := τ + 2 + c₁ τ + c₂ (τ + c₁ τ)) j (hN.trans le) hn (by omega) 0 ξ a b ha hb index_three w hw s ty.1
    (fun l => (real_span_lie _ (Submodule.subset_span ⟨l, rfl⟩)).imp fun A h => ⟨h.1, h.2.1.trans (by omega), h.2.2⟩)
    (fun o => o.elim g (fun i => g * z i) * wronskian_2x2 D z ^ m) d0 fun o => (bounded_degree_dependence.map_aeval_2 w _ _ (hd _ fun O height_data_distance => by
      rcases o with _ | o
      · have := (height_function_diameter_properties_from_analyticity k W fg (Fin n) _ D G_composition O height_data_distance).1.pow m
        rw [mul_one, one_pow, ← pow_mul, Fintype.card_fin] at this
        exact this.mono ((pow_le_pow_left' (log_height_monomial_bound (range_comp_subset_range _ _)) _).trans
          (pow_le_pow_right' (height_one_le_derivation_approximation_framework _ _) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))))
      · exact (gt_implies_trivial_gt o O height_data_distance).mono (one_le_pow_of_one_le' (height_one_le_derivation_approximation_framework _ _) _))).imp fun P h => ⟨h.1.trans (by omega), h.2⟩
  have theta_term_vanishing_ideal_cone_geometry : ∀ {μ : Type} [Fintype μ] {C : ℕ} {y : μ → L} {t : L}, quotient_space_type C y t → derivation_frame_existence.primcodable_structure.Val C y t := fun ⟨Q, h, e⟩ =>
    ⟨Q, (wd _ Q _).1 h.1 h.2, e⟩
  have h3 := fun l => (h1 l).imp (fun ⟨c, c0, v, e⟩ => (⟨c, c0, fun l => theta_term_vanishing_ideal_cone_geometry (v l), e⟩ : derivation_frame_existence.primcodable_structure.polynomial_data_structure _ _ _))
    fun ⟨t, t0, v, v'⟩ => (⟨t, t0, theta_term_vanishing_ideal_cone_geometry v, theta_term_vanishing_ideal_cone_geometry v'⟩ : derivation_frame_existence.primcodable_structure.scaled_val_at_bound _ _ _)
  have he := Function.injective_id.sumMap ((Fin.castLE_injective lc).sumMap (Function.injective_id (α := Fin n)))
    (α := Fin (4 * (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1) ^ (τ + 2 + c₁ τ + c₂ (τ + c₁ τ) + 1)))
  have hx : Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim (w ∘ π) (w ∘ s)) ∘ Sum.map id (Sum.map (Fin.castLE lc) id) =
      Sum.elim (algebraMap k L ∘ κ) (j ∘ Sum.elim w (w ∘ s)) := funext fun i => by
    rcases i with i | i | i
    exacts [rfl, congrArg (fun l => j (w l)) (li i), rfl]
  refine ⟨κ, top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨.inl (i.castLE lc), congrArg w (li i)⟩))), ty, ?_,
    ⟨Nat.pos_of_ne_zero fun e => nonarchimedean_valuation_sum_bound (poly_size_bound.isEmpty_iff_isAlgebraic.1 ⟨fun i => by have := i.2; omega⟩), m0, (_root_.map_ne_zero j).2 pair_zero_eq_eq,
      Sum.forall.2 ⟨fun i => h3 (π i), fun i => h3 (s i)⟩, fun o => let ⟨t, t0, v, v'⟩ := h2 o; ⟨t, t0, theta_term_vanishing_ideal_cone_geometry (multi_poly_index_map he hx v), theta_term_vanishing_ideal_cone_geometry (multi_poly_index_map he hx v')⟩⟩,
    fun o p => irreducibility_preservation_implies_prime_ideal_consequence k W fg (Fin n) _ D G_composition m _ p (gt_implies_trivial_gt o)⟩
  convert poly_size_bound.1 using 2 with i
  exact (div_eq_iff pair_zero_eq_eq).2 (show g * z i * wronskian_2x2 D z ^ m = _ by ring)
end transcendence_main_conjectures.injective_reindex_bounded_degree
