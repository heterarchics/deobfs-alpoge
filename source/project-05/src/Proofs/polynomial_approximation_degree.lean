module
public import Proofs.transcendence_setup
public import Proofs.ramification_base_change
public import Proofs.equivalence_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_b
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_total_degree_bound_galois_descent_height_bounds {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have H_product_rule : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact H_product_rule.trans (Nat.mul_le_mul_right D this)

private theorem aeval_composition_with_constants {k E T : Type} [Field k] [Field E] [Algebra k E] [CommRing T] [Algebra k T]
    [Algebra E T] [IsScalarTower k E T] {r : ℕ} (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => algebraMap E T (c m)) p := by
  have := tensor_product_transcendence_degree.aeval_alg_hom_commute ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_sum_elim_eq_2 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => algebraMap E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_sum_elim_eq_2, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem exists_coefficients_preserving_nonvanishing (S : number_field_setup) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {b : Fin (S.r + 1)} {v : Fin (S.r + 1) → L} (boolean_component_weight : S.ω.base_point_condition b v)
    (R : MvPolynomial (Fin (S.r + 1)) S.E) (hR : aeval v R ≠ 0) :
    ∃ c : Fin (S.r + 1) → S.E, S.ω.base_point_condition b c ∧ aeval c R ≠ 0 ∧ def_specialization S.E v c := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let A := (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let vA : Fin (S.r + 1) → A := fun l => ⟨v l, X l, aeval_X v l⟩
  have h_aeval_bound : ∀ p : MvPolynomial (Fin (S.r + 1)) S.E, ((aeval vA p : A) : L) = aeval v p := fun p =>
    (tensor_product_transcendence_degree.aeval_alg_hom_commute A.val vA p).symm
  haveI : Algebra.FiniteType S.E A := Algebra.FiniteType.of_surjective
    (aeval v : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
  have hRA : aeval vA R ≠ 0 := fun h0 => hR (by rw [← h_aeval_bound, h0]; rfl)
  obtain ⟨φ, hφ⟩ := def_main_prop_8.nonzero_element_survives_alg_closed_map_tensor_product_transcendence_degree (E := S.E) hRA
  have homogeneous_submodule_as_span : def_specialization S.E v fun l => φ (vA l) := by
    intro p hp
    have h1 : aeval vA p = 0 := Subtype.val_injective (by rw [h_aeval_bound, hp]; rfl)
    rw [tensor_product_transcendence_degree.aeval_alg_hom_commute φ vA p, h1, map_zero]
  refine ⟨fun l => φ (vA l), ⟨boolean_component_weight.1, ?_, fun i => ?_⟩, by rwa [tensor_product_transcendence_degree.aeval_alg_hom_commute], homogeneous_submodule_as_span⟩
  · have : vA b = 1 := Subtype.ext boolean_component_weight.2.1
    simp [this]
  · have h := homogeneous_submodule_as_span (map (algebraMap S.k S.E) (S.ρ i)) (by rw [aeval_map_algebraMap]; exact boolean_component_weight.2.2 i)
    rwa [aeval_map_algebraMap] at h

private theorem valuation_extension_universal (S : number_field_setup) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.pointed_stalk_hom K₀} (hloc : S.frobenius_twisted_vector Z = Set.univ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.pointed_stalk_hom L) : Z.structure_equivalence_under_substitution S.E δ := by
  intro Q e hQ h0
  by_contra kernel_nonzero
  obtain ⟨b, v, boolean_component_weight, h_delta_v_le⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous δ
  obtain ⟨c, hc, mat_vec_eq_delta, -⟩ := exists_coefficients_preserving_nonvanishing S boolean_component_weight Q
    (def_main_prop_8.aeval_nonzero_preserved_under_vanishing (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation δ) h_delta_v_le hQ kernel_nonzero)
  obtain ⟨p, hp⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hc.2.2
    ⟨b, hc.1, by rw [hc.2.1]; exact one_ne_zero⟩
  have h_div_2 : Z.structure_equivalence_under_substitution S.E p := by
    have : p ∈ S.frobenius_twisted_vector Z := hloc ▸ Set.mem_univ p
    exact this
  exact def_main_prop_8.aeval_nonzero_preserved_under_vanishing hp (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation p) hQ mat_vec_eq_delta (h_div_2 Q e hQ h0)

theorem main_approximation_result_bounded_dependence_auxiliary (S : number_field_setup) {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) {K₀ : Type} [Field K₀]
    [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.pointed_stalk_hom K₀} {orthogonal_pair_l : Fin (S.r + 1)}
    {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.base_point_condition orthogonal_pair_l ζ) (h_inj : Z.compatibility_condition_extension_data_boundedness ζ) (hloc : S.frobenius_twisted_vector Z = Set.univ)
    {q : MvPolynomial (Fin (S.r + 1)) ℤ} (hq : bounded_height_number_field_structure g q) (h_q_bound : aeval ζ q ≠ 0) {M : Type} [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (Y : S.G.pointed_stalk_hom M) :
    ∃ P : MvPolynomial (Fin (S.r + 1)) S.E, P.totalDegree ≤ (g + 1) * (g + 1) ∧ aeval ζ P ≠ 0 ∧
      ∀ (s : S.G.pointed_stalk_hom S.E) (y : Fin (S.r + 1) → S.E), s.compatibility_condition_extension_data_boundedness y → y orthogonal_pair_l = 1 → aeval y P ≠ 0 →
        ∃ x, (Y - S.const M s).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0 := by
  classical
  obtain ⟨_, -, h_closed_bound⟩ := hS
  set e_poly : MvPolynomial (Fin (S.r + 1)) S.E := map (algebraMap ℤ S.E) q with h_q_exists_6
  have h_aeval_eq_3 : ∀ {R : Type} [CommRing R] [Algebra S.E R] (y : Fin (S.r + 1) → R), aeval y e_poly = aeval y q :=
    fun y => aeval_map_algebraMap _ _ _
  have hq_bound : e_poly.totalDegree ≤ g := (Finset.sup_mono (support_map_subset _ q)).trans hq.1
  obtain ⟨to_rat_alg_hom, h_choose_q, h_28⟩ := exists_homogeneous_component_matching_at_coordinate e_poly orthogonal_pair_l e_poly.totalDegree le_rfl
  set Q : MvPolynomial (Fin (S.r + 1)) S.E := X orthogonal_pair_l * to_rat_alg_hom with q_zero_eq
  have hQ : Q.IsHomogeneous (1 + e_poly.totalDegree) := (isHomogeneous_X S.E orthogonal_pair_l).mul h_choose_q
  have h_q_plus_one_bound : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y orthogonal_pair_l = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [q_zero_eq, map_mul, aeval_X, hy, one_mul, h_28 R y hy, h_aeval_eq_3]
  have h_log_height_nonneg_2 : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y orthogonal_pair_l = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [q_zero_eq, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra S.E R] (y : Fin (S.r + 1) → R), y orthogonal_pair_l ≠ 0 →
      aeval y Q = y orthogonal_pair_l ^ (1 + e_poly.totalDegree) * aeval ((y orthogonal_pair_l)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_q_plus_one_bound _ (by simp [hy]), tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  obtain ⟨o, x, hxc, exponent_bound_2⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous Y
  obtain ⟨x₀, continuous_circle, -, hxx₀⟩ := exists_coefficients_preserving_nonvanishing S hxc 1 (by simp)
  obtain ⟨X₀, h_x_nonneg⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous continuous_circle.2.2
    ⟨o, continuous_circle.1, by rw [continuous_circle.2.1]; exact one_ne_zero⟩
  set W : S.G.pointed_stalk_hom K₀ := S.const K₀ X₀ - Z with hW
  have hZW : Z.structure_equivalence_under_substitution S.E W := valuation_extension_universal S hloc W
  obtain ⟨b, v, hvc, aeval_sum_elim_eq⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous W
  have h_transitive : ζ b ≠ 0 := hZW.ne_zero_of_equiv h_inj aeval_sum_elim_eq (by rw [hvc.2.1]; exact one_ne_zero)
  have compat_smul : Z.compatibility_condition_extension_data_boundedness ((ζ b)⁻¹ • ζ) := h_inj.smul (inv_ne_zero h_transitive)
  have zeta_inv_smul : ((ζ b)⁻¹ • ζ) b = 1 := by simp [h_transitive]
  have hsub : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) X₀ - W).compatibility_condition_extension_data_boundedness ((ζ b)⁻¹ • ζ) := by
    change (S.const K₀ X₀ - (S.const K₀ X₀ - Z)).compatibility_condition_extension_data_boundedness _
    rw [sub_sub_cancel]
    exact compat_smul
  have sep_implies_finite : W.structure_equivalence_under_substitution S.E Z := hZW.eq_of_specialization_with_trdeg_bound compat_smul aeval_sum_elim_eq zeta_inv_smul hvc.2.1
    (def_main_prop_8.trdeg_bound_from_difference_kernel S.G S.homogeneous aeval_sum_elim_eq X₀ hsub zeta_inv_smul)
  have h_weighted_eq : aeval Z.1.rep Q ≠ 0 := def_main_prop_8.aeval_nonzero_preserved_under_vanishing h_inj (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation Z) hQ
    (by rw [h_q_plus_one_bound ζ hζ.2.1]; exact h_q_bound)
  have hQW : aeval W.1.rep Q ≠ 0 := fun h0 => h_weighted_eq (sep_implies_finite Q _ hQ h0)
  have h_boundedness_3 : (S.const K₀ X₀).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E K₀ (x₀ l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) h_x_nonneg
  obtain ⟨j, relative_measure_of_cell_submodule, hjl⟩ := S.G.complete K₀ (S.const K₀ X₀) Z _ _ h_boundedness_3 h_inj
  have theorem_aux := S.G.sound K₀ (S.const K₀ X₀) Z _ _ h_boundedness_3 h_inj j relative_measure_of_cell_submodule hjl
  have hT : aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E K₀ (x₀ m)) ζ) (S.G.law j l)) Q ≠ 0 :=
    def_main_prop_8.aeval_nonzero_preserved_under_vanishing (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation W) theorem_aux hQ hQW
  let spectral_decomposition_core : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim (fun m => C (x₀ m)) X) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_indep_family : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t spectral_decomposition_core = aeval (fun l => aeval (Sum.elim (fun m => algebraMap S.E R (x₀ m)) t) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [spectral_decomposition_core, aeval_bind₁, def_main_prop_8.aeval_composition_scalar_tower_valuation_subring_evaluation_bounds]
  obtain ⟨y₀, h_coeff_relation, h_mem_iunion, h_coeff_nonvanishing⟩ := exists_coefficients_preserving_nonvanishing S hζ spectral_decomposition_core (by rw [h_indep_family]; exact hT)
  rw [h_indep_family] at h_mem_iunion
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h_mem_iunion
  let total_rank_sum : MvPolynomial (Fin (S.r + 1)) S.E :=
    bind₁ (fun l => (aeval (Sum.elim X fun m => C (y₀ m)) (S.G.law j l) : MvPolynomial (Fin (S.r + 1)) S.E)) Q
  have h_matrix_eq : ∀ {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (t : Fin (S.r + 1) → R),
      aeval t total_rank_sum = aeval (fun l => aeval (Sum.elim t fun m => algebraMap S.E R (y₀ m)) (S.G.law j l)) Q := by
    intro R _ _ _ _ t
    simp only [total_rank_sum, aeval_bind₁, aeval_composition_with_constants]
  have h_aeval_ne_zero_13 : aeval x total_rank_sum ≠ 0 := by
    intro h0
    have h1 := hxx₀ total_rank_sum h0
    rw [h_matrix_eq] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h_mem_iunion h1
  let f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) M := fun l =>
    aeval (Sum.elim (fun m => C (x m)) X) (S.G.law j l)
  let F : MvPolynomial (Fin (S.r + 1)) M := aeval f Q
  have hF : ∀ t : Fin (S.r + 1) → M, aeval t F = aeval (fun l => aeval (Sum.elim x t) (S.G.law j l)) Q := by
    intro t
    have h1 := congrArg (fun φ => φ Q) (comp_aeval (R := S.E) (f := f)
      ((aeval t : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1
    rw [h1]
    congr 2
    funext l
    simp only [f, def_main_prop_8.aeval_composition_scalar_tower_valuation_subring_evaluation_bounds, Algebra.algebraMap_self, RingHom.id_apply]
  have h_aeval_nonzero_3 : aeval (fun l => algebraMap S.E M (y₀ l)) F ≠ 0 := by
    rw [hF]; rw [h_matrix_eq] at h_aeval_ne_zero_13; exact h_aeval_ne_zero_13
  obtain ⟨lam, is_homogeneous_2⟩ : ∃ lam : Module.Dual S.E M, lam (aeval (fun l => algebraMap S.E M (y₀ l)) F) ≠ 0 := by
    by_contra! h
    exact h_aeval_nonzero_3 ((Module.forall_dual_apply_eq_zero_iff S.E _).1 h)
  let P : MvPolynomial (Fin (S.r + 1)) S.E := ∑ d ∈ F.support, monomial d (lam (F.coeff d))
  have hP : ∀ y : Fin (S.r + 1) → S.E, aeval y P = lam (aeval (fun l => algebraMap S.E M (y l)) F) := by
    intro y
    conv_rhs => rw [F.as_sum]
    simp only [P, map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    have H_product_rule : (d.prod fun i k => algebraMap S.E M (y i) ^ k) = algebraMap S.E M (d.prod fun i k => y i ^ k) := by
      simp only [Finsupp.prod, map_prod, map_pow]
    rw [H_product_rule, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hPdeg : P.totalDegree ≤ F.totalDegree := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hd)
  have h_congruence_law : ∀ l, (S.G.law j l).totalDegree ≤ g := by
    intro l
    obtain ⟨ql, q_ne_zero_2, h_ql_bound⟩ := h_closed_bound j l
    rw [← h_ql_bound]
    refine (aeval_total_degree_bound_galois_descent_height_bounds (D := 1) _ (fun o => ?_) ql).trans (by simpa using q_ne_zero_2.1)
    rcases o with _ | i
    · simp
    · simp [totalDegree_X]
  have h_eq_aeval : ∀ l, (f l).totalDegree ≤ g := by
    intro l
    refine (aeval_total_degree_bound_galois_descent_height_bounds (D := 1) _ (fun i => ?_) _).trans (by simpa using h_congruence_law l)
    rcases i with i | i
    · simp
    · simp [totalDegree_X]
  have h_approx_5 : F.totalDegree ≤ (g + 1) * (g + 1) := by
    refine (aeval_total_degree_bound_galois_descent_height_bounds f h_eq_aeval Q).trans ?_
    have hq_exists := hQ.totalDegree_le
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨P, hPdeg.trans h_approx_5, fun h0 => is_homogeneous_2 (by rw [← hP]; exact h_coeff_nonvanishing P h0), ?_⟩
  intro s y hs hy1 h_deriv_approx
  rw [hP, hF] at h_deriv_approx
  set psi_beta : Fin (S.r + 1) → M := fun l => aeval (Sum.elim x fun m => algebraMap S.E M (y m)) (S.G.law j l) with h_mul_self_sqrt
  have h_q_exists_5 : aeval psi_beta Q ≠ 0 := fun h0 => h_deriv_approx (by rw [h0, map_zero])
  have cons_le_sum_pairs : psi_beta orthogonal_pair_l ≠ 0 := fun h0 => h_q_exists_5 (h_log_height_nonneg_2 psi_beta h0)
  have b_mem_m : (S.const M s).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E M (y l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E M) hs
  have hXs : (Y - S.const M s).compatibility_condition_extension_data_boundedness psi_beta := S.G.sound M Y (S.const M s) _ _ exponent_bound_2 b_mem_m j orthogonal_pair_l cons_le_sum_pairs
  refine ⟨(psi_beta orthogonal_pair_l)⁻¹ • psi_beta, hXs.smul (inv_ne_zero cons_le_sum_pairs), by simp [cons_le_sum_pairs], ?_⟩
  rw [hQs psi_beta cons_le_sum_pairs] at h_q_exists_5
  exact right_ne_zero_of_mul h_q_exists_5

end valuation_height_bounds_4.derivation_height_main.step_unconditional_bound_b
