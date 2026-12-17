module

public import Proofs.truncation_filtration
public import Proofs.parallel_busemann_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section Products
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
  {Z : ∀ α, product_finite_type → Γ α} {x y V : σ → W.M.F}
theorem bilinear_distributivity_over_sum (h : mutually_independent Z) (hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_fixed_point (Z α) (x α)) (hV : ∀ α, is_nonpositive_on_special_set (V α) ∧ stabilizer_of_fixed_point (Z α) (V α))
    (hs : ∀ α, is_nonpositive_on_special_set (x α ⊞₂ V α)) (t : ℝ≥0) :
    box_finset_sum Finset.univ x ⊞₂ t • box_finset_sum Finset.univ V = box_finset_sum Finset.univ fun α => x α ⊞₂ t • V α := by
  obtain ⟨Z', -, ind⟩ := spanning_set_contains_basis Unit (Loc.Sub_prod h.1)
  rw [finsum_smul_distrib_probabilistic_independence_bounds]
  refine (independent_sum_with_external_distance h ind.symm (fun α => (cone_span_is_submonoid (x α) (V α)).cone_mem_cone) ?_ (fun α => ⟨1, 0, by simp⟩)
    (fun α => ⟨0, t, by simp⟩) (config_range_nonempty_closed Z').1.zero (config_range_nonempty_closed Z').1.zero).2.2.2
  rintro α _ ⟨a, b, rfl⟩
  exact ⟨preserved_under_nonneg_combination (hx α).1 (hV α).1 (hs α) (fun u hu => ⟨(hx α).1.inner_prod_null_atom ((hx α).2.fixes_implies_periodic (h.1 α)) hu,
      (hV α).1.inner_prod_null_atom ((hV α).2.fixes_implies_periodic (h.1 α)) hu⟩) a b,
    (config_range_nonempty_closed _).1.box _ ((config_range_nonempty_closed _).1.smul a _ (hx α).2) _ ((config_range_nonempty_closed _).1.smul b _ (hV α).2)⟩

theorem cond_ineq_sum_product (h : mutually_independent Z) (hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_fixed_point (Z α) (x α)) (hy : ∀ α, is_nonpositive_on_special_set (y α) ∧ stabilizer_of_fixed_point (Z α) (y α))
    (hV : ∀ α, is_nonpositive_on_special_set (V α) ∧ stabilizer_of_fixed_point (Z α) (V α)) (sum_x_coords : ∀ α, is_nonpositive_on_special_set (x α ⊞₂ V α)) (option_polynomial_system : ∀ α, is_nonpositive_on_special_set (y α ⊞₂ V α))
    (of_target : ∀ α, witt_congruence_pair (V α) (x α) (y α)) : witt_congruence_pair (box_finset_sum Finset.univ V) (box_finset_sum Finset.univ x) (box_finset_sum Finset.univ y) := by
  refine parallel_iff_tendsto.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_)
    (by simpa using tendsto_finsetSum Finset.univ fun α _ => parallel_iff_tendsto.1 (of_target α)))
  rw [bilinear_distributivity_over_sum h hx hV sum_x_coords, bilinear_distributivity_over_sum h hy hV option_polynomial_system]
  exact finset_barycenter_lipschitz _ _ _

theorem indep_meet_join_left_absorb {Δ Θ : Type} {Y : product_finite_type → Δ} {Y' : product_finite_type → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F} (hN : is_nonpositive_on_special_set V)
    (hV : stabilizer_of_fixed_point Y V) (h_stabilizer_3 : stabilizer_of_fixed_point Y' Ξ) (hx : stabilizer_of_fixed_point Y' x) (hy : stabilizer_of_fixed_point Y' y) : transport_cost_probabilistic_independence_bounds (V ⊞₂ Ξ) x y = transport_cost_probabilistic_independence_bounds Ξ x y := by
  refine congrArg iInf (funext fun t => ?_)
  have hN := hN.smul t
  have hV := (config_range_nonempty_closed Y).1.smul t _ hV
  have h_stabilizer_3 := (config_range_nonempty_closed Y').1.smul t _ h_stabilizer_3
  have split : ∀ z : W.M.F, stabilizer_of_fixed_point Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) := fun z hz => by
    rw [smul_sup_x, add2_comm z, add2_comm z, (isometry_and_assoc_independent h hN hV h_stabilizer_3 hz).2]
  rw [split x hx, split y hy, (isometry_and_assoc_independent h hN hV ((config_range_nonempty_closed Y').1.box _ hx _ h_stabilizer_3) ((config_range_nonempty_closed Y').1.box _ hy _ h_stabilizer_3)).1]
end Products

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {σ : Type} [Fintype σ] [DecidableEq σ]
  {n : ℕ}

theorem trunc_measurable_and_integrable {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E) : is_nonpositive_on_special_set (taylor_expand_map W n E) ∧ stabilizer_of_fixed_point E (taylor_expand_map W n E) := by
  obtain ⟨E', -, ind⟩ := spanning_set_contains_basis Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.indep_exists_block ind.symm
  obtain ⟨D⟩ := exp_tower_bound (W := W)
  exact (base_and_box_sum_properties (D := D) hE hB).2.1

theorem cond_exp_invariant_under_embedding {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : stabilizer_of_fixed_point (fun ω β => E (i β) ω) x) (hy : stabilizer_of_fixed_point (fun ω β => E (i β) ω) y) :
    transport_cost_probabilistic_independence_bounds (m_f_from_family W n E) x y = transport_cost_probabilistic_independence_bounds (m_f_from_family W n (E ∘ i)) x y := by
  obtain ⟨D⟩ := exp_tower_bound (W := W)
  obtain ⟨𝒦, h⟩ := filtration_exists D hE
  have frobenius_twist_def := fun α => trunc_measurable_and_integrable (W := W) ((indep_pi_family_iff.1 hE).1 α)
  have split : m_f_from_family W n E = (box_finset_sum (Finset.univ.map i)ᶜ fun α => taylor_expand_map W n (E α)) ⊞₂ m_f_from_family W n (E ∘ i) := by
    rw [m_f_from_family, m_f_from_family, ← Finset.union_compl (Finset.univ.map i), h.flat.sum_over_disjoint_union disjoint_compl_right fun α _ => h.frobenius_twist_def α,
      h.flat.sum_map_embedding i fun β _ => h.frobenius_twist_def _, add2_comm]
    rfl
  have ind : Indep (fun ω (α : ((Finset.univ.map i)ᶜ : Finset σ)) => E α ω) fun ω β => E (i β) ω :=
    independence_from_predicate_split hE (· ∈ (Finset.univ.map i)ᶜ) (fun _ _ e => funext fun α => e α α.2)
      fun _ _ e => funext fun β => e _ (by simp)
  rw [split]
  exact indep_meet_join_left_absorb ind (h.phi_satisfies_property _ (h.flat.finsum_mem_cone fun α _ => h.frobenius_twist_def α))
    ((config_range_nonempty_closed _).1.box_finset_sum fun α hα => (frobenius_twist_def α).2.mono fun _ _ e => congrFun e ⟨α, hα⟩)
    ((config_range_nonempty_closed _).1.box_finset_sum fun β _ => (frobenius_twist_def (i β)).2.mono fun _ _ e => congrFun e β) hx hy

private theorem fin_n_prod_distrib {E L : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) (hL : equivalence_of_kernels E L)
    {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, measurable_bdd_above_condition p (γ α i)) (t : ℝ≥0) :
    (box_finset_sum Finset.univ fun α => digit_weighted_sum D n (γ α) (L α)) ⊞₂ ((Fintype.card σ : ℝ≥0) * t) • m_f_from_family W n E =
      box_finset_sum Finset.univ fun α => box_finset_sum (Finset.range n) fun i =>
        D.convolution_identity_D (γ α i) (zmod_digit_extraction p i ∘ L α) ⊞₂ t • kernel_quotient_path_construction W (truncation_mod_p_pow_i i E) := by
  obtain ⟨𝒦, h⟩ := filtration_exists D (hL.pair_AD_satisfies hE)
  have low : ∀ i ∈ Finset.range n, t • kernel_quotient_path_construction W (truncation_mod_p_pow_i i E) ∈ 𝒦 := fun i hi =>
    h.flat.smul t _ (hL.truncation_sigma_eq_under_equiv (W := W) (Finset.mem_range.1 hi).le ▸ h.low (Finset.mem_range.1 hi).le)
  rw [mul_smul, ← Finset.card_univ, ← constant_sum_scalar, joint_sigma_eq_sup_of_truncations hE, finsum_smul_distrib_probabilistic_independence_bounds,
    ← h.flat.finsum_distrib (fun α _ => h.digit_weighted_sum (hγ α) α) fun _ _ => h.flat.finsum_mem_cone low]
  exact finsum_congr_probabilistic_independence_bounds fun α _ => (h.flat.finsum_distrib (fun i hi => h.convolution_identity_D (hγ α i) α i (Finset.mem_range.1 hi)) low).symm

theorem cond_exp_unit_matrix_invariance {E : σ → product_finite_type → ZMod (p ^ (n + 1))} (hE : uniform_random_variable fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, measurable_bdd_above_condition p (γ α i)) :
    witt_congruence_pair (m_f_from_family W (n + 1) E) (box_finset_sum Finset.univ fun α => digit_weighted_sum D (n + 1) (γ α) (linear_map_preserves_reduction (g α) E))
      (box_finset_sum Finset.univ fun α => digit_weighted_sum D (n + 1) (γ α) (decode_witt_vector_to_tuple (g α) E)) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, ∀ α, ∀ i < n + 1, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ t := by
    choose b hb using fun a : σ × Fin (n + 1) => (hγ a.1 a.2).2
    obtain ⟨t, ht⟩ := Finite.exists_le b
    exact ⟨t, fun α i hi μ hμ => (hb (α, ⟨i, hi⟩) ⟨μ, hμ, rfl⟩).trans (ht _)⟩
  have T_r_determine_point := decode_transform_preserves_equivalence E hg
  refine shifted_equality_implies_parallel (t := Fintype.card σ * t) ?_
  rw [fin_n_prod_distrib hE (unit_matrix_transform_preserves_equivalence E hg) hγ, fin_n_prod_distrib hE T_r_determine_point hγ]
  refine finsum_congr_probabilistic_independence_bounds fun α _ => finsum_congr_probabilistic_independence_bounds fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  obtain ⟨κ, hκ⟩ := polynomial_mod_p_lift hi (g α)
  have ind : Indep (zmod_digit_extraction p i ∘ decode_witt_vector_to_tuple (g α) E) (truncation_mod_p_pow_i i E) := (low_high_truncation_independent (T_r_determine_point.pair_AD_satisfies hE) hi.le).symm.mono
    (fun _ _ e => congrFun e ⟨(α, ⟨i, hi⟩), le_rfl⟩) fun ω ω' e => funext ((T_r_determine_point i hi.le ω ω').2 (congrFun e))
  rw [← equiv_independent_smoothing_identity (D.eqv _ (hγ α i)) (D.G_le_W (hγ α i) (ht α i hi))
    ((indep_pi_family_iff.1 (multivariate_unit_transfer (T_r_determine_point.pair_AD_satisfies hE))).1 (α, ⟨i, hi⟩)) ind κ, truncation_composes_with_decode _ _ hi]
  exact congrArg (fun e => D.convolution_identity_D (γ α i) e ⊞₂ _) (funext fun ω => hκ fun β => E β ω)

theorem cond_exp_transfer_via_unit_matrix {E : σ → product_finite_type → ZMod (p ^ (n + 1))} (hE : uniform_random_variable fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0} (hγ : ∀ α i, measurable_bdd_above_condition p (γ α i))
    {x : σ → W.M.F} (hx : ∀ α, stabilizer_of_fixed_point (linear_map_preserves_reduction (g α) E) (x α))
    (h : ∀ α, witt_congruence_pair (taylor_expand_map W (n + 1) (linear_map_preserves_reduction (g α) E)) (x α) (digit_weighted_sum D (n + 1) (γ α) (linear_map_preserves_reduction (g α) E))) (hp : 3 ≤ p) :
    witt_congruence_pair (m_f_from_family W (n + 1) E) (box_finset_sum Finset.univ x)
      (box_finset_sum Finset.univ fun α => digit_weighted_sum D (n + 1) (γ α) (decode_witt_vector_to_tuple (g α) E)) := by
  obtain ⟨pair_AD_satisfies, ind⟩ := indep_pi_family_iff.1 ((unit_matrix_transform_preserves_equivalence E hg).pair_AD_satisfies hE)
  have iterate_99 := fun α => ((h α).zmod_digit_extraction (pair_AD_satisfies α) hp (hγ α)).1
  have ny := fun α => ((witt_congruence_pair.Le_refl _ (digit_weighted_sum D (n + 1) (γ α) (linear_map_preserves_reduction (g α) E))).zmod_digit_extraction (pair_AD_satisfies α) hp (hγ α)).1
  have := cond_ineq_sum_product ind (fun α => ⟨by simpa using iterate_99 α 0, hx α⟩)
    (fun α => ⟨by simpa using ny α 0, (weighted_measure_well_defined (hγ α)).eqv.holds_operator_norm_indicator_properties (pair_AD_satisfies α)⟩) (fun α => trunc_measurable_and_integrable (pair_AD_satisfies α))
    (fun α => by simpa using iterate_99 α 1) (fun α => by simpa using ny α 1) h
  refine witt_congruence_pair.trans ?_ (cond_exp_unit_matrix_invariance hE hg hγ)
  rwa [← (unit_matrix_transform_preserves_equivalence E hg).eval_generator hE]

end entropy_decomposition_determinant.probabilistic_independence_bounds
