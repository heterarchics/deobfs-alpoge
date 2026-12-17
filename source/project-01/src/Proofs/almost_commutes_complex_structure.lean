import Proofs.spectral_operator_sl2

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Complex
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open operator_data_spectral_sl2_analytic
namespace uniform_bounded_choice
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {J : ℕ → S →L[ℂ] S} {X Y : Module.End ℂ S} {P : operator_data_spectral_sl2_analytic S} {u : Completion S}
def good_basis_data (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) ∧ ∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖
theorem good_basis_data.add (a : good_basis_data J X) (b : good_basis_data J Y) : good_basis_data J (X + Y) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    obtain ⟨C', q⟩ := b.1 k
    exact ⟨C + C', fun u => by rw [LinearMap.add_apply, add_mul]; exact (norm_add_le _ _).trans (add_le_add (p u) (q u))⟩
  · obtain ⟨C, p⟩ := a.2
    obtain ⟨C', q⟩ := b.2
    refine ⟨C + C', fun k u => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (p k u) (q k u))
theorem good_basis_data.smul (a : good_basis_data J X) (c : ℂ) : good_basis_data J (c • X) := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, p⟩ := a.1 k
    exact ⟨‖c‖ * C, fun u => by rw [LinearMap.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p u) (norm_nonneg c)⟩
  · obtain ⟨C, p⟩ := a.2
    exact ⟨‖c‖ * C, fun k u => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (p k u) (norm_nonneg c)⟩
theorem good_basis_data.computable_rep_preserved_under_eq (a : good_basis_data J X) (e : ∀ u, X u = Y u) : good_basis_data J Y := (LinearMap.ext e : X = Y) ▸ a
def G (P : operator_data_spectral_sl2_analytic S) (J : ℕ → S →L[ℂ] S) (X : Module.End ℂ S) : Prop := ∀ a ∈ P.adjoin_algebraic_of_algebraically_independent, ∀ b ∈ P.adjoin_algebraic_of_algebraically_independent, good_basis_data J (to_end a * X * to_end b)
theorem G.add (p : G P J X) (q : G P J Y) : G P J (X + Y) := fun a ha b hb => by rw [mul_add, add_mul]; exact (p a ha b hb).add (q a ha b hb)
theorem G.smul (p : G P J X) (c : ℂ) : G P J (c • X) := fun a ha b hb => by rw [mul_smul_comm, smul_mul_assoc]; exact (p a ha b hb).smul c
theorem G.int_neg_primrec (p : G P J X) : G P J (-X) := neg_one_smul ℂ X ▸ p.smul (-1)
theorem G.sub_2 (p : G P J X) (q : G P J Y) : G P J (X - Y) := by rw [sub_eq_add_neg]; exact p.add q.int_neg_primrec
theorem G.fst_2 (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.adjoin_algebraic_of_algebraically_independent) : G P J (to_end c * X) := fun a ha b hb => (p (a * c) (mul_mem ha hc) b hb).computable_rep_preserved_under_eq fun _ => rfl
theorem G.r (p : G P J X) {c : S →L[ℂ] S} (hc : c ∈ P.adjoin_algebraic_of_algebraically_independent) : G P J (X * to_end c) := fun a ha b hb => (p a ha (c * b) (mul_mem hc hb)).computable_rep_preserved_under_eq fun _ => rfl
theorem G.support_constraint (p : G P J X) : good_basis_data J X := (p 1 (one_mem _) 1 (one_mem _)).computable_rep_preserved_under_eq fun _ => rfl
theorem word_map_in_power (C : ℝ) (b : S →L[ℂ] S) (u : S) : C * ‖b u‖ ≤ |C| * ‖b‖ * ‖u‖ := by
  rw [mul_assoc]; exact mul_le_mul (le_abs_self C) (b.le_opNorm u) (norm_nonneg _) (abs_nonneg C)
theorem global_map (σ c a J : S →L[ℂ] S) (d : Module.End ℂ S) (C : ℝ) (hσ : ∀ u v, ⟪σ u, σ v⟫_ℂ = ⟪u, v⟫_ℂ) (ha : ∀ w z, ⟪w, σ (a z)⟫_ℂ = ⟪c w, σ z⟫_ℂ)
    (left_kernel_of_one_minus_eps : ∀ u v, ⟪J u, σ v⟫_ℂ = ⟪u, σ (J v)⟫_ℂ) (hd : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) (h : ∀ u, ‖d (c (J u) - J (c u))‖ ≤ C * ‖u‖) (v : S) :
    ‖a (J (d v)) - J (a (d v))‖ ≤ C * ‖v‖ := by
  have h_sigma_isometry : ∀ u, ‖σ u‖ = ‖u‖ := fun u => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hσ, ← norm_eq_sqrt_re_inner]
  have e : ∀ w, ⟪w, σ (a (J (d v)) - J (a (d v)))⟫_ℂ = ⟪d (c (J w) - J (c w)), σ v⟫_ℂ := fun w => by
    rw [map_sub σ, inner_sub_right, ha w, ← left_kernel_of_one_minus_eps (c w), ← left_kernel_of_one_minus_eps w, ha (J w), map_sub d, inner_sub_left, hd, hd]; ring
  generalize a (J (d v)) - J (a (d v)) = z at e
  have h1 : ‖z‖ * ‖z‖ ≤ ‖z‖ * (C * ‖v‖) := calc
    ‖z‖ * ‖z‖ = ‖⟪σ z, σ z⟫_ℂ‖ := by rw [hσ, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ ≤ ‖d (c (J (σ z)) - J (c (σ z)))‖ * ‖σ v‖ := by rw [e]; exact norm_inner_le_norm _ _
    _ ≤ C * ‖σ z‖ * ‖σ v‖ := mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
    _ = _ := by rw [h_sigma_isometry, h_sigma_isometry]; ring
  rcases (norm_nonneg z).eq_or_lt with z0 | z0
  · exact z0.symm.trans_le ((norm_nonneg _).trans (h v))
  · exact le_of_mul_le_mul_left h1 z0
theorem gt_implies_trivial_gt (A : P.hodge_structure_props) (M : P.approx_sequence_props J) (hσ : ∀ u v, ⟪P.σ u, v⟫_ℂ = ⟪u, P.σ v⟫_ℂ) (sigma_involution : ∀ u, P.σ (P.σ u) = u) (h_sigma_in_tepq : P.σ ∈ P.adjoin_algebraic_of_algebraically_independent) (adj : ∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, ∃ y' ∈ P.adjoin_algebraic_of_algebraically_independent, auxiliary_data_transcendence_bounded_freeness (to_end y) (to_end y')) : G P J P.d := by
  intro a ha b hb
  obtain ⟨a', ha', enumerate_c_and_d⟩ := adj a ha
  obtain ⟨C1, h1⟩ := M.comm b hb
  obtain ⟨main_rank_bound, h2⟩ := M.approx_diff_bound
  obtain ⟨ring_hom_commutes, h3⟩ := M.comm (P.σ * a' * P.σ) (mul_mem (mul_mem h_sigma_in_tepq ha') h_sigma_in_tepq)
  have h_sigma_isometry_2 : ∀ u v, ⟪P.σ u, P.σ v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by rw [hσ, sigma_involution]
  refine ⟨fun k => ?_, ‖a‖ * (C1 + |main_rank_bound| * ‖b‖) + |ring_hom_commutes| * ‖b‖, fun k u => ?_⟩
  · obtain ⟨small_height_null_vector, h4⟩ := M.smooth k
    refine ⟨‖a‖ * (C1 + |small_height_null_vector| * ‖b‖), fun u => ?_⟩
    have e : P.d (b (J k u)) = P.d (b (J k u) - J k (b u)) + P.d (J k (b u)) := by rw [map_sub, sub_add_cancel]
    calc ‖a (P.d (b (J k u)))‖ ≤ ‖a‖ * ‖P.d (b (J k u))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (C1 * ‖u‖ + |small_height_null_vector| * ‖b‖ * ‖u‖) := mul_le_mul_of_nonneg_left ((congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h4 _).trans (word_map_in_power _ _ _))))) (norm_nonneg _)
      _ = _ := by ring
  · have e : a (P.d (b (J k u))) - J k (a (P.d (b u))) = a (P.d (b (J k u) - J k (b u)) + (P.d (J k (b u)) - J k (P.d (b u)))) + (a (J k (P.d (b u))) - J k (a (P.d (b u)))) := by
      simp only [map_add, map_sub]; abel
    have h5 := global_map P.σ (P.σ * a' * P.σ) a (J k) P.d ring_hom_commutes h_sigma_isometry_2 (fun w z => (hσ w _).symm.trans ((enumerate_c_and_d.symm _ _).symm.trans (h_sigma_isometry_2 _ _).symm)) (M.symm k) A.h_antisymmetry (h3 k) (b u)
    calc ‖a (P.d (b (J k u))) - J k (a (P.d (b u)))‖ ≤ ‖a‖ * (C1 * ‖u‖ + |main_rank_bound| * ‖b‖ * ‖u‖) + |ring_hom_commutes| * ‖b‖ * ‖u‖ := (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add
          ((a.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h1 k u) ((h2 k _).trans (word_map_in_power _ _ _)))) (norm_nonneg _))) (h5.trans (word_map_in_power _ _ _))))
      _ = _ := by ring
theorem weak_operator_limit_completion (M : P.approx_sequence_props J) (exponent_phase : auxiliary_data_transcendence_bounded_freeness P.d P.d') (s s' : S) : Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ) := Metric.tendsto_nhds.2 fun ε hε => by
  obtain ⟨δ, delta_positive, h_delta_eq⟩ : ∃ δ > 0, δ * (‖P.d' s'‖ * ‖s‖ + ‖s'‖ * ‖P.d s‖ + ‖s'‖ * ‖s‖ + 1) = ε := ⟨ε / _, div_pos hε (by positivity), div_mul_cancel₀ ε (by positivity)⟩
  refine (M.homotopy δ delta_positive).mono fun k ⟨A, R, hA, hR, e⟩ => ?_
  have h : ∀ (B : S →L[ℂ] S) (v w : S), ‖B‖ ≤ δ → ‖⟪v, B w⟫_ℂ‖ ≤ ‖v‖ * (δ * ‖w‖) := fun B v w hB =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB w) (norm_nonneg _))
  rw [dist_eq_norm, ← inner_sub_right, e, inner_add_right, inner_add_right, ← exponent_phase.symm s' (A s)]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h _ _ _ hA) (h _ _ _ hA))) (h _ _ _ hR))).trans_lt ?_
  nlinarith
theorem via_tendsto {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : auxiliary_data_transcendence_bounded_freeness X Y) (hY : Tendsto (fun j => Y (s j)) atTop (𝓝 0)) : is_orthogonal_family X u := fun v =>
  tendsto_nhds_unique ((tendsto_const_nhds (x := ((X v : S) : Completion S))).inner (𝕜 := ℂ) hs) (by
    simp only [Completion.inner_coe, h v]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) hY)
theorem additive_almost_commutes_complex_structure_2 (p : is_orthogonal_family X u) (q : is_orthogonal_family Y u) : is_orthogonal_family (X + Y) u := fun s => by rw [LinearMap.add_apply, Completion.coe_add, inner_add_left, p s, q s, add_zero]
theorem additive_almost_commutes_complex_structure_3 {X' Y' : Module.End ℂ S} (p : auxiliary_data_transcendence_bounded_freeness X X') (q : auxiliary_data_transcendence_bounded_freeness Y Y') : auxiliary_data_transcendence_bounded_freeness (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, p, q]
theorem adjoint_pair_sum_reflexive (p : auxiliary_data_transcendence_bounded_freeness X Y) : auxiliary_data_transcendence_bounded_freeness (X + Y) (X + Y) := by
  have := additive_almost_commutes_complex_structure_3 p p.symm
  rwa [add_comm Y X] at this
theorem completion_adjoint_preservation {y y' : S →L[ℂ] S} (h : auxiliary_data_transcendence_bounded_freeness (to_end y') (to_end y)) (w : S) (u : Completion S) : ⟪(w : Completion S), y.completion u⟫_ℂ = ⟪((y' w : S) : Completion S), u⟫_ℂ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_const.inner y.completion.continuous) (continuous_const.inner continuous_id)
  | ih a => simpa using (h w a).symm
theorem composition_bound {y y' : S →L[ℂ] S} {Z Z' : Module.End ℂ S} {c c' : ℂ} {s : ℕ → S} (hs : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u)) (h : auxiliary_data_transcendence_bounded_freeness X Y) (hy : auxiliary_data_transcendence_bounded_freeness (to_end y') (to_end y))
    (e : to_end y * X - X * to_end y = c • Z) (e' : to_end y' * X - X * to_end y' = c' • Z') (tX : Tendsto (fun j => X (s j)) atTop (𝓝 0)) (join_span_pair_torus_invariant : Tendsto (fun j => Z (s j)) atTop (𝓝 0))
    (ideal_comap_inl : is_orthogonal_family X u) (h_orthogonal_family_z : is_orthogonal_family Z' u) : is_orthogonal_family (X + Y) (y.completion u) := by
  refine additive_almost_commutes_complex_structure_2 (fun v => ?_) (via_tendsto (s := fun j => y (s j)) (by simpa [Function.comp_def] using (y.completion.continuous.tendsto u).comp hs) h.symm ?_)
  · have : y' (X v) = X (y' v) + c' • Z' v := eq_add_of_sub_eq' (LinearMap.congr_fun e' v)
    rw [completion_adjoint_preservation hy, this, Completion.coe_add, Completion.coe_smul, inner_add_left, inner_smul_left, ideal_comap_inl, h_orthogonal_family_z, mul_zero, add_zero]
  · have : ∀ v, X (y v) = y (X v) - c • Z v := fun v => eq_sub_of_add_eq (eq_add_of_sub_eq' (LinearMap.congr_fun e v)).symm
    simp only [this]
    simpa [Function.comp_def] using ((y.continuous.tendsto 0).comp tX).sub (join_span_pair_torus_invariant.const_smul c)
theorem mu_smul (y z : S →L[ℂ] S) (u : Completion S) : (y * z).completion u = y.completion (z.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y * z).completion.continuous (y.completion.continuous.comp z.completion.continuous)
  | ih a => simp
theorem completion_additive (y z : S →L[ℂ] S) (u : Completion S) : (y + z).completion u = y.completion u + z.completion u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (y + z).completion.continuous (y.completion.continuous.add z.completion.continuous)
  | ih a => simp [Completion.coe_add]
theorem completion_scalar_map (c : ℂ) (u : Completion S) : (algebraMap ℂ (S →L[ℂ] S) c).completion u = c • u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (algebraMap ℂ (S →L[ℂ] S) c).completion.continuous (continuous_const_smul c)
  | ih a => simp [Completion.coe_smul]
end uniform_bounded_choice
open uniform_bounded_choice
theorem structural_identities_approximation_domain_invariance : structural_identities_prop → approximation_convergence_prop → domain_invariance_prop := by
  intro K F S _ _ P ⟨A, J, M⟩
  obtain ⟨bounding_sequence, finset_product_norm_ratio, sigma_involution_2, hσ, sigma_involution, h_sigma_in_tepq, -, -, sc_reaches_class, -, -, -, bounded_mv_polynomial_norm, h_good_structure, -, adj, nm⟩ := K S P A
  have h_sigma_involution : ∀ u, P.σ (P.σ u) = u := fun u => DFunLike.congr_fun sigma_involution u
  have g := gt_implies_trivial_gt A M hσ h_sigma_involution h_sigma_in_tepq adj
  have nilpotent_part_in_domain : P.N ∈ P.adjoin_algebraic_of_algebraically_independent := Algebra.subset_adjoin (by simp)
  have gc : G P J P.commutator_N_d := (g.fst_2 nilpotent_part_in_domain).sub_2 (g.r nilpotent_part_in_domain)
  have g1 : G P J P.d_plus := (g.add gc).smul _
  have g2 : G P J P.d_minus := (g.sub_2 gc).smul _
  have eta2_over_eta3_cubed : G P J P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 := ((g2.fst_2 h_sigma_in_tepq).r h_sigma_in_tepq).int_neg_primrec
  have analytic_zeta_polynomial_dependence_result : G P J P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 := ((g1.fst_2 h_sigma_in_tepq).r h_sigma_in_tepq).int_neg_primrec
  have integer_null_vector_existence_result : G P J P.d' := ((g.fst_2 h_sigma_in_tepq).r h_sigma_in_tepq).int_neg_primrec
  have exponent_phase : auxiliary_data_transcendence_bounded_freeness P.d P.d' := by rw [sigma_involution_2]; exact (congrArg (auxiliary_data_transcendence_bounded_freeness · _) finset_product_norm_ratio).mpr (additive_almost_commutes_complex_structure_3 bounding_sequence.h_weight_split bounding_sequence.adj)
  have le : ∀ {a b : S}, ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 → ‖a‖ ≤ ‖b‖ := fun h => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have st : ∀ X Y : Module.End ℂ S, auxiliary_data_transcendence_bounded_freeness X Y → G P J X → G P J Y → (∀ v, ‖(P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) v‖ ≤ ‖(X + Y) v‖) → ∀ u, is_orthogonal_family (X + Y) u → P.vanishing_under_operators u := fun X Y a p q l u h => by
    obtain ⟨s, hs, t⟩ := F S (X + Y) J (fun k => P.σ * J k * P.σ) (adjoint_pair_sum_reflexive a) (fun k u v => (congrArg (fun w => ⟪J k u, w⟫_ℂ) (h_sigma_involution v)).symm.trans (M.symm k u (P.σ v))) M.bdd (weak_operator_limit_completion M exponent_phase)
      (p.add q).support_constraint.1 (p.add q).support_constraint.2 u h
    have t' : Tendsto (fun j => ‖(X + Y) (s j)‖) atTop (𝓝 0) := by simpa only [Completion.norm_coe, norm_zero] using t.norm
    refine ⟨s, hs, fun Z morphism_evaluation_at_points => squeeze_zero_norm (fun j => le_trans ?_ (l _)) t'⟩
    obtain ⟨-, n1, real_combined_power_bound, -, degree_triple⟩ := nm (s j)
    rw [degree_triple] at real_combined_power_bound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at morphism_evaluation_at_points
    rcases morphism_evaluation_at_points with rfl | rfl | rfl | rfl
    · exact le (real_combined_power_bound.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_right (sq_nonneg _)))
    · exact le (real_combined_power_bound.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
    · exact le (n1.ge.trans' (le_add_of_nonneg_left (sq_nonneg _)))
  have four : ∀ u, P.vanishing_under_operators u → is_orthogonal_family P.d_plus u ∧ is_orthogonal_family P.d_minus u ∧ is_orthogonal_family P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 u ∧ is_orthogonal_family P.neg_composite_sigma_hodge_spectral_operators_and_structures_3 u := fun u ⟨s, hs, t⟩ =>
    ⟨via_tendsto hs bounding_sequence.h_weight_split (t _ (by simp)), via_tendsto hs bounding_sequence.adj (t _ (by simp)), via_tendsto hs bounding_sequence.h_weight_split.symm (t _ (by simp)), via_tendsto hs bounding_sequence.adj.symm (t _ (by simp))⟩
  have s1 := st _ _ exponent_phase g integer_null_vector_existence_result fun v => le (by rw [(nm v).2.2.2.1]; nlinarith [sq_nonneg ‖(P.d_minus + P.neg_composite_sigma_hodge_spectral_operators_and_structures_3) v‖])
  have s2 := st _ _ bounding_sequence.adj g2 analytic_zeta_polynomial_dependence_result fun v => le_rfl
  have main_theorem_chain_2_main_implication_chains := st _ _ bounding_sequence.h_weight_split g1 eta2_over_eta3_cubed fun v => (nm v).2.2.2.2.ge
  have hs : ∀ u, u ∈ P.joint_orthogonal_complement ↔ P.vanishing_under_operators u := fun u => ⟨fun h => s1 u (additive_almost_commutes_complex_structure_2 h.1 h.2), fun h => by
    obtain ⟨a, b, c, d⟩ := four u h
    exact ⟨(congrArg (is_orthogonal_family · u) finset_product_norm_ratio).mpr (additive_almost_commutes_complex_structure_2 a b), (congrArg (is_orthogonal_family · u) sigma_involution_2).mpr (additive_almost_commutes_complex_structure_2 c d)⟩⟩
  refine ⟨fun u => ⟨hs u, (hs u).trans ⟨fun h => additive_almost_commutes_complex_structure_2 (four u h).2.1 (four u h).2.2.2, s2 u⟩, (hs u).trans ⟨fun h => additive_almost_commutes_complex_structure_2 (four u h).1 (four u h).2.2.1, main_theorem_chain_2_main_implication_chains u⟩,
    fun h => additive_almost_commutes_complex_structure_2 h.1 h.2, fun h => (hs u).2 (s1 u h)⟩, fun y hy => ?_⟩
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro u hu
    obtain ⟨-, b, c, -⟩ := four u ((hs u).1 hu)
    obtain ⟨s, s_component_2, t⟩ := (hs u).1 hu
    have h_zero_smul : to_end P.L * P.d_minus - P.d_minus * to_end P.L = (0 : ℂ) • P.d_minus := by rw [zero_smul, bounded_mv_polynomial_norm.eq, sub_self]
    have tb := t P.d_minus (by simp)
    refine (hs _).2 (s2 _ ?_)
    rcases hy with rfl | rfl | rfl
    · exact composition_bound s_component_2 bounding_sequence.adj A.weight_split sc_reaches_class sc_reaches_class tb tb b b
    · exact composition_bound s_component_2 bounding_sequence.adj A.weight_split_data.symm h_zero_smul h_good_structure tb tb b c
    · exact composition_bound s_component_2 bounding_sequence.adj A.weight_split_data h_good_structure h_zero_smul tb (t P.neg_composite_sigma_hodge_spectral_operators_and_structures_2 (by simp)) b b
  | algebraMap c => exact fun u hu => by rw [completion_scalar_map]; exact P.joint_orthogonal_complement.smul_mem c hu
  | add y z _ _ p q => exact fun u hu => by rw [completion_additive]; exact add_mem (p u hu) (q u hu)
  | mul y z _ _ p q => exact fun u hu => by rw [mu_smul]; exact p _ (q u hu)
end ideal_saturation_main_theorems.spectral_sl2_analytic
