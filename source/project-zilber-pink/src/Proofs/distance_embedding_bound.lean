module

public import Proofs.tail_sum_minkowski
public import Proofs.bilinear_form_bounds_2
import Proofs.row_update_decay

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace cone_framework
open ultrafilter_growth_data row_update_decay L2
variable {R : ultrafilter_growth_data} (W : cone_framework R)

private theorem euclidean_realization_existence {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) {m : ℕ}
    (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : bilinear_embedding_structure W.X _ Γ),
      Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.K_operator_as_linear_combination Z h.1 h.2
  obtain ⟨c', hc', hs⟩ := c.exists_comb_extension fun o : Option (Fin m) => o.elim a b
  refine ⟨_, c', ?_, (hs none).trans (congrFun hc a),
    fun l => (hs (some l)).trans (congrFun hc (b l))⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (congrFun hc _).symm.trans (hc' w).symm⟩
theorem distance_bound_via_approximation {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → indexed_integer_family_abbrev) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), compatible_family_truncated_gauge_approximation R Z ∧ compatible_family_truncated_gauge_approximation R Z' ∧ W.sieve_construction_estimates 𝔭 (Set.range (W.K Z)) ∧
      W.sieve_construction_estimates 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧
      (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, p_adic_norm_formula (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => fin_sum_inclusion (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.approximation_via_pairwise_orthogonal h_intro_var_8 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', one_point_weighted_sum_probabilistic_independence_bounds, hZ', hc, hc', rfl, rfl, hb, hN, ho, hd⟩ := h m
  obtain ⟨Γ, c, imag_lower_bound, hca, hcb⟩ := W.euclidean_realization_existence one_point_weighted_sum_probabilistic_independence_bounds a b
  obtain ⟨Γ', c', h_inv_in_s, h_bound_63, h_coeff_bound_13⟩ := W.euclidean_realization_existence hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho, ⟨Γ, Γ', c, c', imag_lower_bound, h_inv_in_s, hca, h_bound_63,
    fun l => ⟨hcb l, (h_coeff_bound_13 l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  simpa only [W.kernel_additive one_point_weighted_sum_probabilistic_independence_bounds, W.kernel_additive hZ', hb l] using hd l
private def weight_pair_def (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem dist_K_bound {X Y : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (weight_pair_def R.n r)) (W.ζ r X) ≤ R.n * √W.total_scale := by
  have hF := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h
  have := W.kappa_pos_2
  have t₀ := mul_le_mul_of_nonneg_right (wt_top_bilinear_bound R.n r) W.kappa_pos_2.le
  have t₁ := mul_le_mul_of_nonneg_right (wt_top_bilinear_bound R.n 0) W.kappa_pos_2.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [show W.ζ r X = _ from (W.kernel_single_index_decompose hF 0 (top R.n r)).symm, W.kernel_distance_formula hF, Fin.sum_univ_two,
    mul_pow, Real.sq_sqrt (by unfold total_scale; positivity), total_scale]
  simp [weight_pair_def, top, Finset.sum_mul, mul_assoc] at t₀ t₁ ⊢
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg R.n : (0 : ℝ) ≤ R.n) 3) W.kappa_pos_2.le]
private def enumerate_inl_index {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def selective_weight_def (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def combined_weight_def (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => weight_pair_def n r (α, p.2)) 0

private def sequence_selector_def (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem truncated_sequence_in_set {𝔭 : transcendental_witness} {𝔖 r z} (hl : W.step_condition 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, sequence_selector_def z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le r)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1
private theorem weight_bound_with_shift {𝔭 : transcendental_witness} {𝔖 r z} (hr : 0 < r) (hl : W.step_condition 𝔭 𝔖 r z) {m : ℕ}
    (l : Fin m) :
    good_matrix_predicate W 𝔭 (sequence_selector_def z r m) (combined_weight_def R.n r m + selective_weight_def R.n r l) (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have key := row_update_decay.power_of_sequence (a := combined_weight_def R.n (k + 1) m + selective_weight_def R.n (k + 1) l) hl
    (W.truncated_sequence_in_set hl m) (enumerate_inl_index (k + 1) l) (fun _ _ _ _ e => by
      simp only [enumerate_inl_index] at e; split_ifs at e <;> (try simp_all [Fin.ext_iff]) <;> omega)
    (fun k' _ => by unfold enumerate_inl_index; split_ifs <;> simp_all [sequence_selector_def] <;> congr 1 <;> omega)
    (fun k' _ => by
      funext j; unfold enumerate_inl_index; split_ifs <;> simp_all [combined_weight_def, selective_weight_def, weight_pair_def] <;> congr 1 <;> omega)
    k k.lt_succ_self
  simpa [enumerate_inl_index] using key.1
private theorem kernel_diag_inner_product {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) (l l' : Fin m) :
    fin_sum_inclusion (W.K Z (selective_weight_def R.n r l)) (W.K Z (selective_weight_def R.n r l')) =
      if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.kernel_inner_product_formula_indexed_family_kernel h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [selective_weight_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
  by_cases hll : l = l'
  · subst hll
    simp
  · simp [hll]
private theorem kernel_inl_decomposition {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) :
    W.K Z (combined_weight_def R.n r m) = W.K (Z ∘ .inl) (weight_pair_def R.n r) := by
  refine (W.entropy_invariant_under_embedding_reindex Z Function.Embedding.inl _ h.1 h.2 ?_).trans rfl
  rintro ⟨α | q, j⟩ hp
  · exact absurd ⟨α, rfl⟩ hp
  · rfl
private theorem relation_preservation_under_scalar_shift {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.step_condition 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (weight_pair_def R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.summand_weight ^ r) • Y, Y] (weight_pair_def R.n r)) := by
  have h_approx_cond_3 {m} (V : Fin m × Fin r → indexed_integer_family_abbrev) :
      row_update_decay.apply_equiv_x (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.summand_weight ^ r) • Y, Y] V := by
    ext (α | q) : 1
    · fin_cases α <;> simp [row_update_decay.apply_equiv_x]
    · simp [row_update_decay.apply_equiv_x]
  have build m : ∃ V : Fin (m + 1) × Fin r → indexed_integer_family_abbrev, R.indexed_family_independence (Sum.elim ![Z, Y] V) (sequence_selector_def z r _) ∧
      R.indexed_family_independence (Sum.elim ![Z + (𝔭.summand_weight ^ r) • Y, Y] V) (sequence_selector_def z r (m + 1)) := by
    obtain ⟨V, -, -, hV⟩ := exists_indep_family_sum_elim h.1 (w := fun q : Fin (m + 1) × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    have hV := hV (fun γ _ x => x γ) ![z 0, z r] h
    exact ⟨V, hV, h_approx_cond_3 V ▸ (W.weight_bound_with_shift hr hl (Fin.last m) _ hV).1⟩
  refine ⟨(build 0).choose_spec.2.comp Function.Embedding.inl, dist_le_zero.1 (W.distance_bound_via_approximation h_intro_var_8 _ _ 0
    √(∑ k : Fin r, ∑ j, ∑ j', (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' *
      ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)⟩
  obtain ⟨V, hV, hV'⟩ := build m
  have hF := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV
  have hF' := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV'
  refine ⟨_, inferInstance, _, _, _, _, fun l => selective_weight_def R.n r l.castSucc, _, hF, hF',
    hc _ _ hV (W.truncated_sequence_in_set hl _), hc _ _ hV' (W.truncated_sequence_in_set hl _), W.kernel_inl_decomposition hF, W.kernel_inl_decomposition hF',
    fun l => W.kernel_depends_on_support hF hF' _ fun α ⟨_, hj⟩ => by cases α; exacts [(hj rfl).elim, rfl],
    fun l => Real.le_sqrt_of_sq_le ((normed_lattice_class.norm_sq_of_G_eq_j_times_v _).trans ((W.kernel_diag_inner_product hF _ _).trans
      (if_pos rfl))).le,
    fun l l' hll => (W.kernel_diag_inner_product hF _ _).trans (if_neg ((Fin.castSucc_injective _).ne hll)),
    fun l => ?_⟩
  rw [← h_approx_cond_3 V, (W.weight_bound_with_shift hr hl l.castSucc _ hV).2, dist_self]
theorem orthogonalization_distance_bound {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.step_condition 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.summand_weight ^ r) • Y))) ≤ 2 * R.n * √W.total_scale := by
  obtain ⟨h', he⟩ := W.relation_preservation_under_scalar_shift h_intro_var_8 hc hr hl h
  have := add_le_add ((W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans ((dist_comm _ _).trans_le (W.dist_K_bound h r)))
    ((W.lipschitz_2 𝔭 _ _ h_intro_var_8).trans (W.dist_K_bound h' r))
  rw [← he] at this
  exact (dist_triangle _ _ _).trans (this.trans_eq (by ring))
private theorem independence_from_product_measure {Z Y : indexed_integer_family_abbrev} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i =>
      trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i)))) :
    R.joint_independence Z fun _ : Unit => Y := by
  refine negligible_vs_inverse_J.mono hi (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) fun i => ?_
  have := total_variation_map_leq (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete
      ((loc_implies_measurable_measure_minkowski_constructions_3 (one_point_weighted_sum_probabilistic_independence_bounds i)).prodMk (loc_implies_measurable_measure_minkowski_constructions_3 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_3 (hY i))] at this
private theorem independence_implies_pairing {X Y : indexed_integer_family_abbrev} {x y} (hX : R.equidistribution_bound_probabilistic_independence_bounds X x) (hY : R.equidistribution_bound_probabilistic_independence_bounds Y y)
    (h : R.joint_independence Y fun _ : Unit => X) : R.indexed_family_independence ![X, Y] ![x, y] := by
  have c := indexed_family_independence.option (V := fun _ : Unit => X) hX hY h
  let e : Fin 2 ↪ Option Unit :=
    ⟨![some (), none], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert c.comp e using 1 <;> funext α <;> fin_cases α <;> rfl
theorem orthogonalization_distance_bound_extended {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hl : W.step_condition 𝔭 𝔖 r z)
    {Z Y : indexed_integer_family_abbrev} (one_point_weighted_sum_probabilistic_independence_bounds : R.equidistribution_bound_probabilistic_independence_bounds Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))))
    (hb : R.morphism_structure Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.summand_weight ^ r) • Y))) ≤ 4 * R.n * √W.total_scale := by
  have h_l_ne_zero_2 i : Loc (Z i) := one_point_weighted_sum_probabilistic_independence_bounds.1 () i
  have h_m_le_n_2 : ∀ᶠ i in (R.U : Filter ℕ),
      |((𝔭.summand_weight ^ r) i : ℝ)| * (Real.exp (z r i) / R.J i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
    filter_upwards [row_update_decay.poly_times_exp_bounded hl r le_rfl, tendsto_R_J_atTop.eventually_ge_atTop 0]
      with i h₁ left_kernel_of_one_minus_eps
    rw [Pi.pow_apply, Int.cast_pow, abs_pow,
      abs_of_nonneg (by exact_mod_cast row_update_decay.sequence_nonneg_row_update_decay 𝔭 i), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ left_kernel_of_one_minus_eps
  have hZ' : R.equidistribution_bound_probabilistic_independence_bounds (Z + (𝔭.summand_weight ^ r) • Y) (z 0) :=
    (add_function_preserves_regularity one_point_weighted_sum_probabilistic_independence_bounds (V := fun _ : Unit => Y) (fun _ => hY) (independence_from_product_measure h_l_ne_zero_2 hY hi)
      (fun i v => (𝔭.summand_weight ^ r) i * v ()) ⟨1, row_update_decay.bounded_scalar_preserves_relation hb _ h_m_le_n_2⟩).1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, W.zeta_smul one_point_weighted_sum_probabilistic_independence_bounds 0, W.zeta_smul hZ' 0, normed_lattice_class.zero_smul', dist_self]
    positivity
  have h_l_in_v : ∀ α i, Loc (![Z, Y] α i) := Fin.forall_fin_two.2 ⟨h_l_ne_zero_2, hY⟩
  obtain ⟨X, hX, h_not_in_ideal_4⟩ := entropy_dual_neg h_l_in_v (hl.1 r le_rfl).2
  have h_sieve_params : R.joint_independence X ![Z, Y] := indep_of_indep_fun (hX.1 ()) h_l_in_v h_not_in_ideal_4
  obtain ⟨hXY, h_prob_indep⟩ : R.equidistribution_bound_probabilistic_independence_bounds (X + Y) (z r) ∧ R.joint_independence (X + Y) ![Z, Y] :=
    add_function_preserves_regularity hX h_l_in_v h_sieve_params (fun _ v => v 1) ⟨1, by simpa using hb⟩
  have d₁ := W.orthogonalization_distance_bound h_intro_var_8 hc hr hl
    (independence_implies_pairing hZ' hX (h_sieve_params.comp (hX.1 ()) h_l_in_v fun _ i v => v 0 + (𝔭.summand_weight ^ r) i * v 1))
  have d₂ := W.orthogonalization_distance_bound h_intro_var_8 hc hr hl
    (independence_implies_pairing one_point_weighted_sum_probabilistic_independence_bounds hXY (h_prob_indep.comp (hXY.1 ()) h_l_in_v fun _ _ v => v 0))
  rw [smul_add, ← add_assoc, add_right_comm] at d₂
  exact ((dist_triangle_right _ _ _).trans (add_le_add d₂ d₁)).trans_eq (by ring)
end cone_framework

end entropy_decomposition_determinant.measure_minkowski_constructions
