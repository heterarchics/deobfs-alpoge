module

public import Proofs.tail_sum_weight
public import Proofs.indexed_family_kernel_bounds
import Proofs.row_update_decay

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace cone_framework
open ultrafilter_growth_data row_update_decay L2
variable {R : ultrafilter_growth_data} (W : cone_framework R)

private theorem exists_gaussian_embedding {σ : Type} [Fintype σ] {Z : σ → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : bilinear_embedding_structure W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.K_is_combination Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.comb_factorization_exists fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem distance_bound_via_approximation_data_indexed_family_kernel {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → indexed_integer_family_abbrev) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), good_tuple_structure_truncated_gauge_approximation R Z ∧ good_tuple_structure_truncated_gauge_approximation R Z' ∧ W.sieve_construction_estimates 𝔭 (Set.range (W.K Z)) ∧
      W.sieve_construction_estimates 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, norm_from_origin (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => inner_product_form (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.approximation_bound_via_decomposition h_intro_var_4 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', morphism_evaluation_at_points, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exists_gaussian_embedding morphism_evaluation_at_points a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exists_gaussian_embedding hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.K_additive morphism_evaluation_at_points, W.K_additive hZ', ← hb] at this

private def weight_pair_def (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem pair_distance_bound {X Y : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (weight_pair_def R.n r)) (W.ζ r X) ≤ R.n * √W.total_scale := by
  have hF := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.kernel_single_coordinate_decompose hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.kappa_pos.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.K_distance_formula hF, mul_pow, Real.sq_sqrt (by unfold total_scale; positivity)]
  simp only [weight_pair_def, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => weighted_double_sum_bound R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, total_scale]
  linarith

private def index_split_def {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def selective_weight_def (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def combined_weight_def (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => weight_pair_def n r (α, p.2)) 0

private def sequence_selector_def (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem selector_in_set {𝔭 : place_type_measure_minkowski_constructions} {𝔖 r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sequence_selector_def z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem weight_monotonicity_bound {𝔭 : place_type_measure_minkowski_constructions} {𝔖 r z} (hr : 0 < r) (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    is_orthogonal_all_levels W 𝔭 (sequence_selector_def z r m) (combined_weight_def R.n r m + selective_weight_def R.n r l) (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) := by
  have h := relation_power_of_sequence (a := combined_weight_def R.n r m + selective_weight_def R.n r l) hl (W.selector_in_set hl m) (index_split_def r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [index_split_def, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold index_split_def
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold index_split_def
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold index_split_def
    split_ifs with h₀ h₁
    · simp [combined_weight_def, selective_weight_def, weight_pair_def, h₀]
    · simp [combined_weight_def, selective_weight_def]
    · simp [combined_weight_def, selective_weight_def, weight_pair_def, show k = r by omega]

private theorem inner_product_formula_indexed_family_kernel {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) (l l' : Fin m) :
    inner_product_form (W.K Z (selective_weight_def R.n r l)) (W.K Z (selective_weight_def R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.K_inner_product_formula h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ kernel_nonzero => by simp [selective_weight_def, kernel_nonzero]) (by simp)]
  split_ifs with hl <;> simp [selective_weight_def, hl]

private theorem kernel_decomposition_inl {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) :
    W.K Z (combined_weight_def R.n r m) = W.K (Z ∘ .inl) (weight_pair_def R.n r) :=
  W.K_embedding_invariance Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [combined_weight_def])

private theorem relation_preservation_under_scaling {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (weight_pair_def R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.summand_weight ^ r) • Y, Y] (weight_pair_def R.n r)) := by
  have power_two_le_n : ∀ m : ℕ, ∃ V : Fin m × Fin r → indexed_integer_family_abbrev, R.indexed_family_independence (Sum.elim ![Z, Y] V) (sequence_selector_def z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := exists_independent_family_with_extension_property h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have iterated_ultrafilter_prod : ∀ {m : ℕ} (V : Fin m × Fin r → indexed_integer_family_abbrev),
      upper_unipotent_3x3 (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.summand_weight ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := power_two_le_n 1
    exact iterated_ultrafilter_prod V ▸ (W.weight_monotonicity_bound hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distance_bound_via_approximation_data_indexed_family_kernel h_intro_var_4 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := power_two_le_n (m + 1)
  have hV' := (W.weight_monotonicity_bound hr hl 0 _ hV).1
  have hF := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro hV
  have hF' := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro hV'
  refine ⟨_, inferInstance, _, _, combined_weight_def R.n r (m + 1), combined_weight_def R.n r (m + 1), fun l => selective_weight_def R.n r l.succ,
    fun l => selective_weight_def R.n r l.succ, hF, hF', hc _ _ hV (W.selector_in_set hl _), hc _ _ hV' (W.selector_in_set hl _),
    W.kernel_decomposition_inl hF, by rw [W.kernel_decomposition_inl hF', iterated_ultrafilter_prod], fun l => W.kernel_well_defined_on_agreement hF hF' _ ?_, fun l => ?_, fun l l' kernel_nonzero => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [upper_unipotent_3x3]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [normed_lattice_class.rep_norm_squared, W.inner_product_formula_indexed_family_kernel hF, ite_eq_left rfl]
  · exact (W.inner_product_formula_indexed_family_kernel hF _ _).trans (ite_eq_right fun e => kernel_nonzero (Fin.succ_injective _ e))
  · rw [(W.weight_monotonicity_bound hr hl l.succ _ hV).2, dist_self]

theorem dist_bound_kernel_shift {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z)
    {Z Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.summand_weight ^ r) • Y))) ≤ 2 * R.n * √W.total_scale := by
  obtain ⟨h', e⟩ := W.relation_preservation_under_scaling h_intro_var_4 hc hr hl h
  have d := (W.lipschitz_2 𝔭 _ _ h_intro_var_4).trans (W.pair_distance_bound h r)
  have d' := (W.lipschitz_2 𝔭 _ _ h_intro_var_4).trans (W.pair_distance_bound h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.summand_weight ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (weight_pair_def R.n r)))]

private theorem locality_implies_relation {Z Y : indexed_integer_family_abbrev} (morphism_evaluation_at_points : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (well_typed_assignment.map fun ω => (Z i ω, Y i ω)) ((well_typed_assignment.map (Z i)).prod (well_typed_assignment.map (Y i)))) :
    R.joint_independence Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (well_typed_assignment.map fun ω => (Z i ω, Y i ω)) ((well_typed_assignment.map (Z i)).prod (well_typed_assignment.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((loc_implies_measurable_measure_minkowski_constructions_2 (morphism_evaluation_at_points i)).prodMk (loc_implies_measurable_measure_minkowski_constructions_2 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_2 (hY i))] at this

private theorem relation_from_pairwise {X Y : indexed_integer_family_abbrev} {x y} (hX : R.distribution_approximation X x) (hY : R.distribution_approximation Y y)
    (h : R.joint_independence Y fun _ : Unit => X) : R.indexed_family_independence ![X, Y] ![x, y] := by
  have := (indexed_family_independence.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem dist_bound_with_independence {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev}
    (morphism_evaluation_at_points : R.distribution_approximation Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (well_typed_assignment.map fun ω => (Z i ω, Y i ω)) ((well_typed_assignment.map (Z i)).prod (well_typed_assignment.map (Y i))))
    (hb : R.equiv_structure Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.summand_weight ^ r) • Y))) ≤ 4 * R.n * √W.total_scale := by
  have small : R.equiv_structure ((𝔭.summand_weight ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine decay_preserved_under_scalar_mult hb _ ?_
    filter_upwards [iterated_exponential_decay_bound hl r le_rfl, entropy_asymptotic_bounds.J_eventually_positive] with i h left_kernel_of_one_minus_eps
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (weight_nonneg_row_update_decay 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) left_kernel_of_one_minus_eps.le
  have hZ' : R.distribution_approximation (Z + (𝔭.summand_weight ^ r) • Y) (z 0) :=
    (perturbation_preserves_regularity morphism_evaluation_at_points (fun _ => hY) (locality_implies_relation (morphism_evaluation_at_points.1 ()) hY hi) (fun i y => (𝔭.summand_weight ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.zeta_scaling morphism_evaluation_at_points, W.zeta_scaling hZ', Nat.cast_zero, normed_lattice_class.zero_smul', normed_lattice_class.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [morphism_evaluation_at_points.1 (), hY]
  obtain ⟨T, hT, hind⟩ := exists_independent_single_family l (hl.1 r le_rfl).2
  have hTi := indep_fun_implies (R := R) (hT.1 ()) l hind
  obtain ⟨hT', h_perturbed⟩ := perturbation_preserves_regularity hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.indexed_family_independence ![Z, T + Y] ![z 0, z r] :=
    relation_from_pairwise morphism_evaluation_at_points hT' (h_perturbed.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, T] ![z 0, z r] :=
    relation_from_pairwise hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.summand_weight ^ r) i * x 1)
  have d₁ := W.dist_bound_kernel_shift h_intro_var_4 hc hr hl c₁
  have d₂ := W.dist_bound_kernel_shift h_intro_var_4 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.summand_weight ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.summand_weight ^ r) • Y + (𝔭.summand_weight ^ r) • T)))]
end cone_framework

end entropy_decomposition_determinant.measure_minkowski_constructions
