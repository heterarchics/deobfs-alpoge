module

public import Proofs.weight_approximation_bounds
public import Proofs.row_update_decay

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities
open ultrafilter_growth_data cone_framework row_update_decay L2

variable {R : ultrafilter_growth_data} {W : cone_framework R} {w : ℕ → Fin R.n → ℝ≥0}

theorem relation_power_of_sequence (hw : ∀ i, interleave_condition (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : place_type_measure_minkowski_constructions}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    is_orthogonal_all_levels W 𝔭 s a (e 0) (e (k + 1)) (𝔭.summand_weight ^ (k + 1)) ∧ is_orthogonal_all_levels W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.summand_weight ^ (k + 1)) := by
  have step : ∀ k < r, is_orthogonal_all_levels W 𝔭 s a (e k) (e (k + 1)) 𝔭.summand_weight ∧ is_orthogonal_all_levels W 𝔭 s a (e k) (e (k + 1)) (-𝔭.summand_weight) := by
    intro k hk
    refine relation_from_growth_bound hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.relation_transitive_product h₁ h₂ h₃ p' q q', p'.relation_transitive_product h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def weight_pair_def {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def index_split_def {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def selective_weight_def {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def combined_weight_def {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => weight_pair_def w r (α, p.2)) 0

private def sequence_selector_def (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem selector_in_set {𝔭 : place_type_measure_minkowski_constructions} {𝔖 r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sequence_selector_def z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem weight_monotonicity_bound (hw : ∀ i, interleave_condition (w (i + 1)) (w i)) {𝔭 : place_type_measure_minkowski_constructions} {𝔖 r z} (hr : 0 < r)
    (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    is_orthogonal_all_levels W 𝔭 (sequence_selector_def z r m) (combined_weight_def w r m + selective_weight_def w r l) (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) := by
  have h := relation_power_of_sequence hw (a := combined_weight_def w r m + selective_weight_def w r l) hl (selector_in_set hl m) (index_split_def r l) ?_ ?_ ?_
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
    inner_product_form (W.K Z (selective_weight_def w r l)) (W.K Z (selective_weight_def w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.K_inner_product_formula h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ kernel_nonzero => by simp [selective_weight_def, kernel_nonzero]) (by simp)]
  split_ifs with hl <;> simp [selective_weight_def, hl]

private theorem kernel_decomposition_inl {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → indexed_integer_family_abbrev} (h : good_tuple_structure_truncated_gauge_approximation R Z) :
    W.K Z (combined_weight_def w r m) = W.K (Z ∘ .inl) (weight_pair_def w r) :=
  W.K_embedding_invariance Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [combined_weight_def])

theorem relation_preservation_under_scaling (hw : ∀ i, interleave_condition (w (i + 1)) (w i)) {𝔭 : place_type_measure_minkowski_constructions} (h_intro_var_4 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (weight_pair_def w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.summand_weight ^ r) • Y, Y] (weight_pair_def w r)) := by
  have power_two_le_n : ∀ m : ℕ, ∃ V : Fin m × Fin r → indexed_integer_family_abbrev, R.indexed_family_independence (Sum.elim ![Z, Y] V) (sequence_selector_def z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := exists_independent_family_with_extension_property h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have iterated_ultrafilter_prod : ∀ {m : ℕ} (V : Fin m × Fin r → indexed_integer_family_abbrev),
      upper_unipotent_3x3 (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.summand_weight ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := power_two_le_n 1
    exact iterated_ultrafilter_prod V ▸ (weight_monotonicity_bound hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distance_bound_via_approximation_data_indexed_family_kernel h_intro_var_4 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := power_two_le_n (m + 1)
  have hV' := (weight_monotonicity_bound hw hr hl 0 _ hV).1
  have hF := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro hV
  have hF' := good_tuple_structure_truncated_gauge_approximation.is_good_family_intro hV'
  refine ⟨_, inferInstance, _, _, combined_weight_def w r (m + 1), combined_weight_def w r (m + 1), fun l => selective_weight_def w r l.succ,
    fun l => selective_weight_def w r l.succ, hF, hF', hc _ _ hV (selector_in_set hl _), hc _ _ hV' (selector_in_set hl _),
    kernel_decomposition_inl hF, by rw [kernel_decomposition_inl hF', iterated_ultrafilter_prod], fun l => W.kernel_well_defined_on_agreement hF hF' _ ?_, fun l => ?_, fun l l' kernel_nonzero => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [upper_unipotent_3x3]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [normed_lattice_class.rep_norm_squared, inner_product_formula_indexed_family_kernel hF, ite_eq_left rfl]
  · exact (inner_product_formula_indexed_family_kernel hF _ _).trans (ite_eq_right fun e => kernel_nonzero (Fin.succ_injective _ e))
  · rw [(weight_monotonicity_bound hw hr hl l.succ _ hV).2, dist_self]

theorem locality_implies_relation {Z Y : indexed_integer_family_abbrev} (morphism_evaluation_at_points : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i => total_variation_distance (well_typed_assignment.map fun ω => (Z i ω, Y i ω)) ((well_typed_assignment.map (Z i)).prod (well_typed_assignment.map (Y i)))) :
    R.joint_independence Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (well_typed_assignment.map fun ω => (Z i ω, Y i ω)) ((well_typed_assignment.map (Z i)).prod (well_typed_assignment.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((loc_implies_measurable_measure_minkowski_constructions_2 (morphism_evaluation_at_points i)).prodMk (loc_implies_measurable_measure_minkowski_constructions_2 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (loc_implies_measurable_measure_minkowski_constructions_2 (hY i))] at this

theorem relation_from_pairwise {X Y : indexed_integer_family_abbrev} {x y} (hX : R.distribution_approximation X x) (hY : R.distribution_approximation Y y)
    (h : R.joint_independence Y fun _ : Unit => X) : R.indexed_family_independence ![X, Y] ![x, y] := by
  have := (indexed_family_independence.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities
