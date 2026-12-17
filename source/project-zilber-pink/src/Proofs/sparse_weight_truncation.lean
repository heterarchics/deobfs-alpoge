module

public import Proofs.distance_embedding_bound
public import Proofs.row_update_decay

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities
open ultrafilter_growth_data cone_framework row_update_decay L2

variable {R : ultrafilter_growth_data} {W : cone_framework R} {w : ℕ → Fin R.n → ℝ≥0}

theorem power_of_sequence (hw : ∀ i, interleave_condition (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : transcendental_witness} {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z}
    (hl : W.step_condition 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    good_matrix_predicate W 𝔭 s a (e 0) (e (k + 1)) (𝔭.summand_weight ^ (k + 1)) ∧
      good_matrix_predicate W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.summand_weight ^ (k + 1)) := by
  have step : ∀ j < r, good_matrix_predicate W 𝔭 s a (e j) (e (j + 1)) 𝔭.summand_weight ∧
      good_matrix_predicate W 𝔭 s a (e j) (e (j + 1)) (-𝔭.summand_weight) := fun j hj => by
    have hi := hw (r - (j + 1))
    rw [show r - (j + 1) + 1 = r - j by omega, ← ha j hj.le, ← ha _ hj] at hi
    exact from_sequence_component hs (he j _ (by omega) hj) (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).1)
      (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).2) hi
  induction k with
  | zero => simpa using step 0 hk
  | succ k ih =>
    obtain ⟨hu, hu'⟩ := ih (by omega)
    obtain ⟨boolean_component_weight, hv'⟩ := step (k + 1) hk
    have h0 := he 0 (k + 1) (by omega) (by omega)
    have h1 := he (k + 1) (k + 2) (by omega) hk
    have h2 := he 0 (k + 2) (by omega) hk
    exact ⟨by simpa [← pow_succ] using good_matrix_predicate.commutator_product h0 h1 h2 hu hu' boolean_component_weight hv',
      by simpa [← pow_succ] using good_matrix_predicate.commutator_product h0 h1 h2 hu hu' hv' (by rwa [neg_neg])⟩

def weight_pair_def {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 :=
  w (![r, 0] p.1) p.2

private def enumerate_inl_index {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def selective_weight_def {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def combined_weight_def {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) :
    ℝ≥0 :=
  p.1.elim (fun α => weight_pair_def w r (α, p.2)) 0

private def sequence_selector_def (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem truncated_sequence_in_set {𝔭 : transcendental_witness} {𝔖 r z} (hl : W.step_condition 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, sequence_selector_def z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le _)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1

private theorem weight_bound_with_shift (hw : ∀ i, interleave_condition (w (i + 1)) (w i)) {𝔭 : transcendental_witness} {𝔖 r z}
    (hr : 0 < r) (hl : W.step_condition 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    good_matrix_predicate W 𝔭 (sequence_selector_def z r m) (combined_weight_def w r m + selective_weight_def w r l) (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) := by
  have he : ∀ k k', k < k' → k' ≤ r → enumerate_inl_index r l k ≠ enumerate_inl_index r l k' := fun k k' _ _ => by
    unfold enumerate_inl_index; split_ifs <;> simp <;> omega
  have key := power_of_sequence (a := combined_weight_def w r m + selective_weight_def w r l) hw hl (truncated_sequence_in_set hl m) (enumerate_inl_index r l)
    he
    (fun k hk => by unfold enumerate_inl_index; split_ifs <;> simp [sequence_selector_def, *]; congr; omega)
    (fun k hk => by
      funext j; unfold enumerate_inl_index
      by_cases transition_matrix_existence : k = 0
      · simp [transition_matrix_existence, combined_weight_def, selective_weight_def, weight_pair_def]
      by_cases h_ker_finrank_eq : k < r
      · simp [transition_matrix_existence, h_ker_finrank_eq, combined_weight_def, selective_weight_def]
      obtain rfl : k = r := by omega
      simp [combined_weight_def, selective_weight_def, weight_pair_def, hr.ne'])
    (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr] at key
  simpa [enumerate_inl_index, hr.ne'] using key.1

private theorem kernel_diag_inner_product {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z)
    (l l' : Fin m) : fin_sum_inclusion (W.K Z (selective_weight_def w r l)) (W.K Z (selective_weight_def w r l')) = if l = l' then
      ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
        (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.kernel_inner_product_formula_indexed_family_kernel h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [selective_weight_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  split_ifs with hll
  · subst hll
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
      fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hb : b = l
    · subst hb; simp [hll]
    · simp [hb]

private theorem kernel_inl_decomposition {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → indexed_integer_family_abbrev} (h : compatible_family_truncated_gauge_approximation R Z) :
    W.K Z (combined_weight_def w r m) = W.K (Z ∘ .inl) (weight_pair_def w r) := by
  rw [W.entropy_invariant_under_embedding_reindex Z Function.Embedding.inl (combined_weight_def w r m) h.1 h.2]
  · rfl
  · rintro ⟨α | q, j⟩ hp
    · exact absurd ⟨α, rfl⟩ hp
    · rfl

theorem relation_preservation_under_scalar_shift (hw : ∀ i, interleave_condition (w (i + 1)) (w i)) {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖}
    (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.step_condition 𝔭 𝔖 r z) {Z Y : indexed_integer_family_abbrev}
    (h : R.indexed_family_independence ![Z, Y] ![z 0, z r]) :
    R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (weight_pair_def w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.summand_weight ^ r) • Y, Y] (weight_pair_def w r)) := by
  have tower_one_lower_bound : ∀ m : ℕ, ∃ V : Fin m × Fin r → indexed_integer_family_abbrev,
      R.indexed_family_independence (Sum.elim ![Z, Y] V) (sequence_selector_def z r m) ∧
      (R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, Y] ![z 0, z r] →
        R.indexed_family_independence (Sum.elim ![Z + (𝔭.summand_weight ^ r) • Y, Y] V) (sequence_selector_def z r m)) := by
    intro m
    obtain ⟨V, -, -, hV⟩ := R.exists_indep_family_sum_elim h.1 (w := fun q : Fin m × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    refine ⟨V, hV (fun γ _ v => v γ) ![z 0, z r] h, fun h' => ?_⟩
    have hf : (fun (γ : Fin 2) i ω => ![Z i ω + 𝔭.summand_weight i ^ r * Y i ω, Y i ω] γ) =
        ![Z + (𝔭.summand_weight ^ r) • Y, Y] := by
      funext γ i ω; fin_cases γ <;> simp
    have := hV (fun γ i v => ![v 0 + 𝔭.summand_weight i ^ r * v 1, v 1] γ) ![z 0, z r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hf]; exact h')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [hf] at this
  have h_forall_family : ∀ {m : ℕ} (V : Fin m × Fin r → indexed_integer_family_abbrev),
      apply_equiv_x (.inl 0) (.inl 1) (𝔭.summand_weight ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.summand_weight ^ r) • Y, Y] V := by
    intro m V
    funext α
    rcases α with α | q
    · fin_cases α <;> simp [apply_equiv_x, Function.update]
    · simp [apply_equiv_x]
  have h_trans_basis : R.indexed_family_independence ![Z + (𝔭.summand_weight ^ r) • Y, Y] ![z 0, z r] := by
    obtain ⟨V, hV, -⟩ := tower_one_lower_bound 1
    have := ((weight_bound_with_shift hw hr hl (m := 1) 0) _ hV).1
    rw [h_forall_family] at this
    exact this.comp Function.Embedding.inl
  refine ⟨h_trans_basis, dist_le_zero.mp ?_⟩
  refine W.distance_bound_via_approximation h_intro_var_8 _ _ 0 (√(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_
  obtain ⟨V, hV, hV'⟩ := tower_one_lower_bound m
  have hV' := hV' h_trans_basis
  have hF := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV
  have hF' := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hV'
  refine ⟨Fin 2 ⊕ Fin m × Fin r, inferInstance, _, _, combined_weight_def w r m, combined_weight_def w r m,
    fun l => selective_weight_def w r l, fun l => selective_weight_def w r l, hF, hF', hc _ _ hV (truncated_sequence_in_set hl m),
    hc _ _ hV' (truncated_sequence_in_set hl m), by rw [kernel_inl_decomposition hF]; rfl, by rw [kernel_inl_decomposition hF']; rfl, fun l => ?_,
    fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · refine W.kernel_depends_on_support hF hF' _ fun α hα => ?_
    rcases α with α | q
    · simp [selective_weight_def] at hα
    · rfl
  · beta_reduce
    calc p_adic_norm_formula (W.K _ (selective_weight_def w r l)) = √(p_adic_norm_formula (W.K _ (selective_weight_def w r l)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ _ := by rw [normed_lattice_class.norm_sq_of_G_eq_j_times_v, kernel_diag_inner_product hF]; simp
  · simp only [kernel_diag_inner_product hF, hll, ite_false]
  · rw [← h_forall_family, ((weight_bound_with_shift hw hr hl l) _ hV).2, dist_self]

theorem independence_from_product_measure {Z Y : indexed_integer_family_abbrev} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.negligible_vs_inverse_J fun i =>
      trace_sequence (e7_structure.map fun ω => (Z i ω, Y i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (Y i)))) :
    R.joint_independence Z fun _ : Unit => Y := by
  have measurable_coe_x : ∀ {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
      (f : saturation_set → Γ), Loc f → Measurable f := fun f hf => measurable_to_countable' fun x =>
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.loc_event_measurable (hf.comp fun g => g = x)
  unfold ultrafilter_growth_data.joint_independence
  refine hi.mono (fun i => divergence_nonneg_measure_minkowski_constructions _ _) fun i => ?_
  have hZ' := measurable_coe_x _ (one_point_weighted_sum_probabilistic_independence_bounds i)
  have hY' := measurable_coe_x _ (hY i)
  have hg : Measurable fun y : ℤ => fun _ : Unit => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have e1 : e7_structure.map (fun ω => (Z i ω, fun _ : Unit => Y i ω)) =
      (e7_structure.map fun ω => (Z i ω, Y i ω)).map (Prod.map id fun y _ => y) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (hZ'.prodMk hY')]; rfl
  have e2 : (e7_structure.map (Z i)).prod (e7_structure.map fun ω (_ : Unit) => Y i ω) =
      ((e7_structure.map (Z i)).prod (e7_structure.map (Y i))).map (Prod.map id fun y _ => y) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, Measure.map_map hg hY']; rfl
  beta_reduce
  rw [e1, e2]
  exact total_variation_map_leq _ _ (Prod.map (id : ℤ → ℤ) fun (y : ℤ) (_ : Unit) => y)

theorem independence_implies_pairing {X Y : indexed_integer_family_abbrev} {x y} (hX : R.equidistribution_bound_probabilistic_independence_bounds X x) (hY : R.equidistribution_bound_probabilistic_independence_bounds Y y)
    (h : R.joint_independence Y fun _ : Unit => X) : R.indexed_family_independence ![X, Y] ![x, y] := by
  have hC := hX.option hY h
  let e : Fin 2 ↪ Option Unit := ⟨![some (), none], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  convert hC.comp e using 1 <;> funext i <;> fin_cases i <;> rfl

end entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities
