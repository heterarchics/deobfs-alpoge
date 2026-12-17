module

public import Proofs.tail_sum_minkowski

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_update_decay
open ultrafilter_growth_data Function

variable {R : ultrafilter_growth_data} {σ : Type}

theorem sequence_nonneg_row_update_decay (𝔭 : transcendental_witness) (i : ℕ) : 0 ≤ 𝔭.summand_weight i := by
  cases 𝔭 <;> simp [transcendental_witness.summand_weight]
theorem bounded_scalar_preserves_relation {Y : indexed_integer_family_abbrev} {N N' : ℕ → ℝ} (h : R.morphism_structure Y N) (u : integer_sequences)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.morphism_structure (u • Y) N' := by
  unfold ultrafilter_growth_data.morphism_structure at h ⊢
  refine h.mono' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu] with i hi
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, smul_apply_pointwise, Int.cast_mul, abs_mul] at hω ⊢
  nlinarith [abs_nonneg (u i : ℝ)]
def apply_equiv_x [DecidableEq σ] (α γ : σ) (u : integer_sequences) (Z : σ → indexed_integer_family_abbrev) : σ → indexed_integer_family_abbrev :=
  update Z α (Z α + u • Z γ)

section valuation_pullback_relations
variable [DecidableEq σ] {α β γ : σ}

theorem row_update_involutive_row_update_decay_3 (kernel_nonzero : α ≠ γ) (u : integer_sequences) (Z : σ → indexed_integer_family_abbrev) :
    apply_equiv_x α γ u (apply_equiv_x α γ (-u) Z) = Z := by
  simp [apply_equiv_x, kernel_nonzero.symm]
theorem commutator_row_operations (hαβ : α ≠ β) (h_beta_eq_gamma : β ≠ γ) (hαγ : α ≠ γ) (u v : integer_sequences)
    (Z : σ → indexed_integer_family_abbrev) :
    apply_equiv_x α β (-u) (apply_equiv_x β γ (-v) (apply_equiv_x α β u (apply_equiv_x β γ v Z))) = apply_equiv_x α γ (u * v) Z := by
  funext δ i ω
  simp only [apply_equiv_x, update_apply, hαβ, h_beta_eq_gamma, hαγ, hαβ.symm, h_beta_eq_gamma.symm, hαγ.symm, if_false]
  split_ifs <;> subst_vars <;> simp <;> ring
variable [Fintype σ]

theorem row_update_preserves_bound {Z : σ → indexed_integer_family_abbrev} {s} (h : R.indexed_family_independence Z s) (kernel_nonzero : α ≠ γ) {u : integer_sequences}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.indexed_family_independence (apply_equiv_x α γ u Z) s := by
  refine (update_preserves_independence_ultrafilter_limit_independence_3 h α (fun i v => u i * v γ) (fun i x y e => by
    simp only [e γ kernel_nonzero.symm]) ⟨1, bounded_scalar_preserves_relation (h.sum_satisfies γ).congr_ae_exp u ?_⟩).1
  filter_upwards [hu, R.tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi hj
  rw [one_mul, le_div_iff₀ hj]
  linarith
variable (W : cone_framework R) (𝔭 : transcendental_witness) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def good_matrix_predicate (α γ : σ) (u : integer_sequences) : Prop := ∀ Z : σ → indexed_integer_family_abbrev, R.indexed_family_independence Z s →
  R.indexed_family_independence (apply_equiv_x α γ u Z) s ∧ W.ν 𝔭 (W.K (apply_equiv_x α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem good_matrix_predicate.commutator_product (hαβ : α ≠ β) (h_beta_eq_gamma : β ≠ γ) (hαγ : α ≠ γ) {u v : integer_sequences}
    (hu : good_matrix_predicate W 𝔭 s a α β u) (hu' : good_matrix_predicate W 𝔭 s a α β (-u)) (boolean_component_weight : good_matrix_predicate W 𝔭 s a β γ v)
    (hv' : good_matrix_predicate W 𝔭 s a β γ (-v)) :
    good_matrix_predicate W 𝔭 s a α γ (u * v) := by
  intro Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨h1, e1⟩ := boolean_component_weight Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨h2, e2⟩ := hu _ h1
  obtain ⟨h3, g_inverse_lipschitz⟩ := hv' _ h2
  obtain ⟨h4, eventually_property_c_at_top⟩ := hu' _ h3
  rw [← commutator_row_operations hαβ h_beta_eq_gamma hαγ u v Z]
  exact ⟨h4, eventually_property_c_at_top.trans (g_inverse_lipschitz.trans (e2.trans e1))⟩
theorem from_sequence_component {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (kernel_nonzero : α ≠ γ) (hE : W.matrix_reduction_relation 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.summand_weight i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) :
    good_matrix_predicate W 𝔭 s a α γ 𝔭.summand_weight ∧ good_matrix_predicate W 𝔭 s a α γ (-𝔭.summand_weight) := by
  have hc : ∀ {Z : σ → indexed_integer_family_abbrev}, R.indexed_family_independence Z s → ∀ u : integer_sequences, (u = 𝔭.summand_weight ∨ u = -𝔭.summand_weight) →
      R.indexed_family_independence (apply_equiv_x α γ u Z) s := fun one_point_weighted_sum_probabilistic_independence_bounds u hu' => row_update_preserves_bound one_point_weighted_sum_probabilistic_independence_bounds kernel_nonzero (by
    filter_upwards [hu] with i hi
    rcases hu' with rfl | rfl <;> simpa [abs_of_nonneg, sequence_nonneg_row_update_decay] using hi)
  have key : ∀ Z, R.indexed_family_independence Z s → W.ν 𝔭 (W.K (apply_equiv_x α γ 𝔭.summand_weight Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z one_point_weighted_sum_probabilistic_independence_bounds => hE Z s α γ a kernel_nonzero one_point_weighted_sum_probabilistic_independence_bounds rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z one_point_weighted_sum_probabilistic_independence_bounds => ⟨hc one_point_weighted_sum_probabilistic_independence_bounds _ (.inl rfl), key Z one_point_weighted_sum_probabilistic_independence_bounds⟩, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ⟨hc one_point_weighted_sum_probabilistic_independence_bounds _ (.inr rfl), ?_⟩⟩
  have := key _ (hc one_point_weighted_sum_probabilistic_independence_bounds _ (.inr rfl))
  rwa [row_update_involutive_row_update_decay_3 kernel_nonzero, eq_comm] at this
theorem power_of_sequence {𝔖 r z} (hl : W.step_condition 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    good_matrix_predicate W 𝔭 s a (e 0) (e (k + 1)) (𝔭.summand_weight ^ (k + 1)) ∧
      good_matrix_predicate W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.summand_weight ^ (k + 1)) := by
  have st : ∀ k < r, good_matrix_predicate W 𝔭 s a (e k) (e (k + 1)) 𝔭.summand_weight ∧
      good_matrix_predicate W 𝔭 s a (e k) (e (k + 1)) (-𝔭.summand_weight) := fun k hk => by
    refine from_sequence_component hs (he _ _ (by omega) hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).1)
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).2)
    · rw [ha k hk.le, ha (k + 1) hk, show r - k = r - (k + 1) + 1 by omega]
      exact wt_succ_strictly_greater _ _
  induction k with
  | zero => simpa using st 0 hk
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := st (k + 1) hk
    have d1 := he 0 (k + 1) (by omega) (by omega)
    have d2 := he (k + 1) (k + 2) (by omega) hk
    have d3 := he 0 (k + 2) (by omega) hk
    rw [pow_succ, ← neg_mul]
    exact ⟨h1.commutator_product d1 d2 d3 h2 h3 h4, h2.commutator_product d1 d2 d3 (by rwa [neg_neg]) h3 h4⟩
end valuation_pullback_relations

theorem poly_times_exp_bounded {W : cone_framework R} {𝔭 : transcendental_witness} {𝔖 r z} (hl : W.step_condition 𝔭 𝔖 r z) (k : ℕ)
    (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.summand_weight i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, R.tendsto_R_J_atTop.eventually_ge_atTop 1]
      with i h1 h2 h3
    have hm : (0 : ℝ) ≤ 𝔭.summand_weight i := by exact_mod_cast sequence_nonneg_row_update_decay 𝔭 i
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm k)).trans h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hm (Real.exp_pos (z (k + 1) i)).le)]
end entropy_decomposition_determinant.measure_minkowski_constructions.row_update_decay
