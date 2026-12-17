module

public import Proofs.tail_sum_weight

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_update_decay
open ultrafilter_growth_data Function

variable {R : ultrafilter_growth_data} {σ : Type}

theorem weight_nonneg_row_update_decay (𝔭 : place_type_measure_minkowski_constructions) (i : ℕ) : 0 ≤ 𝔭.summand_weight i := by
  cases 𝔭 <;> simp [place_type_measure_minkowski_constructions.summand_weight]

theorem decay_preserved_under_scalar_mult {Y : indexed_integer_family_abbrev} {N N' : ℕ → ℝ} (h : R.equiv_structure Y N) (u : integer_sequences)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.equiv_structure (u • Y) N' := by
  refine negligible_vs_inverse_J.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, smul_apply_pointwise, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def upper_unipotent_3x3 [DecidableEq σ] (α γ : σ) (u : integer_sequences) (Z : σ → indexed_integer_family_abbrev) : σ → indexed_integer_family_abbrev := update Z α (Z α + u • Z γ)

section valuation_pullback_relations
variable [DecidableEq σ] {α β γ : σ}

theorem row_update_involutive_row_update_decay_2 (kernel_nonzero : α ≠ γ) (u : integer_sequences) (Z : σ → indexed_integer_family_abbrev) : upper_unipotent_3x3 α γ u (upper_unipotent_3x3 α γ (-u) Z) = Z := by
  simp [upper_unipotent_3x3, kernel_nonzero.symm]

theorem row_update_commutation (hαβ : α ≠ β) (h_beta_eq_gamma : β ≠ γ) (hαγ : α ≠ γ) (u v : integer_sequences) (Z : σ → indexed_integer_family_abbrev) :
    upper_unipotent_3x3 α β (-u) (upper_unipotent_3x3 β γ (-v) (upper_unipotent_3x3 α β u (upper_unipotent_3x3 β γ v Z))) = upper_unipotent_3x3 α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, upper_unipotent_3x3, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne h_beta_eq_gamma.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, upper_unipotent_3x3, update_self, update_of_ne hαβ.symm, update_of_ne h_beta_eq_gamma.symm, update_of_ne hαγ.symm]
      module
    · simp only [upper_unipotent_3x3, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem decay_preserved_under_row_update {Z : σ → indexed_integer_family_abbrev} {s} (h : R.indexed_family_independence Z s) (kernel_nonzero : α ≠ γ) {u : integer_sequences}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.indexed_family_independence (upper_unipotent_3x3 α γ u Z) s := by
  refine (update_preserves_independence_ultrafilter_limit_independence_2 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ kernel_nonzero.symm)) ⟨1, ?_⟩).1
  refine decay_preserved_under_scalar_mult (h.implies_pointwise γ).interval_index_set u ?_
  filter_upwards [hu, entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  rw [le_div_iff₀ left_kernel_of_one_minus_eps]
  linarith

variable (W : cone_framework R) (𝔭 : place_type_measure_minkowski_constructions) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def is_orthogonal_all_levels (α γ : σ) (u : integer_sequences) : Prop := ∀ Z : σ → indexed_integer_family_abbrev, R.indexed_family_independence Z s →
  R.indexed_family_independence (upper_unipotent_3x3 α γ u Z) s ∧ W.ν 𝔭 (W.K (upper_unipotent_3x3 α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem is_orthogonal_all_levels.relation_transitive_product (hαβ : α ≠ β) (h_beta_eq_gamma : β ≠ γ) (hαγ : α ≠ γ) {u v : integer_sequences} (hu : is_orthogonal_all_levels W 𝔭 s a α β u)
    (hu' : is_orthogonal_all_levels W 𝔭 s a α β (-u)) (boolean_component_weight : is_orthogonal_all_levels W 𝔭 s a β γ v) (hv' : is_orthogonal_all_levels W 𝔭 s a β γ (-v)) :
    is_orthogonal_all_levels W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := boolean_component_weight Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← row_update_commutation hαβ h_beta_eq_gamma hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem relation_from_growth_bound {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (kernel_nonzero : α ≠ γ) (hE : W.field_lifting_and_implicit_function 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.summand_weight i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) :
    is_orthogonal_all_levels W 𝔭 s a α γ 𝔭.summand_weight ∧ is_orthogonal_all_levels W 𝔭 s a α γ (-𝔭.summand_weight) := by
  have habs : ∀ i, |(𝔭.summand_weight i : ℝ)| = 𝔭.summand_weight i := fun i => abs_of_nonneg (by exact_mod_cast weight_nonneg_row_update_decay 𝔭 i)
  have step : ∀ Z, R.indexed_family_independence Z s → W.ν 𝔭 (W.K (upper_unipotent_3x3 α γ 𝔭.summand_weight Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a kernel_nonzero h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨decay_preserved_under_row_update h kernel_nonzero (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.indexed_family_independence (upper_unipotent_3x3 α γ (-𝔭.summand_weight) Z) s :=
    decay_preserved_under_row_update h kernel_nonzero (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', row_update_involutive_row_update_decay_2 kernel_nonzero]⟩

theorem relation_power_of_sequence {𝔖 r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    is_orthogonal_all_levels W 𝔭 s a (e 0) (e (k + 1)) (𝔭.summand_weight ^ (k + 1)) ∧ is_orthogonal_all_levels W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.summand_weight ^ (k + 1)) := by
  have step : ∀ k < r, is_orthogonal_all_levels W 𝔭 s a (e k) (e (k + 1)) 𝔭.summand_weight ∧ is_orthogonal_all_levels W 𝔭 s a (e k) (e (k + 1)) (-𝔭.summand_weight) := by
    intro k hk
    refine relation_from_growth_bound hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact wt_succ_dominates _ _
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
end valuation_pullback_relations

theorem iterated_exponential_decay_bound {W : cone_framework R} {𝔭 : place_type_measure_minkowski_constructions} {𝔖 r z} (hl : W.chain_condition_indexed_family_kernel 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.summand_weight i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i h₁ h₂ left_kernel_of_one_minus_eps
    have h0 : (0 : ℝ) ≤ 𝔭.summand_weight i := by exact_mod_cast weight_nonneg_row_update_decay 𝔭 i
    have h₃ : 𝔭.summand_weight i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) left_kernel_of_one_minus_eps
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end entropy_decomposition_determinant.measure_minkowski_constructions.row_update_decay
