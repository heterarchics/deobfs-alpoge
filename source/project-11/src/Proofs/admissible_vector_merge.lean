module

public import Proofs.partition_weight_growth

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
open Function (update update_self update_of_ne update_idem update_comm)

variable {R : ultrafilter_growth_data} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → indexed_integer_family_abbrev} {z : ρ → ℕ → ℝ}

theorem update_preserves_admissibility (h : R.indexed_family_independence V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.distribution_approximation (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.indexed_family_independence (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (ultrafilter_growth_data.update_preserves_independence_ultrafilter_limit_independence_2 h α f hf ⟨1, ultrafilter_growth_data.negligible_vs_inverse_J.mono' hs.interval_index_set (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ left_kernel_of_one_minus_eps, ← Real.exp_log left_kernel_of_one_minus_eps, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω

theorem merge_two_admissible_vectors (h : R.indexed_family_independence V z) {α γ : ρ} (kernel_nonzero : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.indexed_family_independence (update V α (V α + V γ)) z :=
  update_preserves_admissibility h α (fun _ x => x γ) (fun _ _ _ e => e γ kernel_nonzero.symm) (h.implies_pointwise γ) hle

theorem kernel_invariance_under_merge (W : cone_framework R) (h : cone_framework.good_tuple_structure_truncated_gauge_approximation R V) {α γ : ρ} (kernel_nonzero : α ≠ γ)
    (hs : ∃ s, R.distribution_approximation (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, tag_of (fun j => b (α, j)) l ≤ tag_of (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.K_update_invariance V α γ 1 1 b kernel_nonzero h.1 h.2 (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (ultrafilter_growth_data.const_ultrafilter_limit_independence 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this

structure approximation_condition_weighted_triple_approximation (R : ultrafilter_growth_data) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  h_alpha_ne_prime : α ≠ p
  h_alpha_ne_q : α ≠ q
  alpha_ne_gamma : α ≠ γ
  scaled_rational_vector_pair : p ≠ q
  h_ne : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i

variable {u : ℕ → ℕ} {α p q γ : ρ}

theorem log_j_nonneg_admissibility_kernel_invariance_2 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1).mono fun _ left_kernel_of_one_minus_eps => Real.log_nonneg left_kernel_of_one_minus_eps

theorem squeeze_admissibility {x y w : ℕ → ℝ} (hy : R.sequence_growth_bounds y) (hw : R.sequence_growth_bounds w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.sequence_growth_bounds x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁

omit [DecidableEq ρ] in
theorem approximation_condition_weighted_triple_approximation.shifted_zp_admissible (s : approximation_condition_weighted_triple_approximation R u z α p q γ) (h : R.indexed_family_independence V z) : R.sequence_growth_bounds fun i => z p i + Real.log (u i) := by
  refine squeeze_admissibility (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, log_j_nonneg_admissibility_kernel_invariance_2] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩

omit [Fintype ρ] [DecidableEq ρ] in
theorem approximation_condition_weighted_triple_approximation.tail_span (s : approximation_condition_weighted_triple_approximation R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, log_j_nonneg_admissibility_kernel_invariance_2] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]

omit [DecidableEq ρ] in
theorem approximation_condition_weighted_triple_approximation.implies_pointwise (s : approximation_condition_weighted_triple_approximation R u z α p q γ) (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) (h : R.indexed_family_independence V z) :
    R.distribution_approximation (card_le_pow_self u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.scaled_rational_vector_pair, absurd e.symm s.scaled_rational_vector_pair, rfl]⟩
  have fiber_sum_over_index : R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → indexed_integer_family_abbrev) (z p) (z q) Empty.elim u :=
    { indexed_family_indep := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      image_of_X_in_quotient := s.pair.mono fun _ h => h.1
      h_eventual_log_bound := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      sequence_growth := h.2.1 q
      size := s.shifted_zp_admissible h }
  exact fiber_sum_over_index.u_smul_X_plus_Y_height ()

theorem approximation_condition_weighted_triple_approximation.full_update_admissible (s : approximation_condition_weighted_triple_approximation R u z α p q γ) (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) (h : R.indexed_family_independence V z) :
    R.indexed_family_independence (update V α (V α + (card_le_pow_self u • V p + V q))) z :=
  update_preserves_admissibility h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.h_alpha_ne_prime.symm, e q s.h_alpha_ne_q.symm])
    (s.implies_pointwise hu h) s.top

variable {a b c : ℕ → ℕ} (W : main_structure_measure_minkowski_constructions R a b c) {w : ρ × Fin R.n → ℝ≥0}

theorem inf_measure_invariance_under_scaled_update (hn : 0 < R.n) (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) (s : approximation_condition_weighted_triple_approximation R u z α p q γ) (h : R.indexed_family_independence V z)
    (hpq : interleave_condition (fun j => w (p, j)) fun j => w (q, j)) (h_alpha_eq_p : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (card_le_pow_self u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.full_update_admissible hu h
  have scaled_gamma_def := W.partition_function_update_invariance hn hu (hu.2.2 u rfl) h s.scaled_rational_vector_pair s.pair (s.shifted_zp_admissible h) w hpq
  have back := W.partition_function_update_invariance hn hu (hu.2.2 u rfl) h' s.scaled_rational_vector_pair s.pair (s.shifted_zp_admissible h) w hpq
  have flat_case_split : cone_framework.good_tuple_structure_truncated_gauge_approximation R (update V p (card_le_pow_self u • V p + V q)) := by
    have := (cone_framework.good_tuple_structure_truncated_gauge_approximation.is_good_family_intro h).upper_unipotent_3x3 s.scaled_rational_vector_pair (β := card_le_pow_self u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.implies_pointwise hu h⟩
    simpa only [one_smul] using this
  have flat := kernel_invariance_under_merge W.tocone_framework flat_case_split s.h_alpha_ne_prime (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.h_alpha_ne_prime] using h'.implies_pointwise α⟩ fun l => by simp only [h_alpha_eq_p, le_refl]
  simp only [place_type_measure_minkowski_constructions.submodule_x, update_of_ne s.h_alpha_ne_prime.symm, update_of_ne s.h_alpha_ne_q.symm] at scaled_gamma_def back
  rw [update_self, update_of_ne s.h_alpha_ne_prime, update_comm s.h_alpha_ne_prime.symm] at flat
  rw [← back, flat, scaled_gamma_def]

theorem inf_measure_invariance_under_gamma_update (hn : 0 < R.n) (hu : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) (s : approximation_condition_weighted_triple_approximation R u z α p q γ) (h : R.indexed_family_independence V z)
    (hpq : interleave_condition (fun j => w (p, j)) fun j => w (q, j)) (h_alpha_eq_p : ∀ j, w (α, j) = w (p, j))
    (weight_agreement : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → indexed_integer_family_abbrev}, R.indexed_family_independence V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    kernel_invariance_under_merge W.tocone_framework (.is_good_family_intro h') s.h_ne
      ⟨_, by simpa only [update_self] using (merge_two_admissible_vectors h' s.h_ne s.low).implies_pointwise q⟩ fun l => by simp only [weight_agreement, le_refl]
  have h' := merge_two_admissible_vectors h s.alpha_ne_gamma s.tail_span
  rw [← inf_measure_invariance_under_scaled_update W hn hu s h' hpq h_alpha_eq_p, ← low (s.full_update_admissible hu h'), ← low h,
    ← inf_measure_invariance_under_scaled_update W hn hu s (merge_two_admissible_vectors h s.h_ne s.low) hpq h_alpha_eq_p]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.h_alpha_ne_prime.symm, update_of_ne s.h_alpha_ne_q.symm, update_of_ne s.alpha_ne_gamma.symm,
    update_of_ne s.h_alpha_ne_q, update_of_ne s.scaled_rational_vector_pair, update_comm s.h_alpha_ne_q]
  congr 1
  abel

end entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
