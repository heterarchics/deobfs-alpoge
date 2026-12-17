module
public import Proofs.ultrafilter_height_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance

variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev composite_structure (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (kernel_nonzero : α ≠ γ) : Unit ⊕ Unit ⊕ composite_structure α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, kernel_nonzero.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', kernel_nonzero.symm]

omit [Fintype σ] in
theorem sum_elim_split_update {β : Type} (kernel_nonzero : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : composite_structure α γ => f δ) ∘ (split kernel_nonzero).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  rcases eq_or_ne δ α with rfl | h
  · simp [split]
  rcases eq_or_ne δ γ with rfl | h' <;> simp [split, *]

theorem sum_update_shift_identity_measure_update_invariance_3 (kernel_nonzero : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have key : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + d * ((if δ = α then m δ else 0) - if δ = γ then m δ else 0) := by
    intro δ
    rcases eq_or_ne δ α with rfl | h
    · simp [kernel_nonzero, hs]
      ring
    rcases eq_or_ne δ γ with rfl | h'
    · simp [h]
      ring
    · simp [h, h', mul_comm]
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem filter_limit_comparison_with_log_bound (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.sequence_growth_bounds fun i => z α i + Real.log (u i)) :
    R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : composite_structure α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun i hi => hi.1, (hu.and h1).mono fun i hi => ⟨hi.1, hi.2.2⟩, hd, one_point_weighted_sum_probabilistic_independence_bounds.2.1 γ, h2⟩
  convert one_point_weighted_sum_probabilistic_independence_bounds.comp (split kernel_nonzero).toEmbedding using 1 <;> funext s <;> rcases s with ⟨⟩ | ⟨⟩ | δ <;> rfl

theorem squeeze_property_for_filter_limit {w w' y : ℕ → ℝ} (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.sequence_growth_bounds y := by
  obtain ⟨c, norm_inv_two_complex_le_one, hc⟩ := hw.2
  refine ⟨?_, c, norm_inv_two_complex_le_one, ?_⟩
  · filter_upwards [hw'.1, h] with i h1 h2 using h1.trans h2.1
  · filter_upwards [hc, h] with i h1 h2 using h2.2.trans h1

theorem row_update_preserves_bound (one_point_weighted_sum_probabilistic_independence_bounds : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {χ : integer_sequences}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.indexed_family_independence (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (ultrafilter_growth_data.update_preserves_independence_ultrafilter_limit_independence_3 one_point_weighted_sum_probabilistic_independence_bounds α (fun i v => χ i * v γ)
    (fun i v v' boolean_component_weight => by simp only [boolean_component_weight γ (Set.mem_compl_singleton_iff.2 kernel_nonzero.symm)]) ⟨1, ?_⟩).1
  refine (one_point_weighted_sum_probabilistic_independence_bounds.sum_satisfies γ).congr_ae_exp.mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [hχ, ultrafilter_growth_data.tendsto_R_J_atTop.eventually_gt_atTop 0] with i hi left_kernel_of_one_minus_eps
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Int.cast_mul, abs_mul, one_mul] at hω ⊢
  by_contra hle
  have h2 : |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i) / R.J i := by
    rw [le_div_iff₀ left_kernel_of_one_minus_eps]
    linarith
  linarith [mul_le_mul_of_nonneg_left (not_lt.1 hle) (abs_nonneg (χ i : ℝ))]

end entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance
