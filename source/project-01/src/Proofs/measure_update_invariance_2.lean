module

public import Proofs.ultrafilter_height_convergence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance

variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ}

abbrev lie_lattice_structured_proposition (α γ : σ) : Type := {δ // δ ≠ α ∧ δ ≠ γ}

def split (kernel_nonzero : α ≠ γ) : Unit ⊕ Unit ⊕ lie_lattice_structured_proposition α γ ≃ σ where
  toFun := Sum.elim (fun _ => α) (Sum.elim (fun _ => γ) Subtype.val)
  invFun δ := if h : δ = α then .inl () else if h' : δ = γ then .inr (.inl ()) else .inr (.inr ⟨δ, h, h'⟩)
  left_inv := by
    rintro (_ | _ | ⟨δ, h, h'⟩) <;> simp [*, kernel_nonzero.symm]
  right_inv δ := by
    by_cases h : δ = α
    · simp [h]
    · by_cases h' : δ = γ <;> simp [h, h', kernel_nonzero.symm]

omit [Fintype σ] in
theorem split_compose_update {β : Type} (kernel_nonzero : α ≠ γ) (p q : β) (f : σ → β) :
    Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun δ : lie_lattice_structured_proposition α γ => f δ) ∘ (split kernel_nonzero).symm.toEmbedding =
      Function.update (Function.update f γ q) α p := by
  funext δ
  obtain ⟨s, rfl⟩ := (split kernel_nonzero).surjective δ
  rw [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rcases s with _ | _ | ⟨δ, h, h'⟩ <;> simp [split, *, kernel_nonzero.symm]

theorem sum_update_shift_identity_measure_update_invariance_2 (kernel_nonzero : α ≠ γ) (s m : σ → ℝ) (d : ℝ) (hs : s α = s γ) :
    ∑ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      ∑ δ, m δ * s δ + d * (m α - m γ) := by
  have reindex_valuation : ∀ δ, Function.update (Function.update s γ (s γ - d)) α (s γ + d) δ * m δ =
      m δ * s δ + ((if δ = α then d * m α else 0) - if δ = γ then d * m γ else 0) := fun δ => by
    by_cases h : δ = α
    · simp only [h, Function.update_self, kernel_nonzero, hs, ite_true, ite_false]
      ring
    · by_cases h' : δ = γ
      · simp only [h', Function.update_of_ne kernel_nonzero.symm, Function.update_self, kernel_nonzero.symm, ite_true, ite_false]
        ring
      · simp only [Function.update_of_ne h, Function.update_of_ne h', h, h', ite_false]
        ring
  simp only [reindex_valuation, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem ultrafilter_limit_preservation (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (hd : 0 < R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.sequence_growth_bounds fun i => z α i + Real.log (u i)) :
    R.height_data_structure_ultrafilter_limit_independence (fun _ : Unit => Z α) (fun _ => Z γ) (fun δ : lie_lattice_structured_proposition α γ => Z δ) (z α) (z γ) (fun δ => z δ) u := by
  refine ⟨?_, h1.mono fun _ h => h.1, hu.and (h1.mono fun _ h => h.2), hd, morphism_evaluation_at_points.2.1 γ, h2⟩
  convert morphism_evaluation_at_points.comp (split kernel_nonzero).toEmbedding using 1 <;> funext s <;> rcases s with _ | _ | _ <;> rfl

theorem squeeze_property {w w' y : ℕ → ℝ} (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h : ∀ᶠ i in (R.U : Filter ℕ), w' i ≤ y i ∧ y i ≤ w i) : R.sequence_growth_bounds y := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hw'.1, h] with i h₀ h₁ using h₀.trans h₁.1
  · filter_upwards [hwc, h] with i h₀ h₁ using h₁.2.trans h₀

theorem decay_preserved_under_row_update (morphism_evaluation_at_points : R.indexed_family_independence Z z) (kernel_nonzero : α ≠ γ) {χ : integer_sequences}
    (hχ : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(χ i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.indexed_family_independence (Function.update Z α (Z α + χ • Z γ)) z := by
  refine (ultrafilter_growth_data.update_preserves_independence_ultrafilter_limit_independence_2 morphism_evaluation_at_points α (fun i x => χ i * x γ) (fun i x y h => congrArg _ (h γ kernel_nonzero.symm)) ⟨1, ?_⟩).1
  refine ultrafilter_growth_data.negligible_vs_inverse_J.mono' (morphism_evaluation_at_points.implies_pointwise γ).fin_le_prefix (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hχ, entropy_asymptotic_bounds.J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  refine measureReal_mono fun ω hω => ?_
  by_contra small
  rw [Set.mem_ofPred_eq, not_lt] at small
  rw [Set.mem_ofPred_eq, one_mul, div_lt_iff₀ left_kernel_of_one_minus_eps, Int.cast_mul, abs_mul] at hω
  have := mul_le_mul_of_nonneg_left small (mul_nonneg left_kernel_of_one_minus_eps.le (abs_nonneg (χ i : ℝ)))
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.measure_update_invariance
