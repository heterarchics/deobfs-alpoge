module

public import Proofs.admissible_vector_merge

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
open Function (update update_of_ne)

variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def indicator_embed {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : cone_framework R) {V : σ ⊕ Fin m × Fin 2 → indexed_integer_family_abbrev}

theorem ext_K_composition (h : cone_framework.good_tuple_structure_truncated_gauge_approximation R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.K_embedding_invariance V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem kernel_pair_inner_product_formula (h : cone_framework.good_tuple_structure_truncated_gauge_approximation R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    inner_product_form (W.K V (indicator_embed σ y l)) (W.K V (indicator_embed σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.K_inner_product_formula h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [indicator_embed, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [indicator_embed, e]

theorem kernel_invariant_under_update_admissibility_kernel_invariance_2 [DecidableEq σ] {α : σ} {Z : indexed_integer_family_abbrev} (h : cone_framework.good_tuple_structure_truncated_gauge_approximation R V) (h' : cone_framework.good_tuple_structure_truncated_gauge_approximation R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (indicator_embed σ y l) = W.K V (indicator_embed σ y l) :=
  W.kernel_well_defined_on_agreement h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def shifted_weight_pair (R : ultrafilter_growth_data) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem shifted_weight_preserves_growth_condition {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.sequence_growth_bounds (shifted_weight_pair R w' b) := by
  refine squeeze_admissibility hw' hw ?_
  filter_upwards [h2, log_j_nonneg_admissibility_kernel_invariance_2] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [shifted_weight_pair, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem cross_component_bound {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (kernel_nonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    approximation_condition_weighted_triple_approximation R u (Sum.elim z fun k : Fin m × Fin 2 => shifted_weight_pair R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  h_alpha_ne_prime := Sum.inl_ne_inr
  h_alpha_ne_q := Sum.inl_ne_inr
  alpha_ne_gamma := Sum.inl_injective.ne kernel_nonzero
  scaled_rational_vector_pair := by simp
  h_ne := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, log_j_nonneg_admissibility_kernel_invariance_2] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, log_j_nonneg_admissibility_kernel_invariance_2] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
