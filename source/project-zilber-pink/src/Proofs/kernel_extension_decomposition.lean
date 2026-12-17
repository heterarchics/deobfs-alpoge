module
public import Proofs.ultrafilter_perturbation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
open Function (update update_of_ne)

variable {R : ultrafilter_growth_data} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def support_image {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : cone_framework R) {V : σ ⊕ Fin m × Fin 2 → indexed_integer_family_abbrev}

theorem k_function_extension_decomposition (h : cone_framework.compatible_family_truncated_gauge_approximation R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a := by
  rw [W.entropy_invariant_under_embedding_reindex V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])]
  rfl

theorem k_pairing_formula (h : cone_framework.compatible_family_truncated_gauge_approximation R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    fin_sum_inclusion (W.K V (support_image σ y l)) (W.K V (support_image σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.kernel_inner_product_formula_indexed_family_kernel h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ kernel_nonzero => by simp [support_image, kernel_nonzero]) (by simp)]
  split_ifs with hl <;> simp [support_image, hl]

theorem k_invariant_under_update [DecidableEq σ] {α : σ} {Z : indexed_integer_family_abbrev} (h : cone_framework.compatible_family_truncated_gauge_approximation R V) (h' : cone_framework.compatible_family_truncated_gauge_approximation R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (support_image σ y l) = W.K V (support_image σ y l) :=
  W.kernel_depends_on_support h' h _ fun β hβ => by
    rcases β with β | k
    · simp [support_image] at hβ
    · exact update_of_ne (by simp) _ _

noncomputable def shifted_weight_pair (R : ultrafilter_growth_data) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem preserved_under_transform_admissibility_kernel_invariance {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.sequence_growth_bounds w) (hw' : R.sequence_growth_bounds w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.sequence_growth_bounds (shifted_weight_pair R w' b) := by
  obtain ⟨c, hc, hwc⟩ := hw.2
  refine ⟨(hw'.1.and (log_j_nonneg_admissibility_kernel_invariance_3 (R := R))).mono fun i ⟨h, left_kernel_of_one_minus_eps⟩ => ?_, c, hc,
    ((h2.and (log_j_nonneg_admissibility_kernel_invariance_3 (R := R))).and hwc).mono fun i ⟨⟨h, left_kernel_of_one_minus_eps⟩, h'⟩ => ?_⟩
  · fin_cases b <;> simp [shifted_weight_pair] <;> linarith
  · have := Real.log_natCast_nonneg (u i)
    fin_cases b <;> simp [shifted_weight_pair] <;> linarith

omit [Fintype σ] in
theorem cross_term_bound_for_distinct_indices {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (kernel_nonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    lifting_structure_weighted_triple_approximation R u (Sum.elim z fun k : Fin m × Fin 2 => shifted_weight_pair R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) := by
  refine ⟨by simp, by simp, by simpa using kernel_nonzero, by simp, by simp, ?_, ?_, ?_⟩
  · filter_upwards [h1, log_j_nonneg_admissibility_kernel_invariance_3 (R := R)] with i h left_kernel_of_one_minus_eps
    simp [shifted_weight_pair]
    constructor <;> linarith
  · filter_upwards [h2, log_j_nonneg_admissibility_kernel_invariance_3 (R := R)] with i h left_kernel_of_one_minus_eps
    simp [shifted_weight_pair]
    linarith
  · exact Filter.Eventually.of_forall fun i => by simp [shifted_weight_pair]

end entropy_decomposition_determinant.measure_minkowski_constructions.ultrafilter_limit_structure_height_and_prime_bounds
