import Proofs.sieve_approximation_implications

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.structure_lt_m.polynomial_function_family.zeta_distance_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E bounded_height_framework.E.structure_lt_m

theorem restrict_to_single_index {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → ZMod q}
    (h : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω)) (β : σ) : probabilistic_independence_bounds.proper_analytic_action_data (E β) :=
  h.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c => ⟨fun _ => c, rfl⟩)

section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}

theorem zeta_single_support_decomposition (hz : minkowski_functional_axioms ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → saturation_set → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ) (hF : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl

theorem zeta_single_support_distance_bound (hz : minkowski_functional_axioms ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → saturation_set → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω)) (h_k_exists_3 : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(probabilistic_independence_bounds.H fun ω => E β ω - E' β ω) := by
  rw [zeta_single_support_decomposition hz E a β hE, zeta_single_support_decomposition hz E' a β h_k_exists_3]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (restrict_to_single_index hE β) (restrict_to_single_index h_k_exists_3 β)

theorem zeta_full_distance_bound (hz : minkowski_functional_axioms ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → saturation_set → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω)) (h_k_exists_3 : probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) * √(probabilistic_independence_bounds.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0) (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(probabilistic_independence_bounds.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ h_k_exists_3 hc, show E ∘ i = E' ∘ i from funext fun x => x.elim, dist_self]
      simp
    | insert β s hβ ih =>
      have exists_integer_valued_element_sharing_kernel : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [exists_integer_valued_element_sharing_kernel, hz.add E _ _ hE, hz.add E' _ _ h_k_exists_3, Finset.sum_insert hβ]
      exact (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add (zeta_single_support_distance_bound hz E E' a β hE h_k_exists_3) ih)
  simpa using hsplit Finset.univ

end

theorem opaque_prop_implication_5 : prop_implication_5 := by
  intro hV h_witness_28
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_remaining_9, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE h_k_exists_3 hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', h_destructured_4⟩ := h_k_exists_3
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have h_pos_log_nonneg : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) h_destructured_4
  have nonvanishing_log_representation : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.linear_poly_t := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, probabilistic_independence_bounds.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * (n * S.linear_poly_t) := by
    intro α
    have h1 := h_remaining_9 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', h_destructured_4⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left nonvanishing_log_representation (add_nonneg hp0 h_pos_log_nonneg)
    linarith
  refine (zeta_full_distance_bound (S.property_row_ops_weighted_comb P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(probabilistic_independence_bounds.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.linear_poly_t)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.mutual_info_fano_fintype (p + p') := by
        rw [chain_threshold_structure.mutual_info_fano_fintype, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring

end bounded_height_framework.E.structure_lt_m.polynomial_function_family.zeta_distance_bounds
