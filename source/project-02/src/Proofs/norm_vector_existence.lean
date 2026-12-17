import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2
import Proofs.nonarchimedean_valuation_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.invertible_matrix_existence

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

theorem norm_vector_existence (k : main_prop_structure) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
    (hB : transcendental_extension_setup L t) {r r' : ℕ} {ν : ring_hom_data L t → (Fin (r + 1) → Ω) → ℝ≥0}
    (hν : ∀ b, has_orthogonal_basis b.1 (ν b) ⊤) (e : Fin r' → Fin (r + 1) → Ω) (N' : finite_intermediate_fields L t) (A : Finset (Fin (r + 1) → Ω))
    (co : (Fin (r + 1) → Ω) → Fin r' → Ω) (co_intertwining : ∀ v, ∑ i, co v i • e i = v) (hN' : ∀ v ∈ A, ∀ i, co v i ∈ N'.1)
    (τ : ring_hom_data L t → Ω) (hQ : ∀ (b : ring_hom_data L t) (q : A), ν b ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)) ≤ 1)
    (hgen : ∀ (b : ring_hom_data L t) (v : Fin (r + 1) → Ω), ν b v ≤ 1 → ∃ c : A → Ω, (∀ q, b.1 (c q) ≤ 1) ∧
      v = ∑ q, c q • ((τ b)⁻¹ • (q : Fin (r + 1) → Ω)))
    (Con : Finset (ring_hom_data L t × (Fin (r + 1) → Ω))) (operator_sum_decomp : ∀ x ∈ Con, ν x.1 x.2 = 1) :
    ∀ i ≤ r, ∃ h : Fin i → Fin (r + 1) → Ω,
      (∀ j, ∃ η : Fin r' → Ω, (∀ n, η n ∈ N'.1) ∧ h j = ∑ n, η n • e n) ∧
      ∀ x ∈ Con, orthogonal_basis x.1.1 (ν x.1) (Fin.cons x.2 (fun j => (τ x.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω) := by
  have : Infinite L := by
    have := hB.l_alg_closed
    infer_instance
  intro i
  induction i with
  | zero => exact fun _ => ⟨Fin.elim0, fun j => j.elim0, fun x hx => norm_condition_singleton (hν x.1) (operator_sum_decomp x hx) _⟩
  | succ i ih =>
    intro hi
    obtain ⟨h, hη, h_witness_3⟩ := ih (by omega)
    have hS : ∀ x : Con, ∃ S : Submodule L (A → L), S ≠ ⊤ ∧ ∀ l ∉ S, orthogonal_basis x.1.1.1 (ν x.1.1)
        (Fin.snoc (Fin.cons x.1.2 (fun j => (τ x.1.1)⁻¹ • h j) : Fin (i + 1) → Fin (r + 1) → Ω)
          (house_subadditive_house_and_aeval_bounds_2 L Ω (fun q : A => (τ x.1.1)⁻¹ • (q : Fin (r + 1) → Ω)) l) : Fin (i + 1 + 1) → Fin (r + 1) → Ω) :=
      fun x => extend_norm_condition_via_submodule (hν x.1.1) (k.combined_axioms.norm Ω _ _ x.1.1.1) (fun c => x.1.1.b_algebraMap_le_one c) _
        (hQ x.1.1) (hgen x.1.1) _ (h_witness_3 x.1 x.2) (by rw [Module.finrank_fin_fun]; omega)
    choose S nonempty_set h_witness_38 using hS
    obtain ⟨l, hl⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S nonempty_set
    refine ⟨Fin.snoc h (∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)), ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last =>
        refine ⟨fun n => ∑ q : A, algebraMap L Ω (l q) * co q n, fun n => ?_, ?_⟩
        · refine N'.1.sum_mem fun q _ => N'.1.mul_mem ?_ (hN' q q.2 n)
          exact N'.1.algebraMap_mem ⟨algebraMap L Ω (l q), L⟮t⟯.algebraMap_mem (l q)⟩
        · simp only [Fin.snoc_last, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.smul_sum, co_intertwining]
      | cast j => simpa using hη j
    · intro x hx
      have h1 := h_witness_38 ⟨x, hx⟩ l (hl ⟨x, hx⟩)
      have h2 : house_subadditive_house_and_aeval_bounds_2 L Ω (fun q : A => (τ x.1)⁻¹ • (q : Fin (r + 1) → Ω)) l =
          (τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω) := by
        simp only [house_subadditive_house_and_aeval_bounds_2, Finset.smul_sum]
        exact Finset.sum_congr rfl fun q _ => smul_comm _ _ _
      have h3 : (fun j => (τ x.1)⁻¹ • Fin.snoc h (∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) j) =
          Fin.snoc (fun j => (τ x.1)⁻¹ • h j) ((τ x.1)⁻¹ • ∑ q : A, algebraMap L Ω (l q) • (q : Fin (r + 1) → Ω)) :=
        Fin.comp_snoc (fun v => (τ x.1)⁻¹ • v) h _
      rw [h3, Fin.cons_snoc_eq_snoc_cons, ← h2]
      exact h1

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.invertible_matrix_existence
