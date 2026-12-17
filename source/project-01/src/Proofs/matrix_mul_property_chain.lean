import Proofs.local_data_structures
import Proofs.algebraic_lifting_tools
set_option autoImplicit false

namespace ideal_saturation_main_theorems.K
open Matrix

theorem iterated_tower_bounds.banded_product_preserves_banded {R ι Λ : Type} [CommRing R] [Fintype ι] {κ : ι → Λ} {g h : Matrix ι ι R} (hg : partition_block κ g) (hh : partition_block κ h) :
    partition_block κ (g * h) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : κ i = κ l
  · rw [hh l j (h1 ▸ hij), mul_zero]
  · rw [hg i l h1, zero_mul]

theorem implication_chain_derivation_valuation_framework : weighted_determinant_axioms → convex_combination_variance_bound → matrix_degree_bound_with_field_embedding := by
  intro al galois_topology_filter Ω ι Λ _ _ _ _ m κ x hx
  have hw : ∀ (I : Fin m → ι) (n : ι → ℕ), ∑ i, wt I i * n i = ∑ s, n (I s) := fun I n => (iterated_tower_bounds.ef I n).symm
  have kernel_nonzero : ∀ h : Matrix ι ι Ω, h.det ≠ 0 → {I | H_det_one h x I ≠ 0}.Nonempty := by
    intro h hh
    by_contra h0
    have h1 : ∀ I, H_det_one h x I = 0 := fun I => by_contra fun hI => h0 ⟨I, hI⟩
    obtain ⟨h2, h3, -⟩ := al Ω ι m 0 (fun _ => 0) h⁻¹ h x
    rw [Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.2 hh), h3] at h2
    apply hx
    rw [h2]
    funext I
    exact Finset.sum_eq_zero fun J _ => by rw [h1, mul_zero]
  obtain ⟨S, ⟨h, hb, hd, rfl⟩, d, n, d0, c1, c2⟩ := iterated_tower_bounds.index_type_constructor (J := Fin m → ι) (ι := ι) wt
    {S | ∃ h : Matrix ι ι Ω, partition_block κ h ∧ h.det ≠ 0 ∧ S = {I | H_det_one h x I ≠ 0}}
    ⟨_, 1, fun i j hij => Matrix.one_apply_ne fun e => hij (by rw [e]), by simp, rfl⟩ (by
      rintro S ⟨h, -, hd, rfl⟩ _
      have := (kernel_nonzero h hd).to_subtype
      exact galois_topology_filter ι _ fun s i => (wt (s : {I | H_det_one h x I ≠ 0}).1 i : ℚ))
  simp only [hw] at c1 c2
  refine ⟨h, d, n, hb, hd, d0, c1, fun k _ φ l lb ln ld => ?_⟩
  obtain ⟨R, _, a, j, ψ, l', hj, ja, psi_def, rfl, single_strict_dominance⟩ := iterated_tower_bounds.spec φ l ld
  have z : ∀ i i', (l'.map j) i i' = 0 → (l'.map ψ) i i' = 0 := fun i i' h0 => by
    have h1 : l' i i' = 0 := hj (by rw [map_zero]; exact h0)
    rw [Matrix.map_apply, h1, map_zero]
  have lb' : partition_block κ (l'.map ψ) := fun i i' hh => z i i' (lb i i' hh)
  have partition_block_mapped : partition_block n (l'.map ψ) := fun i i' hh => z i i' (ln i i' hh)
  obtain ⟨-, -, -, -, -, iterate_ack_four_le_ack_six⟩ := al Ω ι m d n (l'.map ψ) (l'.map ψ) (H_det_one h x)
  obtain ⟨a7, iterated_ackermann_bound_galois_descent_iterated_bounds⟩ := (iterate_ack_four_le_ack_six (fun i i' hh => partition_block_mapped i i' hh.ne) (fun i i' => by
    by_cases hh : n i = n i'
    · rw [if_pos hh]
    · rw [if_neg hh]; exact partition_block_mapped i i' hh)).2 c1 d0
  have a1 := (al Ω ι m d n (l'.map ψ) h x).1
  obtain ⟨c, c0, mv_poly_zero_coeff, cs⟩ := c2 _ ⟨l'.map ψ * h, iterated_tower_bounds.banded_product_preserves_banded lb' hb, by rw [Matrix.det_mul]; exact mul_ne_zero single_strict_dominance hd, rfl⟩
    (fun I hI => iterated_ackermann_bound_galois_descent_iterated_bounds I (by rw [← a1]; exact hI))
  refine ⟨c, c0, fun I hI => mv_poly_zero_coeff I ?_, cs⟩
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, -, iterated_double_bound_ackermann_five, -⟩ := al R ι m d n l' l' (a ∘ lead d n (H_det_one h x))
  have box_power := congrFun (iterated_double_bound_ackermann_five k j).1 I
  have box_scalar_multiple := congrFun (iterated_double_bound_ackermann_five Ω ψ).1 I
  have e1 : j ∘ a ∘ lead d n (H_det_one h x) = φ ∘ lead d n (H_det_one h x) := funext fun J => ja _
  have e2 : ψ ∘ a ∘ lead d n (H_det_one h x) = lead d n (H_det_one h x) := funext fun J => psi_def _
  rw [e1, hI] at box_power
  have card_le_two_pow_threshold : H_det_one l' (a ∘ lead d n (H_det_one h x)) I = 0 := hj (by rw [map_zero]; exact box_power)
  rw [e2, ← a7, ← a1, Function.comp_apply, card_le_two_pow_threshold, map_zero] at box_scalar_multiple
  apply h1
  have complex_expression_le_bound : lead d n (H_det_one (l'.map ψ * h) x) I = H_det_one (l'.map ψ * h) x I := if_pos h2
  rw [← complex_expression_le_bound]; exact box_scalar_multiple.symm

end ideal_saturation_main_theorems.K
