import Proofs.valuation_ball_index

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace place_valuation_row_bound

variable {F ι : Type} [Field F] {n : ℕ}

theorem finite_place_sum_bound_place_valuation_row_bound [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem matrix_vec_mul_row_expansion (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end place_valuation_row_bound

open place_valuation_row_bound in
theorem alias_matrix_row_expansion : place_valuation_row_bound := by
  intro hInj h_param_19 F ι _ _ _ _ n M Φ w hM det_bound_divisibility hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit det_bound_divisibility))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := h_param_19 F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [bounded_set_for_places, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v ratio_le_sum_cross l
    rw [ratio_le_sum_cross]
    obtain ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hrows l
    rw [matrix_vec_mul_row_expansion _ τ l c nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a]
    exact finite_place_sum_bound_place_valuation_row_bound w c _ hc h1

end bounded_height_framework_2.witt_vector_valuation_filtration
