module
public import Proofs.witt_kahler_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {ι : Type} [DecidableEq ι]

private theorem matrix_det_nonzero_for_linear_independent (P : derivation_extension_data D ι) : ∀ (n : ℕ) (e : Fin n ↪ ι) (f : Fin n → K),
    LinearIndependent k f → (Matrix.of fun j b => P.x (e j) (f b)).det ≠ 0
  | 0, e, f, _ => by simp
  | n + 1, e, f, hf => by
    set S := adjoin k (⋃ j ∈ ({e 0}ᶜ : Set ι), Set.range (P.x j))
    have mem : ∀ (r : Fin n) (y : K), P.x (e r.succ) y ∈ S := fun r y =>
      subset_adjoin k _ (Set.mem_iUnion₂.mpr ⟨e r.succ,
        Set.mem_compl_singleton_iff.mpr (e.injective.ne (Fin.succ_ne_zero r)), y, rfl⟩)
    let N : Fin (n + 1) → Matrix (Fin n) (Fin n) S := fun b =>
      Matrix.of fun r c => ⟨P.x (e r.succ) (f (b.succAbove c)), mem r _⟩
    have hN : ∀ b, ((N b).det : P.L) =
        (Matrix.of fun r c => P.x (e r.succ) (f (b.succAbove c))).det := by
      intro b
      rw [show ((N b).det : P.L) = algebraMap S P.L (N b).det from rfl, RingHom.map_det]
      rfl
    have det_nonzero : ∀ b, (N b).det ≠ 0 := by
      intro b h
      have h' := congrArg (fun z : S => (z : P.L)) h
      simp only [hN, ZeroMemClass.coe_zero] at h'
      exact matrix_det_nonzero_for_linear_independent P n ((Fin.succEmb n).trans e) (f ∘ b.succAbove)
        (hf.comp _ Fin.succAbove_right_injective) h'
    have hind := Fintype.linearIndependent_iff.mp (P.independent (e 0) (n + 1) f hf)
    intro det_bound_divisibility
    rw [Matrix.det_succ_row _ 0] at det_bound_divisibility
    have key := hind (fun b => (-1) ^ (b : ℕ) * (N b).det) ?_ 0
    · simp [det_nonzero 0] at key
    · rw [← det_bound_divisibility]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Algebra.smul_def]
      simp only [Function.comp_apply, map_mul, map_pow, map_neg, map_one]
      rw [show algebraMap S P.L (N b).det = ((N b).det : P.L) from rfl, hN]
      have hsub : (Matrix.of fun j b => P.x (e j) (f b)).submatrix (Fin.succAbove 0) b.succAbove =
          Matrix.of fun r c => P.x (e r.succ) (f (b.succAbove c)) := by
        ext r c
        simp
      simp only [Matrix.of_apply, Fin.val_zero, zero_add, hsub]
      ring

theorem prolongation_matrix_nonsingular_instance : prolongation_matrix_nonsingular := by
  intro k K _ _ _ D ι A _ _ _ P e f hf
  let σ := Fintype.equivFin A
  rw [← Matrix.det_submatrix_equiv_self σ.symm]
  exact matrix_det_nonzero_for_linear_independent P (Fintype.card A) (σ.symm.toEmbedding.trans e) (f ∘ σ.symm)
    (hf.comp _ σ.symm.injective)

end valuation_height_bounds_4.heights_valuations_kahler
