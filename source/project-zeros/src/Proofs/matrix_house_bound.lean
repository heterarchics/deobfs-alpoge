module

public import Proofs.sieve_cone_construction

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.matrix_house_bound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def matrix_from_fin3 (v : Fin 3) : Matrix (Fin 2) (Fin 2) (𝓞 L) :=
  !![((1 : ℤ) : 𝓞 L), ((-((v.val + 1 : ℕ) : ℤ) : ℤ) : 𝓞 L); ((0 : ℤ) : 𝓞 L), ((1 : ℤ) : 𝓞 L)]

theorem shear_matrix_det_one (v : Fin 3) : (matrix_from_fin3 (L := L) v).det = 1 := by
  simp [matrix_from_fin3, Matrix.det_fin_two_of]

theorem int_coeq_injective {m m' : ℤ} (hmm : ((m : 𝓞 L)) = ((m' : 𝓞 L))) : m = m' := by
  have h2 := congrArg (fun x : 𝓞 L => (x : L)) hmm
  simp only [map_intCast] at h2
  exact_mod_cast h2

theorem matrix_entries_pairwise_independent : Pairwise fun v v' : Fin 3 =>
    matrix_from_fin3 (L := L) v 0 0 * matrix_from_fin3 v' 0 1 - matrix_from_fin3 v 0 1 * matrix_from_fin3 v' 0 0 ≠ 0 := by
  intro v v' hvv' heq
  apply hvv'
  have h1 : (((v.val : ℤ) - v'.val : ℤ) : 𝓞 L) = ((0 : ℤ) : 𝓞 L) := by
    simp only [matrix_from_fin3] at heq
    simp at heq
    push_cast
    linear_combination heq
  have h2 := int_coeq_injective h1
  exact Fin.ext (by omega)

theorem matrix_entries_bounded_integer (v : Fin 3) (i j : Fin 2) : ∃ m : ℤ, |m| ≤ 3 ∧ matrix_from_fin3 (L := L) v i j = (m : 𝓞 L) := by
  have boolean_component_weight := v.isLt
  fin_cases i <;> fin_cases j
  · exact ⟨1, by norm_num, by simp [matrix_from_fin3]⟩
  · exact ⟨-((v.val + 1 : ℕ) : ℤ), abs_le.2 ⟨by omega, by omega⟩, by simp [matrix_from_fin3]⟩
  · exact ⟨0, by norm_num, by simp [matrix_from_fin3]⟩
  · exact ⟨1, by norm_num, by simp [matrix_from_fin3]⟩

theorem matrix_entry_house_bound_matrix_house_bound (v : Fin 3) (i j : Fin 2) :
    NumberField.house (((matrix_from_fin3 (L := L) v i j : 𝓞 L)) : L) ≤ ((3 : ℕ) : ℝ) := by
  obtain ⟨m, hm, he⟩ := matrix_entries_bounded_integer (L := L) v i j
  have e1 : (((m : 𝓞 L)) : L) = (m : L) := by simp
  rw [he, e1, NumberField.house_intCast]
  have h3 : ((|m| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hm
  push_cast at h3 ⊢
  linarith

theorem linear_combination_nonzero_matrix_house_bound {x : 𝓞 L} (hx : ∀ v : ℤ, 1 ≤ v → v ≤ 3 → x ≠ (v : 𝓞 L)) (v : Fin 3) :
    matrix_from_fin3 v 0 0 * x + matrix_from_fin3 v 0 1 ≠ 0 := by
  intro heq
  have boolean_component_weight := v.isLt
  apply hx ((v.val + 1 : ℕ) : ℤ) (by omega) (by omega)
  simp only [matrix_from_fin3] at heq
  simp at heq
  push_cast at heq ⊢
  linear_combination heq

theorem house_uniform_bound_exists (ϖ : 𝓞 L) :
    ∃ lattice_reindexing_linear_maps : ℕ, ∀ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L) ≤ lattice_reindexing_linear_maps := by
  refine ⟨⌈∑ τ : L ≃ₐ[ℚ] L, NumberField.house (((τ • ϖ : 𝓞 L)) : L)⌉₊, fun τ => ?_⟩
  refine le_trans ?_ (Nat.le_ceil _)
  exact Finset.single_le_sum (f := fun τ : L ≃ₐ[ℚ] L => NumberField.house (((τ • ϖ : 𝓞 L)) : L))
    (fun τ _ => NumberField.house_nonneg _) (Finset.mem_univ τ)

theorem fin_to_rat_injective {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp : 3 < p) :
    Function.Injective fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : K) : OnePoint K) := by
  intro v v' h_mul_self_sqrt
  have h1 : (((v.val + 1 : ℕ) : ℤ) : K) = (((v'.val + 1 : ℕ) : ℤ) : K) :=
    OnePoint.coe_injective h_mul_self_sqrt
  simp only [Int.cast_natCast] at h1
  have h2 := (CharP.natCast_eq_natCast K p).1 h1
  have boolean_component_weight := v.isLt
  have hv' := v'.isLt
  have h3 : v.val + 1 = v'.val + 1 := by
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact Fin.ext (by omega)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.matrix_house_bound
