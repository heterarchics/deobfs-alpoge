module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open NumberField V_structure

variable {k : Type} [Field k] [NumberField k]

private theorem ratio_equals_coordinate (V : V_structure k) (θ : 𝓞 k) (hθ : θ ≠ 0)
    (i j : Fin (2 * V.M + 1 + 1)) (a b : Fin (V.M + 1)) (ha : (i : ℕ) / 2 = a)
    (hb : (j : ℕ) / 2 = b) :
    V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j =
      algebraMap k V.K ((θ : k) ^ ((i : ℕ) % 2) / (θ : k) ^ ((j : ℕ) % 2)) *
        (V.coord a / V.coord b) := by
  have h_mul_le_pow : (θ : k) ≠ 0 := by exact_mod_cast hθ
  have hc : algebraMap k V.K (θ : k) ≠ 0 := (map_ne_zero _).2 h_mul_le_pow
  have ha' : (⟨(i : ℕ) / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = a := Fin.ext ha
  have hb' : (⟨(j : ℕ) / 2, by have := j.isLt; omega⟩ : Fin (V.M + 1)) = b := Fin.ext hb
  have h0 := V.elem_map_nonzero 0
  have ha0 := V.elem_map_nonzero a
  have corollary_Q := V.elem_map_nonzero b
  simp only [normalized_coordinate_vector, interleave_theta_powers, ha', hb', map_div₀, map_pow]
  field_simp

private theorem adjoin_inverse_eq_top_kahler_differential_scheme_theory {α : k} (h : IntermediateField.adjoin ℚ {α} = ⊤) :
    IntermediateField.adjoin ℚ {α⁻¹} = ⊤ := by
  refine eq_top_iff.2 (h ▸ ?_)
  rw [IntermediateField.adjoin_simple_le_iff]
  simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self ℚ α⁻¹)

private theorem subalgebra_is_full (V : V_structure k)
    {R : Subalgebra ℚ V.K} {α : k} (h : IntermediateField.adjoin ℚ {α} = ⊤)
    (hα : algebraMap k V.K α ∈ R) (r : k) : algebraMap k V.K r ∈ R := by
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have h2 : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, h,
      IntermediateField.top_toSubalgebra]
  have hr : r ∈ Algebra.adjoin ℚ {α} := h2 ▸ Algebra.mem_top
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hα
  | algebraMap q =>
    rw [eq_ratCast (algebraMap ℚ k), map_ratCast, ← eq_ratCast (algebraMap ℚ V.K)]
    exact R.algebraMap_mem q
  | add x y _ _ hx hy => simpa using R.add_mem hx hy
  | mul x y _ _ hx hy => simpa using R.mul_mem hx hy

theorem main_result_86 : coord_ratio_adjoin_condition := by
  intro k _ _ V θ hθ hgen j
  have h_mul_le_pow : (θ : k) ≠ 0 := by exact_mod_cast hθ
  have hj := j.isLt
  set b : Fin (V.M + 1) := ⟨j / 2, by omega⟩ with b_def_3
  apply Set.Subset.antisymm
  · intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have hi := i.isLt
      change V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j ∈ _
      rw [ratio_equals_coordinate V θ hθ i j ⟨i / 2, by omega⟩ b rfl rfl]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Algebra.subset_adjoin ⟨_, rfl⟩)
    | algebraMap q =>
      rw [eq_ratCast (algebraMap ℚ V.K), ← map_ratCast (algebraMap k V.K)]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  · set R := Algebra.adjoin ℚ (Set.range fun i => V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j)
    have hmem : ∀ i, V.normalized_coordinate_vector θ i / V.normalized_coordinate_vector θ j ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    have hconst : ∀ r : k, algebraMap k V.K r ∈ R := by
      have h0 := hmem ⟨2 * (j / 2) + (1 - j % 2), by omega⟩
      rw [ratio_equals_coordinate V θ hθ _ j b b (by simp [b_def_3]; omega) rfl,
        div_self (V.elem_map_nonzero b), mul_one] at h0
      have exp_nilpotent_intertiner : (2 * ((j : ℕ) / 2) + (1 - (j : ℕ) % 2)) % 2 = 1 - (j : ℕ) % 2 := by omega
      simp only [exp_nilpotent_intertiner] at h0
      rcases Nat.mod_two_eq_zero_or_one j with he | he
      · simp only [he, Nat.sub_zero, pow_one, pow_zero, div_one] at h0
        exact subalgebra_is_full V hgen h0
      · simp only [he, Nat.sub_self, pow_one, pow_zero, one_div] at h0
        exact subalgebra_is_full V (adjoin_inverse_eq_top_kahler_differential_scheme_theory hgen) h0
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha := a.isLt
      have h0 := hmem ⟨2 * a + j % 2, by omega⟩
      have h1 : (2 * (a : ℕ) + (j : ℕ) % 2) % 2 = (j : ℕ) % 2 := by omega
      rw [ratio_equals_coordinate V θ hθ _ j a b (by simp; omega) rfl] at h0
      simpa only [h1, div_self (pow_ne_zero _ h_mul_le_pow), map_one, one_mul] using h0
    | algebraMap r => exact hconst r
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | mul x y _ _ hx hy => exact R.mul_mem hx hy

end bounded_height_framework.V.extended_scheme_height_properties
