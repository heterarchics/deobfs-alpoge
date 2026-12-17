import Mathlib
import Proofs.adic_filtration_galois

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private theorem valuation_mul_int (a b : ℤ) : to_with_zero_multiplicative_neg a * to_with_zero_multiplicative_neg b = to_with_zero_multiplicative_neg (a + b) := by
  unfold to_with_zero_multiplicative_neg
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private theorem exists_integer_bound (w : WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, w ≤ to_with_zero_multiplicative_neg (-(n : ℤ)) := by
  induction w using WithZero.recZeroCoe with
  | zero => exact ⟨0, zero_le⟩
  | coe x =>
    refine ⟨(Multiplicative.toAdd x).toNat, ?_⟩
    unfold to_with_zero_multiplicative_neg
    rw [WithZero.coe_le_coe, neg_neg]
    exact Multiplicative.toAdd_le.mp (by simp)

private theorem valuation_antitone_neg {a b : ℕ} (h : a ≤ b) :
    to_with_zero_multiplicative_neg (-(a : ℤ)) ≤ to_with_zero_multiplicative_neg (-(b : ℤ)) := by
  unfold to_with_zero_multiplicative_neg
  rw [WithZero.coe_le_coe, neg_neg, neg_neg]
  exact Multiplicative.toAdd_le.mp (by simpa using h)

private theorem valuation_finite_family_bounded {ι : Type} [Fintype ι] (f : ι → WithZero (Multiplicative ℤ)) :
    ∃ n : ℕ, ∀ i, f i ≤ to_with_zero_multiplicative_neg (-(n : ℤ)) := by
  choose g hg using fun i => exists_integer_bound (f i)
  exact ⟨Finset.univ.sup g, fun i =>
    (hg i).trans (valuation_antitone_neg (Finset.le_sup (Finset.mem_univ i)))⟩

omit [IsGalois K M] in
private theorem tensor_element_in_lattice (α : M) (b : Module.Basis Gal(M/K) K M)
    (hb : ∀ σ, b σ = σ α) (m : M) (e k : ℤ)
    (hm : ∀ σ, Valued.v (algebraMap K (v.adicCompletion K) (b.repr m σ)) ≤ to_with_zero_multiplicative_neg e)
    (x : v.adicCompletion K) (hx : Valued.v x ≤ to_with_zero_multiplicative_neg k) :
    x ⊗ₜ[K] m ∈ energy_vector K M v α (e + k) := by
  rw [← b.sum_repr m, TensorProduct.tmul_sum]
  refine AddSubgroup.sum_mem _ fun σ _ => ?_
  rw [← TensorProduct.smul_tmul, hb σ]
  refine AddSubgroup.subset_closure ⟨b.repr m σ • x, σ, ?_, rfl⟩
  rw [Algebra.smul_def, map_mul, ← valuation_mul_int]
  exact mul_le_mul' (hm σ) hx

theorem lattice_ring_structure_exists (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (hint : IsIntegral ℤ α) :
    ∃ c : ℕ, (1 : (v.adicCompletion K ⊗[K] M)) ∈ energy_vector K M v α (-(c : ℤ)) ∧
      ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ energy_vector K M v α i → y ∈ energy_vector K M v α j →
        x * y ∈ energy_vector K M v α (i + j - c) := by
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  have hb : ∀ σ, b σ = σ α := fun σ => by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  obtain ⟨c₁, hc₁⟩ := valuation_finite_family_bounded
    (fun σ : Gal(M/K) => Valued.v (algebraMap K (v.adicCompletion K) (b.repr 1 σ)))
  obtain ⟨c₂, hc₂⟩ := valuation_finite_family_bounded
    (fun p : Gal(M/K) × Gal(M/K) × Gal(M/K) =>
      Valued.v (algebraMap K (v.adicCompletion K) (b.repr (p.1 α * p.2.1 α) p.2.2)))
  refine ⟨max c₁ c₂, ?_, ?_⟩
  · rw [Algebra.TensorProduct.one_def]
    have h := tensor_element_in_lattice (v := v) α b hb 1 (-(max c₁ c₂ : ℕ) : ℤ) 0
      (fun σ => (hc₁ σ).trans (valuation_antitone_neg (le_max_left _ _))) 1
      (by simp [to_with_zero_multiplicative_neg])
    simpa using h
  · intro i j x y hx hy
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, τ, ha, rfl⟩ := hx
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨a', ρ, ha', rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        have h := tensor_element_in_lattice (v := v) α b hb (τ α * ρ α) (-(max c₁ c₂ : ℕ) : ℤ) (i + j)
          (fun σ => (hc₂ (τ, ρ, σ)).trans (valuation_antitone_neg (le_max_right _ _))) (a * a')
          (by rw [map_mul, ← valuation_mul_int]; exact mul_le_mul' ha ha')
        have he : (-(max c₁ c₂ : ℕ) : ℤ) + (i + j) = i + j - (max c₁ c₂ : ℕ) := by ring
        rwa [he] at h
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | neg y _ hy => rw [mul_neg]; exact neg_mem hy
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
