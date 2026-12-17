import Mathlib
import Proofs.adic_unit_subgroups
import Proofs.galois_tensor_action

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

private lemma adic_tensor_simplify (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : v.adicCompletion K) (m : M) :
    c ⊗ₜ[K] m = c • ((1 : v.adicCompletion K) ⊗ₜ[K] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma valuation_antitone_galois_adic_cohomology (i j : ℤ) (h : i ≤ j) : to_with_zero_multiplicative_neg j ≤ to_with_zero_multiplicative_neg i := by
  unfold to_with_zero_multiplicative_neg
  exact WithZero.coe_le_coe.2 (Multiplicative.ofAdd_le.2 (neg_le_neg h))

private lemma valuation_multiplicative_galois_adic_cohomology (i j : ℤ) : to_with_zero_multiplicative_neg (i + j) = to_with_zero_multiplicative_neg i * to_with_zero_multiplicative_neg j := by
  unfold to_with_zero_multiplicative_neg
  rw [← WithZero.coe_mul, ← ofAdd_add, neg_add]

private lemma valuation_unbounded_implies_zero (a : WithZero (Multiplicative ℤ)) (h : ∀ j : ℤ, a ≤ to_with_zero_multiplicative_neg j) :
    a = 0 := by
  by_contra ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  have hb := h (-(Multiplicative.toAdd b) + 1)
  unfold to_with_zero_multiplicative_neg at hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_ofAdd] at hb
  omega

theorem adic_tensor_basis_and_valuation_characterization (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α) :
    ∃ B : Module.Basis Gal(M/K) (v.adicCompletion K) (v.adicCompletion K ⊗[K] M),
      (∀ τ, B τ = 1 ⊗ₜ[K] τ α) ∧ ∀ (j : ℤ) (x : (v.adicCompletion K ⊗[K] M)),
        x ∈ energy_vector K M v α j ↔ ∀ τ, Valued.v (B.repr x τ) ≤ to_with_zero_multiplicative_neg j := by
  classical
  have hcard : Fintype.card Gal(M/K) = Module.finrank K M := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank K M
  let b := basisOfLinearIndependentOfCardEqFinrank hα hcard
  let B := Algebra.TensorProduct.basis (v.adicCompletion K) b
  have hB : ∀ τ, B τ = 1 ⊗ₜ[K] τ α := fun τ => by
    simp [B, b, Algebra.TensorProduct.basis_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨B, hB, fun j x => ?_⟩
  have h_divisibility_7 : ∀ (c : v.adicCompletion K) τ, B.repr (c ⊗ₜ[K] τ α) = Finsupp.single τ c := by
    intro c τ
    rw [adic_tensor_simplify K M v, ← hB, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, τ, hc, rfl⟩ := hy
      intro σ
      rw [h_divisibility_7, Finsupp.single_apply]
      split_ifs
      · exact hc
      · simp
    | zero => intro σ; simp
    | add y z _ _ hy hz =>
      intro σ
      rw [map_add, Finsupp.add_apply]
      exact (Valuation.map_add _ _ _).trans (max_le (hy σ) (hz σ))
    | neg y _ hy =>
      intro σ
      rw [map_neg, Finsupp.neg_apply, Valuation.map_neg]
      exact hy σ
  · intro hx
    rw [← B.sum_repr x]
    refine AddSubgroup.sum_mem _ fun τ _ => ?_
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, τ, hx τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem filtration_galois_invariance (α : M) (σ : Gal(M/K)) (j : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ energy_vector K M v α j) : multiplicative_action_instance K M (v.adicCompletion K) σ x ∈ energy_vector K M v α j := by
  unfold energy_vector at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨c, τ, hc, rfl⟩ := hy
    rw [tensor_action_on_pure_tensor]
    exact AddSubgroup.subset_closure ⟨c, σ * τ, hc, by rw [AlgEquiv.mul_apply]⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

theorem filtration_monotone_decreasing (α : M) {i j : ℤ} (h : i ≤ j) : energy_vector K M v α j ≤ energy_vector K M v α i := by
  unfold energy_vector
  refine AddSubgroup.closure_mono ?_
  rintro y ⟨c, τ, hc, rfl⟩
  exact ⟨c, τ, hc.trans (valuation_antitone_galois_adic_cohomology i j h), rfl⟩

theorem filtration_scalar_multiplication_bound (α : M) (i j : ℤ) (c : v.adicCompletion K) (hc : Valued.v c ≤ to_with_zero_multiplicative_neg i)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ energy_vector K M v α j) : c • x ∈ energy_vector K M v α (i + j) := by
  unfold energy_vector at hx ⊢
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, τ, hd, rfl⟩ := hy
    refine AddSubgroup.subset_closure ⟨c * d, τ, ?_, ?_⟩
    · rw [Valuation.map_mul, valuation_multiplicative_galois_adic_cohomology]
      exact mul_le_mul' hc hd
    · rw [TensorProduct.smul_tmul', smul_eq_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [smul_neg]; exact neg_mem hy

theorem filtration_separates_points (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (x : (v.adicCompletion K ⊗[K] M)) (hx : ∀ j, x ∈ energy_vector K M v α j) : x = 0 := by
  obtain ⟨B, -, hB⟩ := adic_tensor_basis_and_valuation_characterization (v := v) α hα
  have h : ∀ τ, B.repr x τ = 0 := fun τ =>
    (Valuation.zero_iff _).1 (valuation_unbounded_implies_zero _ fun j => (hB j x).1 (hx j) τ)
  rw [← B.sum_repr x]
  simp [h]

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
