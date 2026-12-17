import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace galois_divisor_group

open NumberField NumberField.InfinitePlace shift_operator_exact_sequences

private theorem product_quotient_additive_equiv {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (α β : ∀ i, A i →+ A i) (α' β' : (∀ i, A i) →+ (∀ i, A i))
    (hα : ∀ f i, α' f i = α i (f i)) (hβ : ∀ f i, β' f i = β i (f i)) :
    Nonempty ((α'.ker ⧸ β'.range.addSubgroupOf α'.ker) ≃+
      ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker)) := by
  classical
  let r : ∀ i, α'.ker →+ (α i).ker := fun i =>
    AddMonoidHom.mk' (fun x => ⟨x.1 i, by
      rw [AddMonoidHom.mem_ker, ← hα]; exact congrFun (AddMonoidHom.mem_ker.mp x.2) i⟩)
      (fun x y => rfl)
  let φ : α'.ker →+ ∀ i, ((α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) :=
    AddMonoidHom.pi (fun i => (QuotientAddGroup.mk' _).comp (r i))
  have hsurj : Function.Surjective φ := by
    intro q
    choose y hy using fun i => QuotientAddGroup.mk_surjective (q i)
    refine ⟨⟨fun i => (y i).1, ?_⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker]
      funext i
      rw [hα]
      exact AddMonoidHom.mem_ker.mp (y i).2
    · funext i
      exact hy i
  have existence_of_differentiable_determinant_function : φ.ker = β'.range.addSubgroupOf α'.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    constructor
    · intro h
      have hx : ∀ i, ∃ g, β i g = x.1 i := by
        intro i
        have h1 := congrFun h i
        change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
          at h1
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
          AddMonoidHom.mem_range] at h1
        exact h1
      choose g hg using hx
      exact ⟨g, funext fun i => by rw [hβ, hg]⟩
    · rintro ⟨g, hg⟩
      funext i
      change (QuotientAddGroup.mk (r i x) : (α i).ker ⧸ (β i).range.addSubgroupOf (α i).ker) = 0
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
      exact ⟨g i, by rw [← hβ, hg]; rfl⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq existence_of_differentiable_determinant_function.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)⟩

theorem product_endomorphism_nilpotency {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    (σ : ∀ i, AddMonoid.End (A i)) (τ : AddMonoid.End (∀ i, A i)) (hτ : ∀ f i, τ f i = σ i (f i))
    (n : ℕ) (hfin : ∀ i, finite_kernel_image_at_n (σ i) n) : finite_kernel_image_at_n τ n ∧ rational_cardinality_ratio τ n = ∏ i, rational_cardinality_ratio (σ i) n := by
  classical
  have house_pow_le_pow_house : ∀ (k : ℕ) (f : ∀ i, A i) (i : ι), (τ ^ k) f i = (σ i ^ k) (f i) := by
    intro k
    induction k with
    | zero => intro f i; rfl
    | succ k ih =>
      intro f i
      rw [pow_succ, pow_succ]
      show (τ ^ k) (τ f) i = (σ i ^ k) (σ i (f i))
      rw [ih, hτ]
  have hsum : ∀ (m : ℕ) (f : ∀ i, A i) (i : ι),
      (∑ k ∈ Finset.range m, τ ^ k) f i = (∑ k ∈ Finset.range m, σ i ^ k) (f i) := by
    intro m
    induction m with
    | zero => intro f i; rfl
    | succ m ih =>
      intro f i
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (∑ k ∈ Finset.range m, τ ^ k) f i + (τ ^ m) f i =
        (∑ k ∈ Finset.range m, σ i ^ k) (f i) + (σ i ^ m) (f i)
      rw [ih, house_pow_le_pow_house]
  have hnorm : ∀ (f : ∀ i, A i) (i : ι), sum_of_iterated_endomorphism τ n f i = sum_of_iterated_endomorphism (σ i) n (f i) :=
    hsum n
  have hsub : ∀ (f : ∀ i, A i) (i : ι), (1 - τ) f i = (1 - σ i) (f i) := by
    intro f i
    change f i - τ f i = f i - σ i (f i)
    rw [hτ]
  obtain ⟨e0⟩ := product_quotient_additive_equiv (fun i => (1 - σ i : AddMonoid.End (A i)))
    (fun i => sum_of_iterated_endomorphism (σ i) n) (1 - τ : AddMonoid.End (∀ i, A i)) (sum_of_iterated_endomorphism τ n) hsub hnorm
  obtain ⟨e1⟩ := product_quotient_additive_equiv (fun i => sum_of_iterated_endomorphism (σ i) n)
    (fun i => (1 - σ i : AddMonoid.End (A i))) (sum_of_iterated_endomorphism τ n) (1 - τ : AddMonoid.End (∀ i, A i))
    hnorm hsub
  have h_nsmul_succ : quotient_ker_one_minus_sigma_mod_range τ n ≃+ ∀ i, quotient_ker_one_minus_sigma_mod_range (σ i) n := e0
  have h_finrank_sum_eq : quotient_ker_sum_mod_range_one_minus_sigma τ n ≃+ ∀ i, quotient_ker_sum_mod_range_one_minus_sigma (σ i) n := e1
  have : ∀ i, Finite (quotient_ker_one_minus_sigma_mod_range (σ i) n) := fun i => (hfin i).1
  have : ∀ i, Finite (quotient_ker_sum_mod_range_one_minus_sigma (σ i) n) := fun i => (hfin i).2
  refine ⟨⟨Finite.of_equiv _ h_nsmul_succ.symm.toEquiv, Finite.of_equiv _ h_finrank_sum_eq.symm.toEquiv⟩, ?_⟩
  unfold rational_cardinality_ratio
  rw [Nat.card_congr h_nsmul_succ.toEquiv, Nat.card_congr h_finrank_sum_eq.toEquiv, Nat.card_pi, Nat.card_pi]
  push_cast
  rw [Finset.prod_div_distrib]

end galois_divisor_group

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
