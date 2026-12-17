import Mathlib
import Proofs.cyclotomic_quotient_cardinality
import Proofs.neille_polynomial_endomorphism

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

open invariant_function_structure.artin_l_frobenius.shift_operator_exact_sequences

private theorem endo_pow_preserves_add_subgroup {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (option_option_family_morphism : ℕ → AddSubgroup X) (h_threshold_3 : ∀ r x, x ∈ option_option_family_morphism r → σ x ∈ option_option_family_morphism r) (r i : ℕ) (y : X)
    (hy : y ∈ option_option_family_morphism r) : (σ ^ i) y ∈ option_option_family_morphism r := by
  induction i generalizing y with
  | zero => rw [pow_zero]; exact hy
  | succ i ih => rw [pow_succ]; exact ih (σ y) (h_threshold_3 r y hy)

private theorem endo_pow_preserves_invariant_subgroup {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X) (n : ℕ)
    (option_option_family_morphism : ℕ → AddSubgroup X) (h_threshold_3 : ∀ r x, x ∈ option_option_family_morphism r → σ x ∈ option_option_family_morphism r) (r : ℕ) (y : X)
    (hy : y ∈ option_option_family_morphism r) : sum_of_iterated_endomorphism σ n y ∈ option_option_family_morphism r := by
  have e : sum_of_iterated_endomorphism σ n y = ∑ i ∈ Finset.range n, (σ ^ i) y := by
    unfold sum_of_iterated_endomorphism; exact AddMonoidHom.finsetSum_apply _ _ _
  rw [e]
  exact AddSubgroup.sum_mem _ (fun i _ => endo_pow_preserves_add_subgroup σ option_option_family_morphism h_threshold_3 r i y hy)

private theorem surjectivity_via_filtered_subgroups {X : Type*} [AddCommGroup X] (option_option_family_morphism : ℕ → AddSubgroup X)
    (T : AddMonoid.End X) (K : AddSubgroup X) (h_support_finite_4 : ∀ r y, y ∈ option_option_family_morphism r → T y ∈ option_option_family_morphism r) (hTK : ∀ y, T y ∈ K)
    (hsep : ∀ x, (∀ r, x ∈ option_option_family_morphism r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ option_option_family_morphism r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ option_option_family_morphism r)
    (step : ∀ r x, x ∈ option_option_family_morphism r → x ∈ K → ∃ y ∈ option_option_family_morphism r, x - T y ∈ option_option_family_morphism (r + 1))
    (htop : option_option_family_morphism 0 = ⊤) (x : X) (hx : x ∈ K) : ∃ s, T s = x := by
  classical
  let f : ℕ → X → X := fun r z =>
    if h : z ∈ option_option_family_morphism r ∧ z ∈ K then Classical.choose (step r z h.1 h.2) else 0
  let xs : ℕ → X := fun r => Nat.rec (motive := fun _ => X) x (fun r z => z - T (f r z)) r
  let Y_sum_component : ℕ → X := fun r => f r (xs r)
  have h_aeval_ne_zero_3 : xs 0 = x := rfl
  have xs_recurrence : ∀ r, xs (r + 1) = xs r - T (Y_sum_component r) := fun r => rfl
  have hf : ∀ r (h : xs r ∈ option_option_family_morphism r ∧ xs r ∈ K),
      Y_sum_component r = Classical.choose (step r (xs r) h.1 h.2) := fun r h => dif_pos h
  have hmem : ∀ r, xs r ∈ option_option_family_morphism r ∧ xs r ∈ K := by
    intro r
    induction r with
    | zero => exact ⟨by rw [htop]; exact AddSubgroup.mem_top _, hx⟩
    | succ r ih =>
      have hspec := Classical.choose_spec (step r (xs r) ih.1 ih.2)
      rw [xs_recurrence, hf r ih]
      exact ⟨hspec.2, K.sub_mem ih.2 (hTK _)⟩
  have hy : ∀ r, Y_sum_component r ∈ option_option_family_morphism r := by
    intro r
    rw [hf r (hmem r)]
    exact (Classical.choose_spec (step r (xs r) (hmem r).1 (hmem r).2)).1
  have hsum : ∀ r, xs r = x - T (∑ i ∈ Finset.range r, Y_sum_component i) := by
    intro r
    induction r with
    | zero => rw [h_aeval_ne_zero_3, Finset.sum_range_zero, map_zero, sub_zero]
    | succ r ih => rw [xs_recurrence, ih, Finset.sum_range_succ, map_add]; abel
  obtain ⟨s, hs⟩ := hcomp Y_sum_component hy
  refine ⟨s, ?_⟩
  have h0 : x - T s = 0 := by
    apply hsep
    intro r
    have e : x - T s = xs r - T (s - ∑ i ∈ Finset.range r, Y_sum_component i) := by
      rw [hsum r, map_sub]; abel
    rw [e]
    exact (option_option_family_morphism r).sub_mem (hmem r).1 (h_support_finite_4 r _ (hs r))
  exact (sub_eq_zero.mp h0).symm

theorem cohomology_triviality_under_abelian_filtration {X : Type*} [AddCommGroup X] (σ : AddMonoid.End X)
    (n : ℕ) (hσ : σ ^ n = 1) (option_option_family_morphism : ℕ → AddSubgroup X) (hanti : ∀ r, option_option_family_morphism (r + 1) ≤ option_option_family_morphism r)
    (htop : option_option_family_morphism 0 = ⊤) (h_threshold_3 : ∀ r x, x ∈ option_option_family_morphism r → σ x ∈ option_option_family_morphism r)
    (hsep : ∀ x, (∀ r, x ∈ option_option_family_morphism r) → x = 0)
    (hcomp : ∀ y : ℕ → X, (∀ r, y r ∈ option_option_family_morphism r) →
      ∃ s, ∀ r, s - ∑ i ∈ Finset.range r, y i ∈ option_option_family_morphism r)
    (g_at_base : ∀ r x, x ∈ option_option_family_morphism r → σ x - x ∈ option_option_family_morphism (r + 1) → ∃ y ∈ option_option_family_morphism r, x - sum_of_iterated_endomorphism σ n y ∈ option_option_family_morphism (r + 1))
    (g1 : ∀ r x, x ∈ option_option_family_morphism r → sum_of_iterated_endomorphism σ n x ∈ option_option_family_morphism (r + 1) →
      ∃ y ∈ option_option_family_morphism r, x - (y - σ y) ∈ option_option_family_morphism (r + 1)) :
    Nat.card (quotient_ker_one_minus_sigma_mod_range σ n) = 1 ∧ Nat.card (quotient_ker_sum_mod_range_one_minus_sigma σ n) = 1 := by
  have nf_exists : ∀ r y, y ∈ option_option_family_morphism r → sum_of_iterated_endomorphism σ n y ∈ option_option_family_morphism r := endo_pow_preserves_invariant_subgroup σ n option_option_family_morphism h_threshold_3
  constructor
  · have key : ∀ z : (1 - σ).ker, (z : X) ∈ (sum_of_iterated_endomorphism σ n).range := by
      intro z
      obtain ⟨s, hs⟩ := surjectivity_via_filtered_subgroups option_option_family_morphism (sum_of_iterated_endomorphism σ n) (1 - σ).ker nf_exists
        (fun y => neille_poly_range_in_ker_of_one_minus_sigma σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g_at_base r w hw (by
          have h1 : w - σ w = 0 := AddMonoidHom.mem_ker.mp hwK
          have h2 : σ w - w = 0 := by rw [← neg_sub, h1, neg_zero]
          rw [h2]; exact zero_mem _)) htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : quotient_ker_one_minus_sigma_mod_range σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : quotient_ker_one_minus_sigma_mod_range σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (quotient_ker_one_minus_sigma_mod_range σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : quotient_ker_one_minus_sigma_mod_range σ n)
  · have hDf : ∀ r y, y ∈ option_option_family_morphism r → (1 - σ) y ∈ option_option_family_morphism r := by
      intro r y hy
      show y - σ y ∈ option_option_family_morphism r
      exact (option_option_family_morphism r).sub_mem hy (h_threshold_3 r y hy)
    have key : ∀ z : (sum_of_iterated_endomorphism σ n).ker, (z : X) ∈ (1 - σ).range := by
      intro z
      obtain ⟨s, hs⟩ := surjectivity_via_filtered_subgroups option_option_family_morphism (1 - σ) (sum_of_iterated_endomorphism σ n).ker hDf
        (fun y => one_minus_sigma_range_in_neille_poly_kernel σ n hσ (AddMonoidHom.mem_range.mpr ⟨y, rfl⟩)) hsep hcomp
        (fun r w hw hwK => g1 r w hw (by
          have h1 : sum_of_iterated_endomorphism σ n w = 0 := AddMonoidHom.mem_ker.mp hwK
          rw [h1]; exact zero_mem _))
        htop z z.2
      exact AddMonoidHom.mem_range.mpr ⟨s, hs⟩
    have hz : ∀ q : quotient_ker_sum_mod_range_one_minus_sigma σ n, q = 0 := by
      intro q
      refine QuotientAddGroup.induction_on (C := fun q => q = (0 : quotient_ker_sum_mod_range_one_minus_sigma σ n)) q ?_
      intro z
      exact (QuotientAddGroup.eq_zero_iff z).mpr (AddSubgroup.mem_addSubgroupOf.mpr (key z))
    have : Subsingleton (quotient_ker_sum_mod_range_one_minus_sigma σ n) := ⟨fun a b => (hz a).trans (hz b).symm⟩
    exact Nat.card_of_subsingleton (0 : quotient_ker_sum_mod_range_one_minus_sigma σ n)

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
