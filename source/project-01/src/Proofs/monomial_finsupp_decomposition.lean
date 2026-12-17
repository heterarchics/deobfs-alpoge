module

public import Proofs.bounded_degree_witness

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open MvPolynomial
open Fintype (card)

namespace monomial_family_construction

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def fin_to_finsupp_degree_vector (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem sym2_eval (m : ν → Fin (n + 1)) (i : ν) : fin_to_finsupp_degree_vector m i = m i := rfl

theorem fin_to_finsupp_injective_monomial_family_construction : Function.Injective (fin_to_finsupp_degree_vector (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [sym2_eval] using DFunLike.congr_fun h i)

theorem sum_of_finsupp_from_fin_map_eq_total (m : ν → Fin (n + 1)) : ((fin_to_finsupp_degree_vector m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem exists_fin_map_from_finsupp_with_bounded_sum (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ fin_to_finsupp_degree_vector m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem expand_monomial_decomposition : polynomial_family_construction u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (fin_to_finsupp_degree_vector m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem coeff_of_valid_monomial (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (polynomial_family_construction u b I l k).coeff (fin_to_finsupp_degree_vector m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [expand_monomial_decomposition, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ kernel_nonzero
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (kernel_nonzero (fin_to_finsupp_injective_monomial_family_construction h)).elim
  · intro hm'
    simp [hm] at hm'

theorem coeff_zero_for_invalid_monomial (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → fin_to_finsupp_degree_vector m ≠ α) :
    (polynomial_family_construction u b I l k).coeff α = 0 := by
  rw [expand_monomial_decomposition, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem total_degree_bound_monomial_family_construction : (polynomial_family_construction u b I l k).totalDegree ≤ n := by
  rw [expand_monomial_decomposition]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_of_finsupp_from_fin_map_eq_total m).le.trans (Finset.mem_filter.1 hm).2)

theorem coeff_in_range_or_zero (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (polynomial_family_construction u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ fin_to_finsupp_degree_vector m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_of_valid_monomial u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeff_zero_for_invalid_monomial u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def computable_encode_computable_function_closure_5 (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_total_degree_bound_6 : S) : variable_index_type_bounded_solvability_iteration γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (fin_to_finsupp_degree_vector m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => h_total_degree_bound_6

theorem expand_recovers_original_polynomials (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (h_total_degree_bound_6 : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    polynomial_family_construction (computable_encode_computable_function_closure_5 (γ := γ) z q t₀ h_total_degree_bound_6) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ fin_to_finsupp_degree_vector m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_of_valid_monomial _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeff_zero_for_invalid_monomial _ b I l k α h]
    by_contra kernel_nonzero
    obtain ⟨m, hm, he⟩ := exists_fin_map_from_finsupp_with_bounded_sum α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm kernel_nonzero))).trans (hq b I l k))
    exact h m hm he

end Encode

end monomial_family_construction

theorem solution_decomposition_result : solution_decomposition := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨monomial_family_construction.total_degree_bound_monomial_family_construction u b I l k, monomial_family_construction.coeff_in_range_or_zero u b I l k⟩,
    fun z q t₀ h_total_degree_bound_6 hq => ⟨monomial_family_construction.computable_encode_computable_function_closure_5 z q t₀ h_total_degree_bound_6, rfl, monomial_family_construction.expand_recovers_original_polynomials z q t₀ h_total_degree_bound_6 hq, rfl, rfl⟩⟩

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
