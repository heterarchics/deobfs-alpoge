import Proofs.bounded_degree_implications
import Proofs.alg_hom_to_base_field
import Proofs.ideal_valuation_degree_bounds

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.delta_integrality_discriminant.Y
open MvPolynomial Filter
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open effective_complexity_bounds (bounded_degree_ideal_with_card_condition U ideal_generated_by_bounded_degree_elements_effective_complexity_bounds monomial_product_eval_multilinear_expansion_and_weighted_bounds)
open reduction_valuation_roth (witt_ideal)
open Fintype (card)

variable {ι K : Type} [Fintype ι] [Field K] [Algebra dual_algebraic_closure_Q K]
abbrev strong_transcendental_witness (ι : Type) := MvPolynomial ι dual_algebraic_closure_Q

def kernel_of_map_submodule (G : ℕ → ℕ) (c k : ℕ) : ℕ := (U 30 ∘ G)^[k] c

theorem iterate_succ_eq_U30 (G : ℕ → ℕ) (c k : ℕ) : kernel_of_map_submodule G c (k + 1) = U 30 (G (kernel_of_map_submodule G c k)) := Function.iterate_succ_apply' _ _ _

def divisibility_at_point (g : ℕ) (t : ι → K) : Set (strong_transcendental_witness ι) := {P | monomial_product_eval_multilinear_expansion_and_weighted_bounds g P ∧ aeval t P = 0}

theorem mem_ideal_of_degree_and_vanishing_iff {g : ℕ} {t : ι → K} {P : strong_transcendental_witness ι} : P ∈ divisibility_at_point g t ↔ monomial_product_eval_multilinear_expansion_and_weighted_bounds g P ∧ aeval t P = 0 := Iff.rfl

theorem mem_kernel_iff_aeval_eq_zero_covering_transfer_prime_ideals {t : ι → K} {P : strong_transcendental_witness ι} : P ∈ witt_ideal dual_algebraic_closure_Q t ↔ aeval t P = 0 := RingHom.mem_ker

theorem kernel_ideal_is_prime_covering_transfer_prime_ideals (t : ι → K) : (witt_ideal dual_algebraic_closure_Q t).IsPrime := RingHom.ker_isPrime _

theorem prime_ideal_height_bound_covering_transfer_prime_ideals (p : Ideal (strong_transcendental_witness ι)) [p.IsPrime] : p.height ≤ (card ι : ℕ∞) := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  first
  | exact_mod_cast h
  | exact WithBot.coe_le_coe.mp h

theorem exists_prime_ideal_in_range (h_effective_transcendence : effective_complexity_bounds.effective_transcendence_bounds) {G : ℕ → ℕ} (hG : ∀ n, n ≤ G n) {t : ι → K} {m : ℕ} (hm : card ι ≤ m) {I : Ideal (strong_transcendental_witness ι)}
    (hI : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds (G m) I) (ht : I ≤ witt_ideal dual_algebraic_closure_Q t) :
    ∃ q : Ideal (strong_transcendental_witness ι), q.IsPrime ∧ I ≤ q ∧ ideal_generated_by_bounded_degree_elements_effective_complexity_bounds (U 30 (G m)) q ∧ q ≤ witt_ideal dual_algebraic_closure_Q t := by
  haveI := kernel_ideal_is_prime_covering_transfer_prime_ideals t
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le ht
  have hc : card ι + card Empty ≤ G m := by rw [Fintype.card_empty, add_zero]; exact hm.trans (hG m)
  exact ⟨q, hq.1.1, hq.1.2, ((h_effective_transcendence K ι Empty (G m) hc).2.1 I hI q hq).mono (effective_complexity_bounds.U_monotone (by omega) le_rfl), hqt⟩

theorem implies_Y (h_effective_transcendence : effective_complexity_bounds.effective_transcendence_bounds) : transcendence_main_conjectures.Y.approximation_by_bounded_points := by
  intro K ι _ _ _ _ _ G measurable_g hG t
  have : Countable dual_algebraic_closure_Q := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ dual_algebraic_closure_Q).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have h_n_ne_zero : ∀ k, card ι ≤ kernel_of_map_submodule G (card ι) k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [iterate_succ_eq_U30]; exact ih.trans ((hG _).trans (effective_complexity_bounds.U_lower_bound _ _))
  have derivation_coefficient_uniqueness : ∀ k : ℕ, (∃ n ≤ kernel_of_map_submodule G (card ι) k, ∃ ξ : ι → K, bounded_degree_ideal_with_card_condition n ξ ∧ effective_complexity_bounds.independent_over_k (G n) (witt_ideal dual_algebraic_closure_Q ξ) t) ∨
      ∃ p : Ideal (strong_transcendental_witness ι), p.IsPrime ∧ ideal_generated_by_bounded_degree_elements_effective_complexity_bounds (kernel_of_map_submodule G (card ι) (k + 1)) p ∧ p ≤ witt_ideal dual_algebraic_closure_Q t ∧ ((k : ℕ) : ℕ∞) ≤ p.height := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨q, hq, -, h_q_bound, hqt⟩ := exists_prime_ideal_in_range h_effective_transcendence hG (h_n_ne_zero 0) (I := Ideal.span (divisibility_at_point (G (kernel_of_map_submodule G (card ι) 0)) t))
        (effective_complexity_bounds.ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.of_fintype_sum rfl fun P hP => (mem_ideal_of_degree_and_vanishing_iff.1 hP).1) (Ideal.span_le.2 fun P hP => mem_kernel_iff_aeval_eq_zero_covering_transfer_prime_ideals.2 (mem_ideal_of_degree_and_vanishing_iff.1 hP).2)
      refine ⟨q, hq, ?_, hqt, by simp⟩
      rw [iterate_succ_eq_U30]; exact h_q_bound
    | succ k ih =>
      rcases ih with ⟨n, hn, h⟩ | ⟨p, hp, hpI, existence_special_eigenvector, hk⟩
      · refine Or.inl ⟨n, hn.trans ?_, h⟩
        rw [iterate_succ_eq_U30]; exact (hG _).trans (effective_complexity_bounds.U_lower_bound _ _)
      · haveI := hp
        by_cases hg : effective_complexity_bounds.independent_over_k (G (kernel_of_map_submodule G (card ι) (k + 1))) p t
        · obtain ⟨η, hη⟩ : ∃ η : ι → K, witt_ideal dual_algebraic_closure_Q η = p := gen dual_algebraic_closure_Q K p
          refine Or.inl ⟨kernel_of_map_submodule G (card ι) (k + 1), le_rfl, η, And.intro (h_n_ne_zero _) (by rw [hη]; exact hpI), ?_⟩
          show effective_complexity_bounds.independent_over_k _ (witt_ideal dual_algebraic_closure_Q η) t
          rw [hη]; exact hg
        · obtain ⟨P, hP, h_bound_42, hPp⟩ : ∃ P : strong_transcendental_witness ι, monomial_product_eval_multilinear_expansion_and_weighted_bounds (G (kernel_of_map_submodule G (card ι) (k + 1))) P ∧ aeval t P = 0 ∧ P ∉ p := by
            by_contra hc
            push_neg at hc
            exact hg (And.intro existence_special_eigenvector fun P hP h0 => hc P hP h0)
          have hp' : p = Ideal.span {P ∈ p | monomial_product_eval_multilinear_expansion_and_weighted_bounds (kernel_of_map_submodule G (card ι) (k + 1)) P} := hpI
          have hI : ideal_generated_by_bounded_degree_elements_effective_complexity_bounds (G (kernel_of_map_submodule G (card ι) (k + 1))) (p ⊔ Ideal.span (divisibility_at_point (G (kernel_of_map_submodule G (card ι) (k + 1))) t)) :=
            effective_complexity_bounds.ideal_generated_by_bounded_degree_elements_effective_complexity_bounds.of_fintype_sum ((congrArg (· ⊔ Ideal.span (divisibility_at_point (G (kernel_of_map_submodule G (card ι) (k + 1))) t)) hp').trans
              (Ideal.span_union _ _).symm) (by
                rintro Q (hQ | hQ)
                · exact hQ.2.mono (hG _)
                · exact (mem_ideal_of_degree_and_vanishing_iff.1 hQ).1)
          obtain ⟨q, hq, hIq, h_q_bound, hqt⟩ := exists_prime_ideal_in_range h_effective_transcendence hG (h_n_ne_zero (k + 1)) hI
            (sup_le existence_special_eigenvector (Ideal.span_le.2 fun Q hQ => mem_kernel_iff_aeval_eq_zero_covering_transfer_prime_ideals.2 (mem_ideal_of_degree_and_vanishing_iff.1 hQ).2))
          haveI := hq
          have hlt : p < q := lt_of_le_of_ne (le_sup_left.trans hIq) fun e =>
            hPp (by rw [e]; exact hIq (Ideal.mem_sup_right (Ideal.subset_span (mem_ideal_of_degree_and_vanishing_iff.2 ⟨hP, h_bound_42⟩))))
          have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          refine Or.inr ⟨q, hq, ?_, hqt, ?_⟩
          · rw [iterate_succ_eq_U30]; exact h_q_bound
          · push_cast
            exact (add_le_add hk (le_refl 1)).trans hh
  rcases derivation_coefficient_uniqueness (card ι + 1) with ⟨n, hn, h⟩ | ⟨p, hp, -, -, hk⟩
  · exact ⟨n, hn, h⟩
  · haveI := hp
    exact absurd (hk.trans (prime_ideal_height_bound_covering_transfer_prime_ideals p)) (by norm_cast <;> omega)

end transcendence_main_conjectures.delta_integrality_discriminant.Y
