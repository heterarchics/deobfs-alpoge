module

public import Proofs.modular_polynomial_invariance
public import Proofs.integral_closure_family
public import Proofs.modular_form_approximation
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

theorem exists_integral_poly_for_coeff_sequence (m k : ℕ) :
    ∃ P : ℂ[X], (∀ n, IsIntegral ℤ (P.coeff n)) ∧
      ∀ τ, (class_polynomial m τ).coeff k = P.eval (e4_cubed_over_discriminant τ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨C ((1 : ℂ[X]).coeff k), fun n ↦ ?_, fun τ ↦ ?_⟩
    · rw [coeff_C, coeff_one]
      split_ifs <;> first | exact isIntegral_one | exact isIntegral_zero
    · simp [class_polynomial, divisors_antidiagonal_triple_set]
  have H_product_rule : ∀ τ, class_polynomial m τ =
      ((Finset.univ.val.map fun x : divisors_antidiagonal_triple_set m ↦ e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)).map
        fun t ↦ X - C t).prod := by
    intro τ
    rw [Multiset.map_map, class_polynomial, ← Finset.prod_coe_sort]
    rfl
  have hcard : ∀ τ, Multiset.card (Finset.univ.val.map fun x : divisors_antidiagonal_triple_set m ↦
      e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) = (divisors_antidiagonal_triple_set m).card := by
    intro τ
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_coe]
  rcases lt_or_ge (divisors_antidiagonal_triple_set m).card k with hk | hk
  · refine ⟨0, fun n ↦ by simpa using isIntegral_zero, fun τ ↦ ?_⟩
    rw [eval_zero, H_product_rule]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  choose c hc using fun x : divisors_antidiagonal_triple_set m ↦ exists_integral_closure_family x.2
  have hF : ∀ γ : SL(2, ℤ), ∃ π : Equiv.Perm (divisors_antidiagonal_triple_set m), ∀ (i : divisors_antidiagonal_triple_set m) τ,
      e4_cubed_over_discriminant (triple_to_upper_half_plane i (γ • τ)) = e4_cubed_over_discriminant (triple_to_upper_half_plane (π i) τ) := by
    intro γ
    obtain ⟨e, he⟩ := sl2_action_permutation_on_triples m γ
    choose δ hδ using he
    exact ⟨e, fun i τ ↦ by rw [hδ i τ, modular_form_sl2_invariance]⟩
  obtain ⟨Q, -, -, hQ⟩ := esymm_modular_forms_polynomial_approximation (⊤ : Ideal (integralClosure ℤ ℂ))
    (ι := divisors_antidiagonal_triple_set m) (F := fun x τ ↦ e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) hm hF
    (fun _ _ ↦ Submodule.mem_top) hc ((divisors_antidiagonal_triple_set m).card - k)
  refine ⟨C ((-1 : ℂ) ^ ((divisors_antidiagonal_triple_set m).card - k)) * Q.map (algebraMap _ ℂ), fun n ↦ ?_,
    fun τ ↦ ?_⟩
  · rw [coeff_C_mul, coeff_map]
    exact (isIntegral_one.neg.pow _).mul (Q.coeff n).2
  · rw [H_product_rule, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hk), hcard, eval_mul, eval_C,
      eval_map_algebraMap, ← hQ]

end modular_forms_q_expansion
