import Proofs.witt_verschiebung_frobenius
import Proofs.witt_bound_pred_props

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial multivariate_polynomial_homogeneous.witt_vector_arithmetic

def recursive_bound_sequence_witt_vector_valuation_filtration_2 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * recursive_bound_sequence_witt_vector_valuation_filtration_2 G c j

theorem teichmuller_lift_monotone (G c : ℕ) : Monotone (recursive_bound_sequence_witt_vector_valuation_filtration_2 G c) :=
  monotone_nat_of_le_succ fun j => by simp only [recursive_bound_sequence_witt_vector_valuation_filtration_2]; nlinarith

def teichmuller_lift_precision (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p u) → witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' θ

theorem teichmuller_lift_precision_bound (G c n : ℕ) : teichmuller_lift_precision G c n (recursive_bound_sequence_witt_vector_valuation_filtration_2 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg bounded_integral_power_and_root hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hc (j : ℕ) : (c : ℝ) ≤ recursive_bound_sequence_witt_vector_valuation_filtration_2 G c j := by
    exact_mod_cast teichmuller_lift_monotone G c (Nat.zero_le j)
  have hlt {i j : ℕ} (h : i < j) : (trunc_lt θ j).coeff i = θ.coeff i := by simp [trunc_lt, h]
  have independent_on_Z {i j : ℕ} (h : j ≤ i) : (trunc_lt θ j).coeff i = 0 := by
    simp [trunc_lt, Nat.not_lt.2 h]
  have key (j : ℕ) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x (recursive_bound_sequence_witt_vector_valuation_filtration_2 G c j) (trunc_lt θ (j + 1)) := by
    induction j with
    | zero =>
      have h : trunc_lt θ 1 = WittVector.teichmuller p (θ.coeff 0) := by
        ext (_ | i) <;> simp [trunc_lt, WittVector.teichmuller_coeff_pos]
      rw [h]
      exact hθ
    | succ j ih =>
      intro l hl
      rcases lt_trichotomy l (j + 1) with hlj | rfl | hlj
      · have h := ih l hl
        rw [hlt hlj] at h
        rw [hlt (by omega)]
        exact valuation_monotone_witt_vector_valuation_filtration_2 p K n x
          (by gcongr; exact_mod_cast teichmuller_lift_monotone G c (Nat.le_succ j)) h
      · rw [hlt (by omega)]
        have fiber_product_construction := eval_coeff_j_decomposition (j := j + 1) g θ (by omega)
        rw [bounded_integral_power_and_root, WittVector.zero_coeff] at fiber_product_construction
        have hD : u ^ p ^ (j + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (j + 1) = 1 := by
          rw [← mul_pow, hu, one_pow]
        have h_coeff_eq_neg : θ.coeff (j + 1) =
            -(u ^ p ^ (j + 1) * (g.eval (trunc_lt θ (j + 1))).coeff (j + 1)) := by
          linear_combination u ^ p ^ (j + 1) * fiber_product_construction.symm - θ.coeff (j + 1) * hD
        have h_product_bound_4 := pow_mem_valuation_valuation_filtration_witt_vectors (hu' 0 (by omega)) (p ^ (j + 1))
        rw [WittVector.teichmuller_coeff_zero] at h_product_bound_4
        have homogeneous_form_eval_diophantine_approximation_main_2 := witt_coefficient_membership_valuation_filtration_witt_vectors.eval g (fun k => (hg k).mono (hc j)) ih hG (j + 1) hl
        rw [h_coeff_eq_neg]
        refine Submodule.neg_mem _ (valuation_monotone_witt_vector_valuation_filtration_2 p K n x ?_ (mul_mem_valuation h_product_bound_4 homogeneous_form_eval_diophantine_approximation_main_2))
        calc _ = ((c + (G + 1) * recursive_bound_sequence_witt_vector_valuation_filtration_2 G c j : ℕ) : ℝ) * (p : ℝ) ^ (j + 1 + 1) / p ^ n := by
              push_cast; ring
          _ ≤ _ := by gcongr; simp only [recursive_bound_sequence_witt_vector_valuation_filtration_2]; omega
      · rw [independent_on_Z (by omega)]
        exact Submodule.zero_mem _
  intro j hj
  simpa [hlt (Nat.lt_succ_of_lt hj)] using key n j hj

theorem teichmuller_lift_bound_result : teichmuller_lift_bound_valuation_filtration_witt_vectors :=
  fun G c n => ⟨recursive_bound_sequence_witt_vector_valuation_filtration_2 G c n, teichmuller_lift_precision_bound G c n⟩

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
