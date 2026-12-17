module
public import Proofs.degree_filtration_submodule

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
open bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V Module

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

variable (A : V.divisor_data)

private theorem sum_prod {ι : Type} (t : Finset ι) (m : ι → ℕ) (g : ι → V.K)
    (hg : ∀ j ∈ t, A.periodic_function_structure (m j) (g j)) : A.periodic_function_structure (∑ j ∈ t, m j) (∏ j ∈ t, g j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x
    simpa using valuation_on_constants x (1 : k)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact degree_mul_closed A (hg a (Finset.mem_insert_self a t))
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem algebraic_independence_existence_transcendence_basis_filtration_degree (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K)
    (h : ∀ i, A.periodic_function_structure (m i) (s i) ∧ A.periodic_function_structure (m i) (s' i) ∧ s' i ≠ 0)
    (hind : AlgebraicIndependent k fun i => s i / s' i) {m₀ : ℕ} (hm₀ : 0 < m₀) {f₀ : V.K} (hf₀ : f₀ ≠ 0)
    (hs₀ : A.periodic_function_structure m₀ f₀) : ∃ m σ, A.auxiliary_sequence_condition m σ := by
  classical
  have hs' : ∀ j, s' j ≠ 0 := fun j => (h j).2.2
  have h_convolution : f₀ * ∏ j, s' j ≠ 0 := mul_ne_zero hf₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hs' j)
  refine ⟨m₀ + ∑ j, m j, Fin.cases (f₀ * ∏ j, s' j) (fun i => s i / s' i * (f₀ * ∏ j, s' j)),
    ?_, ?_, ?_, ?_⟩
  · exact Nat.add_pos_left hm₀ _
  · simpa using h_convolution
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using degree_mul_closed A hs₀ (sum_prod A Finset.univ m s' fun j _ => (h j).2.1)
    · have hi := Finset.mem_univ i
      have heq : s i / s' i * (f₀ * ∏ j, s' j) = f₀ * (s i * ∏ j ∈ Finset.univ.erase i, s' j) := by
        rw [← Finset.mul_prod_erase _ s' hi]
        field_simp [hs' i]
      have total_coeff_degree : m₀ + (m i + ∑ j ∈ Finset.univ.erase i, m j) = m₀ + ∑ j, m j := by
        rw [Finset.add_sum_erase _ m hi]
      simp only [Fin.cases_succ]
      rw [heq, ← total_coeff_degree]
      exact degree_mul_closed A hs₀ (degree_mul_closed A (h i).1
        (sum_prod A _ m s' fun j _ => (h j).2.1))
  · convert hind using 2 with l
    simp only [Fin.cases_succ, Fin.cases_zero]
    exact mul_div_cancel_right₀ _ h_convolution

end bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
