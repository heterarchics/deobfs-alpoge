import Proofs.valuation_covering_conditions
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.dvr_valuation_independence.W
open IntermediateField Set transcendence_main_conjectures.W
open derivation_approximation_framework (tangent_space_structure transcendence_basis_special_element is_orthogonal_all_levels)
open reduction_valuation_roth (Over)
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
def subalgebra_of_integral_elements (A : Finset K) : Subalgebra k K where
  carrier := {a | stabilized_up_to_n k A a}
  mul_mem' := fun a b O o m => O.mul_mem _ _ (a O o m) (b O o m)
  add_mem' := fun a b O o m => O.add_mem _ _ (a O o m) (b O o m)
  algebraMap_mem' := fun c _ o _ => o c
variable {k}
theorem member_is_integral {A : Finset K} {b : K} (h : b ∈ A) : stabilized_up_to_n k A b := fun _ _ m => m b h
theorem integral_element_in_subalgebra_valuation_bound_and_integral_closure {A : Finset K} {x : K} (h : IsIntegral (subalgebra_of_integral_elements k A) x) : stabilized_up_to_n k A x := fun O o m => by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap (subalgebra_of_integral_elements k A) K).codRestrict O fun r => r.2 O o m) (RingHom.id K) rfl)
  exact y.2
theorem adjoin_integral_set_is_top {σ : Type} {A : Finset K} {h : σ → K} (tb : IsTranscendenceBasis k h) (m : ∀ i, h i ∈ A) : adjoin k (subalgebra_of_integral_elements k A : Set K) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨b, index_three, hb⟩ := ((tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := subalgebra_of_integral_elements k A)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => member_is_integral (m i)))).exists_integral_multiple
  have box_power : (b : K) ≠ 0 := fun e => index_three (Subtype.ext e)
  have := div_mem (subset_adjoin k (subalgebra_of_integral_elements k A : Set K) (integral_element_in_subalgebra_valuation_bound_and_integral_closure hb)) (subset_adjoin k (subalgebra_of_integral_elements k A : Set K) b.2)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_left₀ _ box_power] at this
theorem valuation_subring_over {σ : Type} [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ} (h : transcendence_basis_special_element k O u i) : Over k O := fun c => by
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero]; exact O.zero_mem
  · have := h.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by simp [MvPolynomial.vars_C])
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
end

theorem instance_derivation (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : transcendence_main_conjectures.W.derivation_scaling_condition := by
  intro k K _ _ _ _ fg σ _ _ h D teichmuller_rep_eval T A β ⟨⟨m1, double_poly_map, implication_chain⟩, un, D', h_tangent_struct, de⟩
  obtain rfl : D = D' := (lifted_char_poly_eval k K fg σ h teichmuller_rep_eval.tb).1.unique teichmuller_rep_eval h_tangent_struct
  have eventually_nonempty_reduction : ∀ O, valuation_derivation_degree k σ A O → Over k O := fun O ⟨_, _, _, d, _⟩ => valuation_subring_over d
  have derivation_value_valuation_bound : ∀ O, valuation_derivation_degree k σ A O → ∀ i, ∀ a ∈ O, h i * D i a ∈ O := fun O pa i a ha =>
    (weierstrass_main_theorem k K fg σ A O (h i • D i) pa).1 (subalgebra_of_integral_elements k A) (fun b => member_is_integral) (adjoin_integral_set_is_top teichmuller_rep_eval.tb implication_chain) (fun a ha => ⟨ha O (eventually_nonempty_reduction O pa) pa.1, (de i).2 a ha⟩) a trivial ha
  have log_cubed_bound : ∀ O, valuation_derivation_degree k σ A O → O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c := fun O pa l i =>
    (weierstrass_main_theorem k K fg σ A O (h i • D i) pa).2 β double_poly_map l (fun b hb => derivation_value_valuation_bound O pa i b (pa.1 b hb)) ((de i).1 O (eventually_nonempty_reduction O pa) pa.1)
  refine ⟨fun i τ hτ => algebraic_integral_closure_valuation_characterization k K fg σ h D teichmuller_rep_eval A ⟨fun x => (teichmuller_rep_eval.tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := (adjoin k (A : Set K)).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin k (A : Set K) (implication_chain i)))⟩ _ fun O pa => ?_,
    fun O pa => ⟨fun e => ⟨fun i => pa.1 _ (implication_chain i), D, teichmuller_rep_eval, fun i a _ ha => ?_⟩, log_cubed_bound O pa⟩⟩
  · rw [← O.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    rcases ((O.valuation_le_one_iff _).2 (pa.1 β m1)).eq_or_lt with e | l
    · have u := un O (eventually_nonempty_reduction O pa) pa.1 e τ (.inl hτ)
      rw [u]
      exact (O.valuation_le_one_iff _).2 (derivation_value_valuation_bound O pa i τ ((O.valuation_le_one_iff _).1 u.le))
    · exact log_cubed_bound O pa l i τ
  · have := (O.valuation_le_one_iff _).2 (derivation_value_valuation_bound O pa i a ha)
    rwa [map_mul, un O (eventually_nonempty_reduction O pa) pa.1 e _ (.inr ⟨i, rfl⟩), one_mul, O.valuation_le_one_iff] at this
end transcendence_main_conjectures.dvr_valuation_independence.W
