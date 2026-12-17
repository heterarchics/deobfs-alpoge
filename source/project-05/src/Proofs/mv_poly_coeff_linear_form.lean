module
public import Proofs.polynomial_log_height
public import Proofs.fast_growing_dependence_bounds
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.valuation_height_and_degree_bounds
open NumberField Height MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {k : Type} [Field k] {r : ℕ} {κ : Type} [Fintype κ]

abbrev coeff_index_type (π : κ → MvPolynomial (Fin (r + 1)) k) : Type := Σ i, (π i).support

def coeff_value (π : κ → MvPolynomial (Fin (r + 1)) k) (j : coeff_index_type π) : k := (π j.1).coeff j.2

def lift_poly_to_extended_vars (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) : MvPolynomial (coeff_index_type π ⊕ Fin (r + 1)) ℤ :=
  ∑ α : (π i).support, X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) 1)

open scoped Classical in
private def bounded_degree_finsupp_finset (n e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

private theorem bounded_exponent_card_bound (n e : ℕ) : (bounded_degree_finsupp_finset n e).card ≤ (e + 1) ^ (n + 1) := by
  classical
  unfold bounded_degree_finsupp_finset
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {p : MvPolynomial (Fin (r + 1)) k} {d : ℕ} (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ (r + 1) := by
  classical
  have hsub : p.support ⊆ bounded_degree_finsupp_finset r d := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun l => ?_, by simp⟩
    have h := ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hp
    rw [Finset.mem_range]
    omega
  exact (Finset.card_le_card hsub).trans (bounded_exponent_card_bound r d)

theorem aeval_lift_eq_eval (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) (L : Type) [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval (Sum.elim (fun j => algebraMap k L (coeff_value π j)) x) (lift_poly_to_extended_vars π i) = aeval x (π i) := by
  classical
  unfold lift_poly_to_extended_vars
  simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one,
    one_mul, coeff_value]
  conv_rhs => rw [(π i).as_sum]
  rw [map_sum]
  simp only [aeval_monomial]
  exact Finset.sum_coe_sort (π i).support
    (fun α => algebraMap k L ((π i).coeff α) * α.prod fun n e => x n ^ e)

theorem linear_form_degree_bound_valuation_height_and_degree_bounds (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d)
    (i : κ) : bounded_height_number_field_structure ((d + 2) ^ (r + 2)) (lift_poly_to_extended_vars π i) := by
  classical
  have log_height_bound : ∀ α ∈ (Finset.univ : Finset (π i).support), bounded_height_number_field_structure (1 + d)
      (X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) :
        MvPolynomial (coeff_index_type π ⊕ Fin (r + 1)) ℤ) := by
    intro α _
    have hm : bounded_height_number_field_structure d (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_monomial _ one_ne_zero]
        exact (le_totalDegree α.2).trans (hd i)
      · rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        simpa using Nat.one_le_two_pow
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := bounded_poly_closure_properties_holds (coeff_index_type π ⊕ Fin (r + 1)) (coeff_index_type π ⊕ Fin (r + 1))
      1 d (X (Sum.inl ⟨i, α⟩)) (rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)))
    obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_12, -⟩ := bounded_poly_closure_properties_holds (Fin (r + 1)) (coeff_index_type π ⊕ Fin (r + 1)) d d
      (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) 0
    exact hmul (hX _) (h_aeval_eq_12 hm Sum.inr)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := bounded_poly_closure_properties_holds (coeff_index_type π ⊕ Fin (r + 1)) (π i).support
    (1 + d) 0 0 0
  have h := (hsum Finset.univ _ log_height_bound).1
  rw [Finset.card_univ, Fintype.card_coe] at h
  have hle : 1 + d + (π i).support.card ≤ (d + 2) ^ (r + 2) := by
    have hc := mv_poly_support_card_bound_height_and_support_cardinality_bounds (hd i)
    have hA : (d + 1) ^ (r + 1) ≤ (d + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
    have hA1 : 1 ≤ (d + 2) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  exact ⟨h.1.trans hle, h.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

theorem coeff_index_fintype_card_bound (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d) :
    Fintype.card (coeff_index_type π) ≤ Fintype.card κ * (d + 1) ^ (r + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (π i).support ≤ ∑ _i : κ, (d + 1) ^ (r + 1) :=
        Finset.sum_le_sum fun i _ => by rw [Fintype.card_coe]; exact mv_poly_support_card_bound_height_and_support_cardinality_bounds (hd i)
    _ = Fintype.card κ * (d + 1) ^ (r + 1) := by simp

theorem sum_log_heights_equals_sum_heights [NumberField k] (π : κ → MvPolynomial (Fin (r + 1)) k) :
    ∑ j, logHeight₁ (coeff_value π j) = ∑ i, polynomial_log_height (π i) := by
  unfold coeff_value polynomial_log_height
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (π i).support (fun α => logHeight₁ ((π i).coeff α))

end valuation_height_bounds_4.derivation_height_main.valuation_height_and_degree_bounds
