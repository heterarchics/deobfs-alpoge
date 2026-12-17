import Proofs.mv_polynomial_coefficients
import Proofs.bounded_predicate_tower
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace fast_growing_bounds_algebraic.M.adjoin_coefficient_transfer
open MvPolynomial Set Function almost_complex_lattice_automorphic.existence_large_set
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R] {O : Subring k}

section
open tower_exp_and_integral_bounds gl_scaling_invariance
open Fintype (card)
variable {B b : ℕ} (o : growth_param_conditions B)
variable (O b) in
def multilinear_decomposition_property : Prop := ∀ (σ ν : Type) [Fintype σ] [Fintype ν] (M : ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
  (∀ l, analytic_path_structure b (map O.subtype (M l))) → ∀ (x : ν → MvPolynomial σ k) (c : MvPolynomial σ O),
    ∑ l, map O.subtype (M l) * x l = map O.subtype c → ∃ y : ν → _, ∑ l, M l * y l = c
include o
theorem construct_submodule_family (j : ℕ) {i : ℕ} (h : i ≤ 16384 := by omega) : nat_poly_bound_growth_bound_predicates^[i] (A j B) ≤ A (j + 1) B :=
  (iterated_map_bound_bounded_k (tower_one_lower_bound o) h).trans (A_composition_law_bounded_growth_height_transcendence.trans (by rw [add_comm])).le
theorem coefficientwise_valuation_preservation {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, analytic_path_structure B (q.coeff i)) :
    analytic_path_structure (A 1 B) ((optionEquivLeft k κ).symm q) := by
  have c := fun a => optionEquivLeft_coeff_some_coeff_none k κ a ((optionEquivLeft k κ).symm q)
  simp only [AlgEquiv.apply_symm_apply] at c
  refine ⟨Finset.sup_le fun a u => ?_, fun a => c a ▸ denominator_monotone ((p _).2 _) (base_three_property_automorphism_valuation_transfer le_rfl)⟩
  have n := (c a).trans_ne (mem_support_iff.1 u)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl]
  exact ad (j := 0) o ((Polynomial.le_natDegree_of_ne_zero fun z => n (by rw [z, poly_radius_coeff_zero])).trans d)
    ((le_totalDegree (mem_support_iff.2 n)).trans (p _).1)
variable [Fintype κ] (n : card κ ≤ B)
include n
theorem derivative_coefficient_valuation_bound {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, analytic_path_structure B (q.coeff i)) (i : ℕ) :
    analytic_path_structure (A 1 B) (q.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  by_cases l : i + 1 ≤ B
  · rw [show (i + 1 : MvPolynomial κ k) = C (((i + 1 : ℕ) : ℤ) : k) by simp]
    exact mv_poly_height_bound_mono (mv_poly_height_bound_mul n (p _) (integral_constant_mv_polynomial (alpha_k_is_integer (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 l) (by omega)))
      (ring_hom_agreement_on_vanishing_elements (j := 0) o (by omega))) (construct_submodule_family o 0)
  · have z := Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt (not_le.1 l))
    rw [z, zero_mul, ← z]
    exact mv_poly_height_bound_mono (p _) (base_three_property_automorphism_valuation_transfer le_rfl)
theorem mv_poly_binomial_height_bound (z : κ → R) {c : κ → ℤ} (h : ∀ i, |c i| ≤ B) : ∃ P : MvPolynomial κ k, analytic_path_structure (A 1 B) P ∧ ∑ i, c i • z i = aeval z P :=
  have l : 1 ≤ B := ring_hom_agreement_on_vanishing_elements (j := 0) o (by omega)
  ⟨∑ i, monomial (Finsupp.single i 1) (c i : k), mv_poly_height_bound_mono (valuation_finsum n fun i _ => ⟨(totalDegree_monomial_le _ _).trans (by simpa using l),
    integral_monomial_coeff (alpha_k_is_integer (h i) l) _⟩) (construct_submodule_family o 0), by simp [aeval_monomial]⟩
theorem irreducible_polynomial_lifting [IsAlgClosed k] {μ : MvPolynomial κ k} (p : analytic_path_structure B μ) (h : Irreducible μ) (al : ∀ c, vanishing_ideal_cone_geometry B c → c ∈ O)
    (l : A 8 B ≤ b) (row : multilinear_decomposition_property O b) : ∃ ν : MvPolynomial κ O, map O.subtype ν = μ ∧
      (∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) ∧ ∀ f, μ ∣ map O.subtype f → ν ∣ f := by
  classical
  obtain ⟨ν, e⟩ := lift fun d => al _ (p.2 d)
  have one_le_two_pow_nat : ∀ j, 2 ≤ A j B := fun j => ring_hom_agreement_on_vanishing_elements o (by omega)
  have one_le_I_one : 1 ≤ B := one_le_two.trans (one_le_two_pow_nat 0)
  refine ⟨ν, e, fun F _ φ => ?_, fun f ⟨c, u⟩ => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : Finset (κ →₀ ℕ), ∀ d, d ∈ T ↔ d.degree < μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_lt _).mem_toFinset⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (κ →₀ ℕ), ∀ d, d ∈ U ↔ d.degree ≤ 2 * μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_le _).mem_toFinset⟩
    obtain ⟨c, u⟩ := exists_bezout_identity_over_alg_closed T h hT U fun d => (hU d).2
    have t : card T ≤ A 2 B := (Fintype.card_coe T).trans_le ((finset_card_bound_by_degree T fun d m => ((hT d).1 m).le.trans p.1).trans
      (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates o (ad (j := 0) o le_rfl (ring_hom_agreement_on_vanishing_elements o (by omega))) (base_three_property_automorphism_valuation_transfer n)))
    have t' : card (T ⊕ T) ≤ A 3 B := Fintype.card_sum.trans_le (ad o t t)
    obtain ⟨c', u'⟩ := row _ U (fun d => unitary_embedding T ν d.1) ((up t').trans l) ((up ((Fintype.card_coe U).trans_le
      ((finset_card_bound_by_degree U fun d => (hU d).1).trans (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates o (ad o (filter_mul_step (j := 0) o (one_le_two_pow_nat 0) p.1) (ring_hom_agreement_on_vanishing_elements o (by omega))) (base_three_property_automorphism_valuation_transfer n))))).trans l)
      (fun d => by
        have a : analytic_path_structure (A 5 B) (∑ p : T × T with p.1.1 + p.2.1 = d.1, X (.inl p.1) * X (.inr p.2) : MvPolynomial (T ⊕ T) k) :=
          mv_poly_height_bound_mono (valuation_finsum (R := A 4 B) (up ((Finset.card_le_univ _).trans ((Fintype.card_prod _ _).trans_le (filter_mul_step o t t))))
            fun _ _ => mv_poly_height_bound_mono (mv_poly_height_bound_mul t' (variable_satisfies (ring_hom_agreement_on_vanishing_elements o (by omega)) _) (variable_satisfies (ring_hom_agreement_on_vanishing_elements o (by omega)) _) (one_le_two_pow_nat 3)) (construct_submodule_family o 3)) (construct_submodule_family o 4)
        have a' : analytic_path_structure (A 5 B) (C (-1 * μ.coeff d.1) : MvPolynomial (T ⊕ T) k) := integral_constant_mv_polynomial (denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (by
          simpa using alpha_k_is_integer (K := k) (R := B) (c := -1) (by simpa using one_le_I_one) one_le_I_one) (p.2 _) (one_le_two_pow_nat 0))
          (up (construct_submodule_family o 0)))
        rw [map_commutes_with_coefficient_extraction_adjoin_coefficient_transfer, e, unitary_embedding]
        exact ⟨(totalDegree_add _ _).trans ((up (max_le a.1 a'.1)).trans l), fun m => by
          rw [mv_polynomial_add_coeff]; exact denominator_monotone (bounded_add_tower_exp_and_integral_bounds (a.2 m) (a'.2 m) (one_le_two_pow_nat 5)) ((up (construct_submodule_family o 5)).trans l)⟩) c 1
      (by simpa only [map_commutes_with_coefficient_extraction_adjoin_coefficient_transfer, e, map_one, mul_comm] using u)
    exact irreducible_via_bezout_and_invertibility T h hT U e (fun d => al _ (property_preserved_under_inverse (p.2 d))) u' φ
  · obtain ⟨y, v⟩ := row κ Unit (fun _ => ν) ((base_three_property_automorphism_valuation_transfer n).trans l) ((ring_hom_agreement_on_vanishing_elements o (by simp)).trans l)
      (fun _ => e ▸ mv_poly_height_bound_mono p ((base_three_property_automorphism_valuation_transfer le_rfl).trans l)) (fun _ => c) f (by simpa [e] using u.symm)
    exact ⟨y (), by simpa using v.symm⟩
end
end fast_growing_bounds_algebraic.M.adjoin_coefficient_transfer
