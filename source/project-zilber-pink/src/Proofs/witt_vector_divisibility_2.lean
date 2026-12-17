import Proofs.multivar_poly_endomorphism
import Proofs.witt_vector_rename_weight
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

namespace witt_vector_evaluation_shifts

section coeff_in_filter_scaled
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

theorem filtration_at_zero (c : ℤ) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m ((c : WittVector p S)) := by
  induction c using Int.induction_on with
  | zero => rw [Int.cast_zero]; exact valuation_weight_filtration.coeff_in_filter_scaled.integrable_zero_2
  | succ i ih => push_cast; exact ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | pred i ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2.neg_2

theorem witt_vector_divisibility_product_witt_vector_evaluation_shifts {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, valuation_weight_filtration.coeff_in_filter_scaled Φ (γ i) m (c i)) : valuation_weight_filtration.coeff_in_filter_scaled Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | insert i t evaluate_two_var_poly ih =>
    rw [Finset.prod_insert evaluate_two_var_poly, Finset.sum_insert evaluate_two_var_poly]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem filtration_multivar_poly_eval (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ} (he : 0 ≤ e)
    (hU : ∀ s, valuation_weight_filtration.coeff_in_filter_scaled Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  have hs : aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [hs]
  refine valuation_weight_filtration.coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun a ha => ?_
  rw [aeval_monomial]
  have h1 : valuation_weight_filtration.coeff_in_filter_scaled Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    witt_vector_divisibility_product_witt_vector_evaluation_shifts _ fun n _ => (hU n).pow (a n)
  have h2 := (filtration_at_zero (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  refine valuation_weight_filtration.coeff_in_filter_scaled.mono hm ?_ h3
  simpa [algebraMap_int_eq, Finsupp.prod] using h2

omit [Fact p.Prime] in
theorem aeval_ring_homomorphism_commute {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [algebraMap_int_eq]
  | add f f' hf hf' => simp [hf, hf']
  | mul_X f s hf => simp [hf]
end coeff_in_filter_scaled

section family_of_points
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def shifted_embedding_plus : triplet_structure p (lie_algebra_basis_structure r) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) := fun y => if y = lie_algebra_basis_structure.coefficient_zero_on_inr then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.coefficient_zero_on_inr + aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_a r)
    else if y = lie_algebra_basis_structure.index_three then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.index_three + aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim r m) K y
def modular_filter_def : triplet_structure p (lie_algebra_basis_structure r) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) := fun y => if y = lie_algebra_basis_structure.coefficient_zero_on_inr then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.coefficient_zero_on_inr - aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_a r)
    else if y = lie_algebra_basis_structure.index_three then teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.index_three - aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_b r) else teichm_ller_lift p (ring_dim r m) K y

theorem commute_with_element : plus_endomorphism p K r m = ev (p := p) K (ring_dim r m) (shifted_embedding_plus p K r m) := rfl
theorem relation_equals_eval_minus : minus_endomorphism p K r m = ev (p := p) K (ring_dim r m) (modular_filter_def p K r m) := rfl
end family_of_points

theorem rel_zero_explicit_form (r : ℕ) : rel r 0 = X lie_algebra_basis_structure.coefficient_zero_on_inr - multivar_poly_a r := rfl
theorem rel_one_explicit_form (r : ℕ) : rel r 1 = X lie_algebra_basis_structure.index_three - multivar_poly_b r := rfl

theorem aeval_eq_of_agree_outside_two_points {r : ℕ} {A : Type} [CommRing A] {f f' : lie_algebra_basis_structure r → A}
    (h : ∀ y, y ≠ lie_algebra_basis_structure.coefficient_zero_on_inr → y ≠ lie_algebra_basis_structure.index_three → f y = f' y) : aeval f (multivar_poly_a r) = aeval f' (multivar_poly_a r) ∧ aeval f (multivar_poly_b r) = aeval f' (multivar_poly_b r) := by
  have hu : ∀ v j, f (lie_algebra_basis_structure.u v j) = f' (lie_algebra_basis_structure.u v j) := fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (lie_algebra_basis_structure.q i) = f' (lie_algebra_basis_structure.q i) := fun i => h _ (by simp) (by simp)
  have implies_hecke_eigenvec_and_sl2_triple_3 : f lie_algebra_basis_structure.property_z_monotone_in_R = f' lie_algebra_basis_structure.property_z_monotone_in_R := h _ (by simp) (by simp)
  have hbe : f lie_algebra_basis_structure.restrict_last_coords = f' lie_algebra_basis_structure.restrict_last_coords := h _ (by simp) (by simp)
  constructor <;> simp [multivar_poly_a, multivar_poly_b, nat_poly_bound_growth_bound_predicates, map_prod, hu, hq, implies_hecke_eigenvec_and_sl2_triple_3, hbe]

end witt_vector_evaluation_shifts


namespace witt_vector_evaluation_shifts
section Main
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

def exceptional_points_finset_witt_vector_evaluation_shifts (r : ℕ) : Finset (lie_algebra_basis_structure r) := {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}
def weight_function_witt_vector_evaluation_shifts (r : ℕ) (l : lie_algebra_basis_structure r) : ℕ := if l ∈ exceptional_points_finset_witt_vector_evaluation_shifts r then 1 + 6 * r ^ 4 else 1
def indicator_function_witt_vector_evaluation_shifts (r : ℕ) (l : lie_algebra_basis_structure r) : ℕ := if l ∈ exceptional_points_finset_witt_vector_evaluation_shifts r then 1 else 0

theorem distinguished_points_distinct : (lie_algebra_basis_structure.index_three : lie_algebra_basis_structure r) ≠ lie_algebra_basis_structure.coefficient_zero_on_inr := by simp

theorem eval_eq_aeval_generic_point {y : lie_algebra_basis_structure r} (ha : y ≠ lie_algebra_basis_structure.coefficient_zero_on_inr) (hb : y ≠ lie_algebra_basis_structure.index_three) : modular_filter_def p K r m y = teichm_ller_lift p (ring_dim r m) K y := by
  simp [modular_filter_def, ha, hb]
theorem eval_eq_aeval_generic_point_variant {y : lie_algebra_basis_structure r} (ha : y ≠ lie_algebra_basis_structure.coefficient_zero_on_inr) (hb : y ≠ lie_algebra_basis_structure.index_three) : shifted_embedding_plus p K r m y = teichm_ller_lift p (ring_dim r m) K y := by
  simp [shifted_embedding_plus, ha, hb]
theorem eval_at_first_distinguished_point : modular_filter_def p K r m lie_algebra_basis_structure.coefficient_zero_on_inr = aeval (teichm_ller_lift p (ring_dim r m) K) (rel r 0) := by
  simp [modular_filter_def, rel_zero_explicit_form, map_sub]
theorem eval_at_second_distinguished_point : modular_filter_def p K r m lie_algebra_basis_structure.index_three = aeval (teichm_ller_lift p (ring_dim r m) K) (rel r 1) := by
  simp [modular_filter_def, rel_one_explicit_form, map_sub, distinguished_points_distinct]
theorem eval_at_first_point_plus_correction : shifted_embedding_plus p K r m lie_algebra_basis_structure.coefficient_zero_on_inr = teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.coefficient_zero_on_inr + aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_a r) := by
  simp [shifted_embedding_plus]
theorem eval_at_second_point_plus_correction : shifted_embedding_plus p K r m lie_algebra_basis_structure.index_three = teichm_ller_lift p (ring_dim r m) K lie_algebra_basis_structure.index_three + aeval (teichm_ller_lift p (ring_dim r m) K) (multivar_poly_b r) := by
  simp [shifted_embedding_plus, distinguished_points_distinct]

theorem coefficient_extraction_roundtrip (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) : minus_endomorphism p K r m (plus_endomorphism p K r m Q) = Q := by
  set φ : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) := (minus_endomorphism p K r m : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) with hφ
  set U := teichm_ller_lift p (ring_dim r m) K
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (modular_filter_def p K r m l) := fun l => truncate_map_ev (K := K) (dep := ring_dim r m) (modular_filter_def p K r m) l
  have hR : ∀ R : MvPolynomial (lie_algebra_basis_structure r) ℤ, aeval (modular_filter_def p K r m) R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) = WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_witness_20
    rw [aeval_ring_homomorphism_commute (WittVector.map φ) U R, aeval_ring_homomorphism_commute (WittVector.truncate (m + 1)) _ R]
    simp only [hT]
    rw [← aeval_ring_homomorphism_commute (WittVector.truncate (m + 1)) (modular_filter_def p K r m) R, h_witness_20]
  have h_main_apply := (aeval_eq_of_agree_outside_two_points (f := modular_filter_def p K r m) (f' := U) fun y ha hb => eval_eq_aeval_generic_point ha hb)
  have h : ∀ l, WittVector.truncate (ring_dim r m l) (triplet_structure.map φ (shifted_embedding_plus p K r m) l) =
      WittVector.truncate (ring_dim r m l) (U l) := by
    intro l
    show WittVector.truncate (m + 1) (WittVector.map φ (shifted_embedding_plus p K r m l)) = WittVector.truncate (m + 1) (U l)
    by_cases ha : l = lie_algebra_basis_structure.coefficient_zero_on_inr
    · subst ha
      rw [eval_at_first_point_plus_correction, map_add, map_add, hR _ h_main_apply.1, hT]
      rw [show modular_filter_def p K r m lie_algebra_basis_structure.coefficient_zero_on_inr = U lie_algebra_basis_structure.coefficient_zero_on_inr - aeval U (multivar_poly_a r) by simp [modular_filter_def, U], map_sub, sub_add_cancel]
    by_cases hb : l = lie_algebra_basis_structure.index_three
    · subst hb
      rw [eval_at_second_point_plus_correction, map_add, map_add, hR _ h_main_apply.2, hT]
      rw [show modular_filter_def p K r m lie_algebra_basis_structure.index_three = U lie_algebra_basis_structure.index_three - aeval U (multivar_poly_b r) by simp [modular_filter_def, U, distinguished_points_distinct], map_sub, sub_add_cancel]
    rw [eval_eq_aeval_generic_point_variant ha hb, hT, eval_eq_aeval_generic_point ha hb]
  calc minus_endomorphism p K r m (plus_endomorphism p K r m Q) = ev K (ring_dim r m) (triplet_structure.map φ (shifted_embedding_plus p K r m)) Q := by
        rw [commute_with_element]; exact ev_commutes_with_alg_hom_graded_ideal_witt_constructions _ _ _
    _ = ev K (ring_dim r m) U Q := by rw [eval_congr_on_vars h]
    _ = Q := ev_of_teichmuller Q

theorem coeff_extraction_at_first_point (j : ℕ) (hj : j < m + 1) :
    minus_endomorphism p K r m (X ⟨(lie_algebra_basis_structure.coefficient_zero_on_inr, j), hj⟩) = (evaluate_polynomials p K r m 0).coeff j := by
  rw [relation_equals_eval_minus]
  refine (ev_coeff (p := p) (K := K) (dep := ring_dim r m) (modular_filter_def p K r m) ⟨(lie_algebra_basis_structure.coefficient_zero_on_inr, j), hj⟩).trans ?_
  show (modular_filter_def p K r m lie_algebra_basis_structure.coefficient_zero_on_inr).coeff j = _
  rw [eval_at_first_distinguished_point]; rfl

theorem coeff_extraction_at_second_point (j : ℕ) (hj : j < m + 1) :
    minus_endomorphism p K r m (X ⟨(lie_algebra_basis_structure.index_three, j), hj⟩) = (evaluate_polynomials p K r m 1).coeff j := by
  rw [relation_equals_eval_minus]
  refine (ev_coeff (p := p) (K := K) (dep := ring_dim r m) (modular_filter_def p K r m) ⟨(lie_algebra_basis_structure.index_three, j), hj⟩).trans ?_
  show (modular_filter_def p K r m lie_algebra_basis_structure.index_three).coeff j = _
  rw [eval_at_second_distinguished_point]; rfl

theorem coeff_extraction_at_generic_point_is_identity (y : lie_algebra_basis_structure r) (j : ℕ) (hj : j < m + 1) (ha : y ≠ lie_algebra_basis_structure.coefficient_zero_on_inr) (hb : y ≠ lie_algebra_basis_structure.index_three) :
    minus_endomorphism p K r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  rw [relation_equals_eval_minus]
  refine (ev_coeff (p := p) (K := K) (dep := ring_dim r m) (modular_filter_def p K r m) ⟨(y, j), hj⟩).trans ?_
  show (modular_filter_def p K r m y).coeff j = _
  rw [eval_eq_aeval_generic_point ha hb]
  exact entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient.coeff_of_witt_poly_eq_X (p := p) (K := K) (dep := ring_dim r m) (l := y) hj

end Main
end witt_vector_evaluation_shifts

namespace witt_vector_evaluation_shifts
section filtered_ring_structure_witt_verschiebung_filtration
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem evaluation_preserves_bounded_family {T : Finset (lie_algebra_basis_structure r)} {g : lie_algebra_basis_structure r → ℕ} {z : triplet_structure p (lie_algebra_basis_structure r) (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m))}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) T) (g l) m (z l))
    {A : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)} {γ : ℝ} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (ring_dim r m) z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (coefficients_small_mod_p T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := evaluation_in_valuation_filtration (Q := A) (graded_ideal_generator p (ring_dim r m) K (m + 1) T) witt_filtration_valuation_bound.filtration_F_is_monotone witt_filtration_valuation_bound.constant_in_filter_zero_witt_filtration_valuation_bound (z := z)
    (g := fun l => (g l : ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋) fun a ha => by
      have h2 := mem_closed_sublevel_iff.1 hA a ha
      rw [weight_one_eval_formula] at h2
      have e : ∑ l, (g l : ℝ) * ((iterated_power_tower_bounded_height_finiteness p a l : ℝ) * p / (p : ℝ) ^ (ring_dim r m l)) =
          (∑ l, (g l : ℝ) * (iterated_power_tower_bounded_height_finiteness p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [ring_dim]; ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  have h3 := witt_filtration_valuation_bound.mem_F_k_implies_mem (fun _ => le_rfl) h1
  refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

theorem ghost_component_verschiebung_property (T : Finset (lie_algebra_basis_structure r)) (l : lie_algebra_basis_structure r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) T) (if l ∈ T then 1 else 0) m (teichm_ller_lift p (ring_dim r m) K l) :=
  (valuation_on_basis_polynomial (p := p) (dep := ring_dim r m) (K := K) (n := m + 1) T l m).of_equality (by split_ifs <;> simp)

theorem evaluation_bound_on_univ (l : lie_algebra_basis_structure r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) Finset.univ) 1 m (teichm_ller_lift p (ring_dim r m) K l) :=
  (ghost_component_verschiebung_property (p := p) (K := K) Finset.univ l).of_equality (by simp)

theorem total_degree_bound_witt_vector_evaluation_shifts (hr : 2 ≤ r) : (multivar_poly_a r).totalDegree ≤ 6 * r ^ 4 ∧ (multivar_poly_b r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have idempotent_commutes_with_a : multivar_poly_a r = X lie_algebra_basis_structure.coefficient_zero_on_inr - rel r 0 := by rw [rel_zero_explicit_form]; ring
  have prime_bound : multivar_poly_b r = X lie_algebra_basis_structure.index_three - rel r 1 := by rw [rel_one_explicit_form]; ring
  constructor
  · rw [idempotent_commutes_with_a]; refine (totalDegree_sub _ _).trans (max_le ?_ (rel_is_bounded_coeff hr 0).1); rw [totalDegree_X]; exact h1
  · rw [prime_bound]; refine (totalDegree_sub _ _).trans (max_le ?_ (rel_is_bounded_coeff hr 1).1); rw [totalDegree_X]; exact h1

theorem evaluation_bound_from_degree (f : MvPolynomial (lie_algebra_basis_structure r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) Finset.univ) (c : ℤ) m (aeval (teichm_ller_lift p (ring_dim r m) K) f) :=
  (filtration_multivar_poly_eval witt_filtration_valuation_bound.filtration_F_is_monotone zero_le_one evaluation_bound_on_univ f).mono witt_filtration_valuation_bound.filtration_F_is_monotone
    (by rw [mul_one]; exact_mod_cast hf)

theorem cone_membership_scaling (hr : 2 ≤ r) (x : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 x) :
    minus_endomorphism p K r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    have : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega); push_cast; zify at this; linarith
  have hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) Finset.univ) ((6 * r ^ 4 : ℕ) : ℤ) m (modular_filter_def p K r m l) := by
    intro l
    by_cases ha : l = lie_algebra_basis_structure.coefficient_zero_on_inr
    · subst ha; rw [eval_at_first_distinguished_point]; exact evaluation_bound_from_degree _ (rel_is_bounded_coeff hr 0).1
    by_cases hb : l = lie_algebra_basis_structure.index_three
    · subst hb; rw [eval_at_second_distinguished_point]; exact evaluation_bound_from_degree _ (rel_is_bounded_coeff hr 1).1
    rw [eval_eq_aeval_generic_point ha hb]
    exact (evaluation_bound_on_univ l).mono witt_filtration_valuation_bound.filtration_F_is_monotone h1
  have := witt_filtration_valuation_bound.ev_poly_mem (fun _ => le_rfl) hz hQ
  rw [relation_equals_eval_minus]
  convert this using 2
  push_cast; ring

theorem variable_substitution_degree_bound (hr : 2 ≤ r) (x y : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) (hy : 0 ≤ y) (hx : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 x)
    (hab : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) y) :
    plus_endomorphism p K r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (x + 6 * r ^ 4 * y) ∧
      plus_endomorphism p K r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) y := by
  set U := teichm_ller_lift p (ring_dim r m) K
  obtain ⟨h_main_apply, hRb⟩ := total_degree_bound_witt_vector_evaluation_shifts hr
  have reduction_coordinate_height_dichotomy : (0 : ℤ) ≤ 6 * (r : ℤ) ^ 4 := by positivity
  constructor
  · have hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) Finset.univ) (weight_function_witt_vector_evaluation_shifts r l) m (shifted_embedding_plus p K r m l) := by
      intro l
      by_cases ha : l = lie_algebra_basis_structure.coefficient_zero_on_inr
      · subst ha
        have hg : ((weight_function_witt_vector_evaluation_shifts r lie_algebra_basis_structure.coefficient_zero_on_inr : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [weight_function_witt_vector_evaluation_shifts, exceptional_points_finset_witt_vector_evaluation_shifts]
        rw [hg, eval_at_first_point_plus_correction]
        refine ((evaluation_bound_on_univ _).mono witt_filtration_valuation_bound.filtration_F_is_monotone (by linarith)).add
          ((evaluation_bound_from_degree (multivar_poly_a r) h_main_apply).mono witt_filtration_valuation_bound.filtration_F_is_monotone (by push_cast; linarith))
      by_cases hb : l = lie_algebra_basis_structure.index_three
      · subst hb
        have hg : ((weight_function_witt_vector_evaluation_shifts r lie_algebra_basis_structure.index_three : ℕ) : ℤ) = 1 + 6 * r ^ 4 := by simp [weight_function_witt_vector_evaluation_shifts, exceptional_points_finset_witt_vector_evaluation_shifts]
        rw [hg, eval_at_second_point_plus_correction]
        refine ((evaluation_bound_on_univ _).mono witt_filtration_valuation_bound.filtration_F_is_monotone (by linarith)).add
          ((evaluation_bound_from_degree (multivar_poly_b r) hRb).mono witt_filtration_valuation_bound.filtration_F_is_monotone (by push_cast; linarith))
      have hg : ((weight_function_witt_vector_evaluation_shifts r l : ℕ) : ℤ) = 1 := by simp [weight_function_witt_vector_evaluation_shifts, exceptional_points_finset_witt_vector_evaluation_shifts, ha, hb]
      rw [hg, eval_eq_aeval_generic_point_variant ha hb]
      exact evaluation_bound_on_univ l
    have hA : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (fun l => ((weight_function_witt_vector_evaluation_shifts r l : ℕ) : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_closed_sublevel_iff.2 fun a ha => ?_
      have h1 := mem_closed_sublevel_iff.1 hx a ha
      have h2 := mem_closed_sublevel_iff.1 hab a ha
      have e : degree_2 p (fun l => ((weight_function_witt_vector_evaluation_shifts r l : ℕ) : ℝ)) a = degree_2 p 1 a + 6 * (r : ℝ) ^ 4 * degree_2 p (coefficients_small_mod_p {lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three}) a := by
        rw [weight_one_eval_formula, weight_one_eval_formula, weight_one_eval_formula, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ ({lie_algebra_basis_structure.coefficient_zero_on_inr, lie_algebra_basis_structure.index_three} : Finset (lie_algebra_basis_structure r)) <;> simp [weight_function_witt_vector_evaluation_shifts, exceptional_points_finset_witt_vector_evaluation_shifts, coefficients_small_mod_p, hl] <;> ring
      rw [e]
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    have := evaluation_preserves_bounded_family hz hA
    rw [witt_filtration_valuation_bound.univ_eq_one] at this
    rw [commute_with_element]; exact this
  · set U' : lie_algebra_basis_structure r → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)) := fun s => if s ∈ exceptional_points_finset_witt_vector_evaluation_shifts r then 0 else U s
    have hU' : ∀ s, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) (exceptional_points_finset_witt_vector_evaluation_shifts r)) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ exceptional_points_finset_witt_vector_evaluation_shifts r
      · simp only [U', if_pos hs]; exact valuation_weight_filtration.coeff_in_filter_scaled.integrable_zero_2
      · simp only [U', if_neg hs]; exact (ghost_component_verschiebung_property (exceptional_points_finset_witt_vector_evaluation_shifts r) s).of_equality (by simp [hs])
    have hcong : ∀ y, y ≠ lie_algebra_basis_structure.coefficient_zero_on_inr → y ≠ lie_algebra_basis_structure.index_three → U y = U' y := fun y ha hb => by simp [U', exceptional_points_finset_witt_vector_evaluation_shifts, ha, hb]
    have h0 : ∀ R : MvPolynomial (lie_algebra_basis_structure r) ℤ, aeval U R = aeval U' R →
        valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) (exceptional_points_finset_witt_vector_evaluation_shifts r)) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (filtration_multivar_poly_eval witt_filtration_valuation_bound.filtration_F_is_monotone le_rfl hU' R).mono witt_filtration_valuation_bound.filtration_F_is_monotone (by simp)
    have hc := aeval_eq_of_agree_outside_two_points hcong
    have hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (ring_dim r m) K (m + 1) (exceptional_points_finset_witt_vector_evaluation_shifts r)) (indicator_function_witt_vector_evaluation_shifts r l) m (shifted_embedding_plus p K r m l) := by
      intro l
      by_cases ha : l = lie_algebra_basis_structure.coefficient_zero_on_inr
      · subst ha
        have hg : ((indicator_function_witt_vector_evaluation_shifts r lie_algebra_basis_structure.coefficient_zero_on_inr : ℕ) : ℤ) = 1 := by simp [indicator_function_witt_vector_evaluation_shifts, exceptional_points_finset_witt_vector_evaluation_shifts]
        rw [hg, eval_at_first_point_plus_correction]
        exact ((ghost_component_verschiebung_property (exceptional_points_finset_witt_vector_evaluation_shifts r) _).of_equality (by simp [exceptional_points_finset_witt_vector_evaluation_shifts])).add (h0 _ hc.1)
      by_cases hb : l = lie_algebra_basis_structure.index_three
      · subst hb
        have hg : ((indicator_function_witt_vector_evaluation_shifts r lie_algebra_basis_structure.index_three : ℕ) : ℤ) = 1 := by simp [indicator_function_witt_vector_evaluation_shifts, exceptional_points_finset_witt_vector_evaluation_shifts]
        rw [hg, eval_at_second_point_plus_correction]
        exact ((ghost_component_verschiebung_property (exceptional_points_finset_witt_vector_evaluation_shifts r) _).of_equality (by simp [exceptional_points_finset_witt_vector_evaluation_shifts])).add (h0 _ hc.2)
      rw [eval_eq_aeval_generic_point_variant ha hb]
      exact (ghost_component_verschiebung_property (exceptional_points_finset_witt_vector_evaluation_shifts r) l).of_equality (by simp [indicator_function_witt_vector_evaluation_shifts])
    have hw : (fun l => ((indicator_function_witt_vector_evaluation_shifts r l : ℕ) : ℝ)) = coefficients_small_mod_p (exceptional_points_finset_witt_vector_evaluation_shifts r) := by
      funext l; simp only [indicator_function_witt_vector_evaluation_shifts, coefficients_small_mod_p]; split_ifs <;> simp
    have := evaluation_preserves_bounded_family hz (hw ▸ hab)
    rw [commute_with_element]; exact this

end filtered_ring_structure_witt_verschiebung_filtration
end witt_vector_evaluation_shifts

theorem endomorphism_properties_hold : endomorphism_properties_prop := by
  intro p _ r m hr
  refine ⟨fun Q => witt_vector_evaluation_shifts.coefficient_extraction_roundtrip Q, fun j hj => ⟨witt_vector_evaluation_shifts.coeff_extraction_at_first_point j hj, witt_vector_evaluation_shifts.coeff_extraction_at_second_point j hj⟩,
    fun y j hj ha hb => witt_vector_evaluation_shifts.coeff_extraction_at_generic_point_is_identity y j hj ha hb, fun x Q _ hQ => witt_vector_evaluation_shifts.cone_membership_scaling hr x Q hQ,
    fun x y Q hy hx hab => witt_vector_evaluation_shifts.variable_substitution_degree_bound hr x y Q hy hx hab⟩

end bounded_height_framework.A
