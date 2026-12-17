import Proofs.eval_submodule_relations
import Proofs.weight_filtration_properties
import Proofs.witt_vector_valuation_rename
import Proofs.witt_vector_variables
import Proofs.monomial_one_degree_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section section_start_2_2

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ}

private theorem frobenius_zero_level (c : ℤ) : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using valuation_weight_filtration.coeff_in_filter_scaled.zero_2
  | succ i ih => push_cast; exact ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | pred i ih => simpa [sub_eq_add_neg] using ih.add valuation_weight_filtration.coeff_in_filter_scaled.one_2.tag_negate

private theorem valuation_prod_finset {ι : Type} (t : Finset ι) {c : ι → WittVector p S} {γ : ι → ℤ}
    (h : ∀ i ∈ t, valuation_weight_filtration.coeff_in_filter_scaled Φ (γ i) m (c i)) : valuation_weight_filtration.coeff_in_filter_scaled Φ (∑ i ∈ t, γ i) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem filtration_aeval_bound (hm : Monotone Φ.F) {σ : Type} {U : σ → WittVector p S} {e : ℤ}
    (he : 0 ≤ e) (hU : ∀ s, valuation_weight_filtration.coeff_in_filter_scaled Φ e m (U s)) (f : MvPolynomial σ ℤ) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ (f.totalDegree * e) m (aeval U f) := by
  classical
  rw [show aeval U f = ∑ a ∈ f.support, aeval U (monomial a (f.coeff a)) by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]]
  refine valuation_weight_filtration.coeff_in_filter_scaled.finsum_x fun a ha => ?_
  rw [aeval_monomial]
  have h1 : valuation_weight_filtration.coeff_in_filter_scaled Φ (∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e) m (∏ n ∈ a.support, U n ^ a n) :=
    valuation_prod_finset _ fun n _ => (hU n).pow (a n)
  have h2 := (frobenius_zero_level (Φ := Φ) (p := p) (m := m) (f.coeff a)).mul h1
  rw [zero_add] at h2
  have h3 : ∑ n ∈ a.support, ((a n : ℕ) : ℤ) * e ≤ f.totalDegree * e := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ he
    have := le_totalDegree ha
    simp only [Finsupp.sum] at this
    exact_mod_cast this
  exact valuation_weight_filtration.coeff_in_filter_scaled.mono hm (by simpa [algebraMap_int_eq, Finsupp.prod] using h2) h3

end section_start_2_2

private theorem ring_hom_commutes_with_aeval_bounds_group {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval g f) = aeval (fun s => φ (g s)) f :=
  AlgHom.congr_fun (comp_aeval g φ.toIntAlgHom) f

section Points

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

private def shifted_eval_plus : witt_vector_family p (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (computable_with_exp_bound K (constant_dim_single_value r m)) := fun y =>
  if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two then
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two + aeval (teichm_ller_lift p (constant_dim_single_value r m) K) (multivar_poly_first
                     r)
  else if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three then
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three + aeval (teichm_ller_lift p (constant_dim_single_value r m) K) (multivar_poly_second
                     r)
  else teichm_ller_lift p (constant_dim_single_value r m) K y

private def shifted_eval_minus : witt_vector_family p (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (computable_with_exp_bound K (constant_dim_single_value r m)) := fun y =>
  if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two then
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two - aeval (teichm_ller_lift p (constant_dim_single_value r m) K) (multivar_poly_first
                     r)
  else if y = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three then
    teichm_ller_lift p (constant_dim_single_value r m) K bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three - aeval (teichm_ller_lift p (constant_dim_single_value r m) K) (multivar_poly_second
                     r)
  else teichm_ller_lift p (constant_dim_single_value r m) K y

private theorem equals_ev_shifted_plus :
    alg_hom_plus_variant p K r m = ev (p := p) K (constant_dim_single_value r m) (shifted_eval_plus p K r m) := rfl

private theorem equals_ev_shifted_minus :
    alg_hom_minus_variant p K r m = ev (p := p) K (constant_dim_single_value r m) (shifted_eval_minus p K r m) := rfl

end Points

private theorem rel_r_zero_formula (r : ℕ) : bounded_height_framework.height_bound_monomial_system.rel r 0 = X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two - multivar_poly_first r := rfl

private theorem rel_U_K_eq (r : ℕ) : bounded_height_framework.height_bound_monomial_system.rel r 1 = X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three - multivar_poly_second r := rfl

private theorem aeval_agrees_off_distinguished_points {r : ℕ} {A : Type} [CommRing A] {f f' : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → A}
    (h : ∀ y, y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two → y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three → f y = f' y) :
    aeval f (multivar_poly_first r) = aeval f' (multivar_poly_first r) ∧
      aeval f (multivar_poly_second r) = aeval f' (multivar_poly_second r) := by
  have hu : ∀ v j, f (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) = f' (bounded_height_framework.height_bound_monomial_system.index_type_convenience.u v j) :=
      fun v j => h _ (by simp) (by simp)
  have hq : ∀ i, f (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q i) = f' (bounded_height_framework.height_bound_monomial_system.index_type_convenience.q i) :=
      fun i => h _ (by simp) (by simp)
  have implies_hecke_eigenvec_and_sl2_triple_3 : f bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience = f' bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_zero_index_type_convenience := h _ (by simp) (by simp)
  have hbe : f bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience = f' bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_one_index_type_convenience := h _ (by simp) (by simp)
  constructor <;> simp [multivar_poly_first, multivar_poly_second, bounded_height_framework.height_bound_monomial_system.power_2, map_prod, hu, hq, implies_hecke_eigenvec_and_sl2_triple_3, hbe]

section Points

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem shifted_eval_agrees_off_distinguished {y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r} (ha : y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two) (hb : y ≠
    bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three) :
    shifted_eval_plus p K r m y = teichm_ller_lift p (constant_dim_single_value r m) K y ∧
      shifted_eval_minus p K r m y = teichm_ller_lift p (constant_dim_single_value r m) K y := by
  simp [shifted_eval_plus, shifted_eval_minus, ha, hb]

private theorem special_var_zero_eq_poly_zero :
    shifted_eval_minus p K r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two = eval_map_fin7_relations p K r m 0 := by
  simp [shifted_eval_minus, eval_map_fin7_relations, rel_r_zero_formula, map_sub]

private theorem special_var_one_eq_poly_one :
    shifted_eval_minus p K r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three = eval_map_fin7_relations p K r m 1 := by
  simp [shifted_eval_minus, eval_map_fin7_relations, rel_U_K_eq, map_sub]

end Points

theorem inverse_map_left_round (p : ℕ) [Fact p.Prime] (r m : ℕ) (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) :
    alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (alg_hom_plus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q) = Q := by
  set K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
  set φ : computable_with_exp_bound K (constant_dim_single_value r m) →+* computable_with_exp_bound K (constant_dim_single_value r m) := (alg_hom_minus_variant p K r m).toRingHom
  set U := teichm_ller_lift p (constant_dim_single_value r m) K
  set z := shifted_eval_minus p K r m
  have hT : ∀ l, WittVector.truncate (m + 1) (WittVector.map φ (U l)) =
      WittVector.truncate (m + 1) (z l) := truncate_map_ev_teichmuller (K := K) z
  have hR : ∀ R : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) ℤ, aeval z R = aeval U R →
      WittVector.truncate (m + 1) (WittVector.map φ (aeval U R)) =
        WittVector.truncate (m + 1) (aeval U R) := by
    intro R h_witness_10
    rw [ring_hom_commutes_with_aeval_bounds_group, ring_hom_commutes_with_aeval_bounds_group (WittVector.truncate (m + 1))]
    simp only [hT]
    rw [← ring_hom_commutes_with_aeval_bounds_group (WittVector.truncate (m + 1)) z R, h_witness_10]
  have hc := aeval_agrees_off_distinguished_points (f := z) (f' := U) fun y ha hb =>
    (shifted_eval_agrees_off_distinguished ha hb).2
  have h : ∀ l, WittVector.truncate (constant_dim_single_value r m l) (witt_vector_family.map φ (shifted_eval_plus p K r m) l) =
      WittVector.truncate (constant_dim_single_value r m l) (U l) := by
    intro l
    change WittVector.truncate (m + 1) (WittVector.map φ (shifted_eval_plus p K r m l)) = _
    by_cases ha : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two
    · subst ha
      rw [show shifted_eval_plus p K r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two = U bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two + aeval U
          (multivar_poly_first r) by simp [shifted_eval_plus, U],
        map_add, map_add, hR _ hc.1, hT,
        show z bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two = U bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two - aeval U (multivar_poly_first r)
            by simp [z, shifted_eval_minus, U],
        map_sub, sub_add_cancel]
    by_cases hb : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three
    · subst hb
      rw [show shifted_eval_plus p K r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three = U bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three + aeval U
          (multivar_poly_second r) by
          simp [shifted_eval_plus, U],
        map_add, map_add, hR _ hc.2, hT,
        show z bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three = U bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three - aeval U (multivar_poly_second r)
            by simp [z, shifted_eval_minus, U],
        map_sub, sub_add_cancel]
    rw [(shifted_eval_agrees_off_distinguished ha hb).1, hT]
    exact congrArg _ (shifted_eval_agrees_off_distinguished ha hb).2
  calc alg_hom_minus_variant p K r m (alg_hom_plus_variant p K r m Q)
      = ev K (constant_dim_single_value r m) (witt_vector_family.map φ (shifted_eval_plus p K r m)) Q := by
        rw [equals_ev_shifted_plus]; exact ev_map_commute _ _ _
    _ = ev K (constant_dim_single_value r m) U Q := by rw [ev_witt_truncation_invariant h]
    _ = Q := ev_teichmuller_id Q

theorem map_X_special_zero_coeff (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (X ⟨(bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, j), hj⟩) = (eval_map_fin7_relations p _ r m 0).coeff
        j := by
  refine (ev_witt_X_is_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_dim_single_value r m) _ ⟨(bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, j),
      hj⟩).trans ?_
  change (shifted_eval_minus p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two).coeff j = _
  rw [special_var_zero_eq_poly_zero]

theorem map_X_special_one_coeff (p : ℕ) [Fact p.Prime] (r m j : ℕ) (hj : j < m + 1) :
    alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (X ⟨(bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, j), hj⟩) = (eval_map_fin7_relations p _ r m 1).coeff
        j := by
  refine (ev_witt_X_is_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_dim_single_value r m) _ ⟨(bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three, j),
      hj⟩).trans ?_
  change (shifted_eval_minus p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three).coeff j = _
  rw [special_var_one_eq_poly_one]

theorem map_X_generic_variable (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (j : ℕ) (hj : j <
    m + 1)
    (ha : y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two) (hb : y ≠ bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three) :
    alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩ := by
  refine (ev_witt_X_is_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_dim_single_value r m) _ ⟨(y, j), hj⟩).trans ?_
  change (shifted_eval_minus p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m y).coeff j = _
  rw [(shifted_eval_agrees_off_distinguished ha hb).2]
  exact variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := constant_dim_single_value r m) (l := y) hj

section Degrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private theorem eval_preserves_approximation {T : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)} {g : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℕ}
    {z : witt_vector_family p (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) (computable_with_exp_bound K (constant_dim_single_value r m))}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) T) (g l) m (z l))
    {A : computable_with_exp_bound K (constant_dim_single_value r m)} {γ : ℝ}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (fun l => (g l : ℝ)) γ) :
    ev (p := p) K (constant_dim_single_value r m) z A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (indicator_function_graded_ideal_witt_constructions T) γ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := filtration_bound_from_coefficients (Q := A) (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) T)
    witt_filtration_valuation_bound.elementary_sym_monotone witt_filtration_valuation_bound.constants_in_filtration_zero_witt_filtration_valuation_bound (z := z) (g := fun l => (g l : ℤ))
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ (m + 1) / p⌋)
    fun a ha => by
      have h2 := mem_closed_sublevel_iff.1 hA a ha
      rw [weight_one_eval_formula] at h2
      have e : ∑ l, (g l : ℝ) * ((level_weight p a l : ℝ) * p / (p : ℝ) ^ (constant_dim_single_value r m l)) =
          (∑ l, (g l : ℝ) * (level_weight p a l : ℝ)) * p / (p : ℝ) ^ (m + 1) := by
        rw [Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [e, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp]
      push_cast
      linarith
  refine mem_closed_sublevel_iff.2 fun a ha =>
    (mem_closed_sublevel_iff.1 (witt_filtration_valuation_bound.mem_weighted_set_from_filtration (fun _ => le_rfl) h1) a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

private theorem indicator_divisibility (T : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r)) (l : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) T) (if l ∈ T then 1 else 0) m
      (teichm_ller_lift p (constant_dim_single_value r m) K l) :=
  (graded_ideal_coefficient_property (p := p) (K := K) T l m).approx_eq_gamma (by split_ifs <;> simp)

private theorem constant_one_divisibility (l : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) Finset.univ) 1 m
      (teichm_ller_lift p (constant_dim_single_value r m) K l) := by
  simpa using indicator_divisibility (p := p) (K := K) (m := m) Finset.univ l

private theorem bounded_degree_aeval_divisibility (f : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) ℤ) {c : ℕ} (hf : f.totalDegree ≤ c)
    :
    valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) Finset.univ) c m
      (aeval (teichm_ller_lift p (constant_dim_single_value r m) K) f) :=
  (filtration_aeval_bound witt_filtration_valuation_bound.elementary_sym_monotone zero_le_one constant_one_divisibility f).mono
    witt_filtration_valuation_bound.elementary_sym_monotone (by rw [mul_one]; exact_mod_cast hf)

private theorem auxiliary_polynomials_degree_bound (hr : 2 ≤ r) :
    (multivar_poly_first r).totalDegree ≤ 6 * r ^ 4 ∧ (multivar_poly_second r).totalDegree ≤ 6 * r ^ 4 := by
  have h1 : 1 ≤ 6 * r ^ 4 := by have := Nat.one_le_pow 4 r (by omega); omega
  have hX (y : bounded_height_framework.height_bound_monomial_system.index_type_convenience r) := (totalDegree_X (R := ℤ) y).trans_le h1
  constructor
  · rw [show multivar_poly_first r = X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two - bounded_height_framework.height_bound_monomial_system.rel r 0 by rw [rel_r_zero_formula]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (rel_bound hr 0).1)
  · rw [show multivar_poly_second r = X bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three - bounded_height_framework.height_bound_monomial_system.rel r 1 by rw [rel_U_K_eq]; ring]
    exact (totalDegree_sub _ _).trans (max_le (hX _) (rel_bound hr 1).1)

end Degrees

theorem map_scales_approximation (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 x) :
    alg_hom_minus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (6 * r ^ 4 * x) := by
  have h1 : (1 : ℤ) ≤ ((6 * r ^ 4 : ℕ) : ℤ) := by
    exact_mod_cast (show 1 ≤ 6 * r ^ 4 by have := Nat.one_le_pow 4 r (by omega); omega)
  have hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) Finset.univ)
      ((6 * r ^ 4 : ℕ) : ℤ) m (shifted_eval_minus p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m l) := by
    intro l
    by_cases ha : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two
    · subst ha; rw [special_var_zero_eq_poly_zero]; exact bounded_degree_aeval_divisibility _ (rel_bound hr 0).1
    by_cases hb : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three
    · subst hb; rw [special_var_one_eq_poly_one]; exact bounded_degree_aeval_divisibility _ (rel_bound hr 1).1
    rw [(shifted_eval_agrees_off_distinguished ha hb).2]
    exact constant_one_divisibility l |>.mono witt_filtration_valuation_bound.elementary_sym_monotone h1
  have := witt_filtration_valuation_bound.eval_maps_valuation_set (fun _ => le_rfl) hz hQ
  rw [equals_ev_shifted_minus]
  convert this using 2
  push_cast; ring

theorem inverse_map_preserves_approximations (p : ℕ) [Fact p.Prime] (r m : ℕ) (hr : 2 ≤ r) (x y : ℝ)
    (Q : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_single_value r m)) (hy : 0 ≤ y) (hx : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 x)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) y) :
    alg_hom_plus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      alg_hom_plus_variant p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) _ (indicator_function_graded_ideal_witt_constructions {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two,
          bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}) y := by
  set K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p
  set T : Finset (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) := {bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two, bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three}
  set U := teichm_ller_lift p (constant_dim_single_value r m) K
  set z := shifted_eval_plus p K r m
  obtain ⟨hA, hB⟩ := auxiliary_polynomials_degree_bound hr
  rw [equals_ev_shifted_plus]
  constructor
  ·
    set g : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℕ := fun l => if l ∈ T then 1 + 6 * r ^ 4 else 1
    have hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) Finset.univ) (g l) m (z l) := by
      intro l
      have hU := constant_one_divisibility (p := p) (K := K) (m := m) l
      by_cases ha : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two
      · subst ha
        simp only [g, z, shifted_eval_plus, T, Finset.mem_insert_self, ↓reduceIte]
        push_cast
        exact (hU.mono witt_filtration_valuation_bound.elementary_sym_monotone (by simp)).add
          ((bounded_degree_aeval_divisibility _ hA).mono witt_filtration_valuation_bound.elementary_sym_monotone (by simp))
      by_cases hb : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three
      · subst hb
        simp only [g, z, shifted_eval_plus, T, ha, Finset.mem_insert, Finset.mem_singleton, or_true,
          ↓reduceIte]
        push_cast
        exact (hU.mono witt_filtration_valuation_bound.elementary_sym_monotone (by simp)).add
          ((bounded_degree_aeval_divisibility _ hB).mono witt_filtration_valuation_bound.elementary_sym_monotone (by simp))
      simpa [g, z, T, ha, hb, (shifted_eval_agrees_off_distinguished ha hb).1] using hU
    have hg : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_single_value r m) K (fun l => (g l : ℝ)) (x + 6 * r ^ 4 * y) := by
      refine mem_closed_sublevel_iff.2 fun a ha => ?_
      have e : field_extension_degree p (fun l => (g l : ℝ)) a = field_extension_degree p 1 a + 6 * (r : ℝ) ^ 4 * field_extension_degree p (indicator_function_graded_ideal_witt_constructions T) a := by
        rw [weight_one_eval_formula, weight_one_eval_formula, weight_one_eval_formula, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l ∈ T
        · simp [g, indicator_function_graded_ideal_witt_constructions, hl]; ring
        · simp [g, indicator_function_graded_ideal_witt_constructions, hl]
      rw [e]
      have := mem_closed_sublevel_iff.1 hx a ha
      have := mem_closed_sublevel_iff.1 hQ a ha
      have : (0 : ℝ) ≤ 6 * (r : ℝ) ^ 4 := by positivity
      nlinarith
    simpa [witt_filtration_valuation_bound.weight_univ_eq_one] using eval_preserves_approximation hz hg
  ·
    set U' : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → WittVector p (computable_with_exp_bound K (constant_dim_single_value r m)) :=
        fun s => if s ∈ T then 0 else U s
    have hU' : ∀ s, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) T) 0 m (U' s) := by
      intro s
      by_cases hs : s ∈ T
      · simpa [U', hs] using valuation_weight_filtration.coeff_in_filter_scaled.zero_2
      · simpa [U', hs] using indicator_divisibility (p := p) (K := K) (m := m) T s
    have hc := aeval_agrees_off_distinguished_points (f := U) (f' := U') fun s ha hb => by simp [U', T, ha, hb]
    have h0 : ∀ R : MvPolynomial (bounded_height_framework.height_bound_monomial_system.index_type_convenience r) ℤ, aeval U R = aeval U' R →
        valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) T) 1 m (aeval U R) := by
      intro R hR
      rw [hR]
      exact (filtration_aeval_bound witt_filtration_valuation_bound.elementary_sym_monotone le_rfl hU' R).mono witt_filtration_valuation_bound.elementary_sym_monotone (by simp)
    set w : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℕ := fun l => if l ∈ T then 1 else 0
    have hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled (graded_ideal_generator p (constant_dim_single_value r m) K (m + 1) T) (w l) m (z l) := by
      intro l
      by_cases ha : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two
      · subst ha
        simpa [w, z, shifted_eval_plus, T] using
          (indicator_divisibility (p := p) (K := K) (m := m) T bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_two).add (h0 _ hc.1)
      by_cases hb : l = bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three
      · subst hb
        simpa [w, z, shifted_eval_plus, T, ha] using
          (indicator_divisibility (p := p) (K := K) (m := m) T bounded_height_framework.height_bound_monomial_system.index_type_convenience.index_three).add (h0 _ hc.2)
      simpa [w, z, (shifted_eval_agrees_off_distinguished ha hb).1] using indicator_divisibility (p := p) (K := K) (m := m) T l
    refine eval_preserves_approximation (g := w) hz ?_
    convert hQ using 2
    funext l
    simp only [w, indicator_function_graded_ideal_witt_constructions]
    split_ifs <;> simp

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
