import Proofs.bounded_weight_finset
import Proofs.witt_vector_evaluation_3
import Proofs.witt_vector_variables
import Auxiliary.witt_vector_teichmuller

open scoped BigOperators
noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_filtered_ring

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def witt_vector_weight {ι : Type} (dep : ι → ℕ) (v : tree_node_tree_pullback_submodule dep) : ℤ := (p : ℤ) ^ v.1.2

private def witt_weighted_homogeneous_instance {ι : Type} (dep : ι → ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F γ := (weightedHomogeneousSubmodule K (witt_vector_weight p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem finsupp_weight_equals_p_power {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) :
    Finsupp.weight (witt_vector_weight p dep) a = (weight_of_element p a : ℤ) := by
  simp [weight_of_element, Finsupp.weight_apply, Finsupp.sum, witt_vector_weight]

private theorem single_indicator {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (witt_weighted_homogeneous_instance p K dep) 1 m (teichm_ller_lift p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (teichm_ller_lift p dep K l).coeff j = 0 := by simp [teichm_ller_lift, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section cone_approximation_exists

variable {S : Type} [CommRing S]

private theorem filtration_pow_mem (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem product_preserves_grading (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (filtration_pow_mem Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end cone_approximation_exists

section bounded_degree_algebraic_independence_prop

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem eval_monomial_in_filter {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {γ : ℤ} (z : witt_vector_family p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : grid_index_type dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * weight_of_element p a) := by
  have e : γ * (weight_of_element p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [weight_of_element, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact product_preserves_grading Φ a.support _ a _ fun v _ => hz _ _

private theorem ev_teichmuller_scalar_pullout {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : witt_vector_family p ι S) (a : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ weight_of_element p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, valuation_weight_filtration.teichmuller_times_witt_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [weight_of_element, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem witt_polynomial_norm_bound {ι : Type} {P : number_field_height_closure.witt_polynomial_ring K n ι} {W : ℕ}
    (hP : P ∈ (witt_weighted_homogeneous_instance p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ weight_eq_submodule p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (witt_vector_weight p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [finsupp_weight_equals_p_power] at hw
  change field_extension_degree p 1 a = _
  rw [norm_equals_weight_times_p_ratio, show weight_of_element p a = W by exact_mod_cast hw]

end bounded_degree_algebraic_independence_prop

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem constructed_poly_in_filtration {ζ : Type} (k : ℕ) (R : number_field_height_closure.witt_polynomial_ring K n
    ζ) (hn : 0 < n)
    (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) : witt_frobenius_like_map p K n k R ∈
      (witt_weighted_homogeneous_instance p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, field_extension_degree p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | field_extension_degree p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := witt_weighted_homogeneous_instance p K fun _ : Option ζ => n
  set u := teichm_ller_lift p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * witt_frobenius_factor n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((single_indicator p K _ (some w) j).mul (frobenius_factor_verschiebung n (single_indicator p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using single_indicator p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := weight_bound_by_norm hn (hR' a ha)
  have h := Φ.mul (filtration_pow_mem Φ h0 (n * (p ^ (n - 1) * k - weight_of_element p a)))
    (eval_monomial_in_filter p K Φ (fun w => u (some w) * witt_frobenius_factor n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - weight_of_element p a) : ℕ) : ℤ) * 1 + n * (weight_of_element p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem evaluation_of_constructed_poly {ζ : Type} (k : ℕ) (R : number_field_height_closure.witt_polynomial_ring K n ζ) (hn : 0 <
    n)
    (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : witt_vector_family p (Option ζ) S) (y : witt_vector_family p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (witt_frobenius_like_map p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, field_extension_degree p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | field_extension_degree p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : number_field_height_closure.witt_polynomial_ring K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (teichm_ller_lift p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => truncate_map_ev_teichmuller (K := K) (dep := fun _ : Option ζ => n) x l
  have moller_character_formula : ev K _ x ((teichm_ller_lift p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (witt_vector_family.map φ
      (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) *
        witt_frobenius_factor n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, frobenius_factor_map, map_mul, hu, frobenius_factor_truncate_congr hn n (hu none),
      ← map_mul, hxy, show x none * y w * witt_frobenius_factor n (x none) =
        y w * (x none * witt_frobenius_factor n (x none)) by ring, map_mul,
      truncate_frobenius_factor, ← map_mul, ← map_pow, mul_comm]
  rw [witt_frobenius_like_map, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - weight_of_element p a) + n * weight_of_element p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (weight_bound_by_norm hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, moller_character_formula, ev_map_commute, ev_witt_truncation_invariant hz, ev_teichmuller_scalar_pullout, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem constructed_poly_nonzero {ζ : Type} (k : ℕ) (R : number_field_height_closure.witt_polynomial_ring K n ζ) (hn :
    0 < n)
    (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (h0 : R ≠ 0) : witt_frobenius_like_map p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (number_field_height_closure.witt_polynomial_ring K n ζ)
  let : Algebra K F := ((algebraMap (number_field_height_closure.witt_polynomial_ring K n ζ) F).comp (algebraMap K
      (number_field_height_closure.witt_polynomial_ring K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : number_field_height_closure.witt_polynomial_ring K n ζ →ₐ[K] F := { algebraMap (number_field_height_closure.witt_polynomial_ring K n ζ) F with
      commutes' := fun _ => rfl }
  have h := evaluation_of_constructed_poly p K n k R hn hR F
    (fun o => o.elim 1 (witt_vector_family.map (φ : number_field_height_closure.witt_polynomial_ring K n ζ →+* F) (teichm_ller_lift p _ K)))
    (witt_vector_family.map (φ : number_field_height_closure.witt_polynomial_ring K n ζ →+* F) (teichm_ller_lift p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← ev_map_commute, ev_teichmuller_id] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (number_field_height_closure.witt_polynomial_ring K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    number_field_height_closure.option_variable_extension p K n := by
  intro ζ _ k R hn hR
  refine ⟨witt_frobenius_like_map p K n k R, ?_, constructed_poly_nonzero p K n k R hn hR, ?_⟩
  · have h := witt_polynomial_norm_bound p K (constructed_poly_in_filtration p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact evaluation_of_constructed_poly p K n k R hn hR S x y hxy

end multivariate_polynomial_homogeneous.witt_vector_filtered_ring
