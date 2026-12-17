module
public import Proofs.witt_vector_weighted_span
public import Proofs.witt_vector_evaluation
public import Proofs.witt_vector_variables
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem sum_geom_factorization {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem witt_vector_teichmuller_power_identity {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * witt_partial_sum n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := sum_geom_factorization (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem witt_vector_nilpotent_coeff_vanishes {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : valuation_weight_filtration.witt_verschiebung_teichmuller.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have house_pow_le_pow_house : ∀ m : ℕ, valuation_weight_filtration.witt_verschiebung_teichmuller.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul ih h1
  exact house_pow_le_pow_house n j hj

theorem truncate_frobenius_times_teichmuller {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * witt_partial_sum n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    variable_filtration_witt_coefficient.witt_truncate_eq_iff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact witt_vector_nilpotent_coeff_vanishes n D hj
  rw [witt_vector_teichmuller_power_identity, map_sub, hz, map_zero, sub_zero]

theorem ghost_map_commutes_with_ring_hom {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (witt_partial_sum n D) = witt_partial_sum n (WittVector.map f D) := by
  simp only [witt_partial_sum, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem frobenius_truncate_congruence_witt_vector_filtration_and_weighted_graded {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (witt_partial_sum n D) = WittVector.truncate m (witt_partial_sum n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 h 0 hm
  simp only [witt_partial_sum, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem frobenius_preserves_weighted_homogeneous {S : Type} [CommRing S] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m D) : valuation_weight_filtration.coeff_in_filter_scaled Φ ((n : ℤ) - 1) m (witt_partial_sum n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := valuation_weight_filtration.coeff_in_filter_scaled.witt_vector_predicate_teichmuller h0
  have hs : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.val_le_neg
  have hneg : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (-1 : WittVector p S) := (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := Φ) (m := m)).val_le_neg
  refine valuation_weight_filtration.coeff_in_filter_scaled.derivation_finite_sum_bound fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).approx_eq_gamma (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def p_adic_weight_witt_vector_filtration_and_weighted_graded {ι : Type} (dep : ι → ℕ) (v : tree_node_tree_pullback_submodule dep) : ℤ := (p : ℤ) ^ v.1.2

def weighted_homogeneous_graded_instance {ι : Type} (dep : ι → ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound K dep) where
  F γ := (weightedHomogeneousSubmodule K (p_adic_weight_witt_vector_filtration_and_weighted_graded p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (p_adic_weight_witt_vector_filtration_and_weighted_graded p dep) (1 : computable_with_exp_bound K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem mem_weighted_homogeneous_iff_witt_vector_filtration_and_weighted_graded {ι : Type} (dep : ι → ℕ) {P : computable_with_exp_bound K dep} {γ : ℤ} :
    P ∈ (weighted_homogeneous_graded_instance p K dep).F γ ↔ IsWeightedHomogeneous (p_adic_weight_witt_vector_filtration_and_weighted_graded p dep) P γ := Iff.rfl

theorem scalar_mul_preserves_graded_component {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : computable_with_exp_bound K dep}
    (h : P ∈ (weighted_homogeneous_graded_instance p K dep).F γ) : c • P ∈ (weighted_homogeneous_graded_instance p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (p_adic_weight_witt_vector_filtration_and_weighted_graded p dep) γ) c h

theorem finsupp_weight_eq_padic_weight {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) :
    Finsupp.weight (p_adic_weight_witt_vector_filtration_and_weighted_graded p dep) a = (weight_power_map p a : ℤ) := by
  rw [weight_power_map, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [p_adic_weight_witt_vector_filtration_and_weighted_graded]

theorem witt_vector_single_element {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_graded_instance p K dep) 1 m (teichm_ller_lift p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff h, one_mul]
    exact (mem_weighted_homogeneous_iff_witt_vector_filtration_and_weighted_graded p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (teichm_ller_lift p dep K l).coeff j = 0 := by simp [teichm_ller_lift, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section cone_approximation_exists
variable {S : Type} [CommRing S]

theorem pow_preserves_graded_component (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem valuation_filter_prod (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (pow_preserves_graded_component Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end cone_approximation_exists

section bounded_degree_algebraic_independence_prop
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem eval_monomial_in_filter {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {γ : ℤ}
    (z : main_hypothesis_structure_valuation_geometric_conditions_2 p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : grid_index_type dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * weight_power_map p a) := by
  have H_product_rule := valuation_filter_prod Φ a.support (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (weight_power_map p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [weight_power_map, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact H_product_rule

theorem eval_teichmuller_scalar {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι S) (a : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ weight_power_map p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, valuation_weight_filtration.teichmuller_times_witt_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [weight_power_map, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem valuation_weight_formula {ι : Type} (a : grid_index_type fun _ : ι => n) :
    dual_vector_sum_formula p 1 a = (weight_power_map p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [dual_vector_sum_formula, weight_power_map, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [monomial_weight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem padic_weight_upper_bound {ι : Type} (hn : 0 < n) {a : grid_index_type fun _ : ι => n} {k : ℕ} (h : dual_vector_sum_formula p 1 a ≤ k) :
    weight_power_map p a ≤ p ^ (n - 1) * k := by
  rw [valuation_weight_formula] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (weight_power_map p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (weight_power_map p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (weight_power_map p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem mem_frobenius_filter_weighted {ι : Type} {P : witt_mv_polynomial K n ι} {W : ℕ}
    (hP : P ∈ (weighted_homogeneous_graded_instance p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ weight_eq_submodule p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | dual_vector_sum_formula p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (p_adic_weight_witt_vector_filtration_and_weighted_graded p _) a = (W : ℤ) := (mem_weighted_homogeneous_iff_witt_vector_filtration_and_weighted_graded p K _).1 hP (mem_support_iff.1 ha)
  rw [finsupp_weight_eq_padic_weight] at hw
  have hW : weight_power_map p a = W := by exact_mod_cast hw
  show dual_vector_sum_formula p 1 a = _
  rw [valuation_weight_formula, hW]

theorem weight_scaling_identity_witt_vector_filtration_and_weighted_graded (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end bounded_degree_algebraic_independence_prop

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem map_to_filtration_membership {ζ : Type} (k : ℕ) (R : witt_mv_polynomial K n ζ) (hn : 0 < n) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) :
    option_extension_map p K n k R ∈ (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | dual_vector_sum_formula p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (teichm_ller_lift p (fun _ : Option ζ => n) K (some w) *
      witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)).coeff j ∈
        (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((witt_vector_single_element p K (fun _ : Option ζ => n) (some w) j).mul
      (frobenius_preserves_weighted_homogeneous n (witt_vector_single_element p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (teichm_ller_lift p (fun _ : Option ζ => n) K none).coeff 0 ∈ (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n)).F 1 := by
    simpa using witt_vector_single_element p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => scalar_mul_preserves_graded_component p K _ _ ?_
  have hL : weight_power_map p a ≤ p ^ (n - 1) * k := padic_weight_upper_bound p hn (hR' ha)
  have hm := eval_monomial_in_filter p K (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n))
    (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) * witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) hz a
  have h := (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n)).mul (pow_preserves_graded_component _ h0 (n * (p ^ (n - 1) * k - weight_power_map p a))) hm
  have e : ((n * (p ^ (n - 1) * k - weight_power_map p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (weight_power_map p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem evaluation_of_mapped_element {ζ : Type} (k : ℕ) (R : witt_mv_polynomial K n ζ) (hn : 0 < n) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : main_hypothesis_structure_valuation_geometric_conditions_2 p (Option ζ) S) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (option_extension_map p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | dual_vector_sum_formula p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : witt_mv_polynomial K n (Option ζ) →+* S)
      (teichm_ller_lift p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    truncate_map_ev_teichmuller (K := K) (dep := fun _ : Option ζ => n) x l
  have moller_character_formula : ev K _ x ((teichm_ller_lift p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (main_hypothesis_structure_valuation_geometric_conditions_2.map (ev K (fun _ : Option ζ => n) x : witt_mv_polynomial K n (Option ζ) →+* S)
      (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) * witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, ghost_map_commutes_with_ring_hom, map_mul, hu, frobenius_truncate_congruence_witt_vector_filtration_and_weighted_graded hn n (hu none), ← map_mul, hxy,
      show x none * y w * witt_partial_sum n (x none) = y w * (x none * witt_partial_sum n (x none)) by ring, map_mul,
      truncate_frobenius_times_teichmuller, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : grid_index_type fun _ : ζ => n, ev K _ x (ev K _ (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) *
      witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * weight_power_map p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [ev_map_commute, ev_truncate_congruence (z := main_hypothesis_structure_valuation_geometric_conditions_2.map (ev K (fun _ : Option ζ => n) x : witt_mv_polynomial K n (Option ζ) →+* S) (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K
      (some w) * witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      eval_teichmuller_scalar, ← pow_mul]
  rw [option_extension_map, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : weight_power_map p a ≤ p ^ (n - 1) * k := padic_weight_upper_bound p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - weight_power_map p a) + n * weight_power_map p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, moller_character_formula, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem mapped_element_nonzero {ζ : Type} (k : ℕ) (R : witt_mv_polynomial K n ζ) (hn : 0 < n) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (h0 : R ≠ 0) :
    option_extension_map p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (witt_mv_polynomial K n ζ)) :=
    ((algebraMap (witt_mv_polynomial K n ζ) (FractionRing (witt_mv_polynomial K n ζ))).comp (algebraMap K (witt_mv_polynomial K n ζ))).toAlgebra
  haveI : CharP (FractionRing (witt_mv_polynomial K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (witt_mv_polynomial K n ζ))).injective p
  let φ : witt_mv_polynomial K n ζ →ₐ[K] FractionRing (witt_mv_polynomial K n ζ) :=
    { algebraMap (witt_mv_polynomial K n ζ) (FractionRing (witt_mv_polynomial K n ζ)) with commutes' := fun _ => rfl }
  have h := evaluation_of_mapped_element p K n k R hn hR (FractionRing (witt_mv_polynomial K n ζ))
    (fun o => o.elim 1 (main_hypothesis_structure_valuation_geometric_conditions_2.map (φ : witt_mv_polynomial K n ζ →+* FractionRing (witt_mv_polynomial K n ζ)) (teichm_ller_lift p _ K)))
    (main_hypothesis_structure_valuation_geometric_conditions_2.map (φ : witt_mv_polynomial K n ζ →+* FractionRing (witt_mv_polynomial K n ζ)) (teichm_ller_lift p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← ev_map_commute, ev_teichmuller_id] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (witt_mv_polynomial K n ζ) (FractionRing (witt_mv_polynomial K n ζ)) R =
      algebraMap (witt_mv_polynomial K n ζ) (FractionRing (witt_mv_polynomial K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), bounded_height_framework.height_bound_implications.shift_invariance_bounds.option_extension_property_witt_vector_polynomial_idioms_2 p K n := by
  intro p _ K _ _ n
  unfold bounded_height_framework.height_bound_implications.shift_invariance_bounds.option_extension_property_witt_vector_polynomial_idioms_2
  intro ζ _ k R hn hR
  refine ⟨option_extension_map p K n k R, ?_, mapped_element_nonzero p K n k R hn hR, ?_⟩
  · have h := mem_frobenius_filter_weighted p K (map_to_filtration_membership p K n k R hn hR)
    rwa [weight_scaling_identity_witt_vector_filtration_and_weighted_graded p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact evaluation_of_mapped_element p K n k R hn hR S x y hxy

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
