module
public import Proofs.witt_vector_weighted_span
public import Proofs.witt_vector_evaluation_2
public import Proofs.witt_polynomial_variable
public import Auxiliary.witt_vector_frobenius

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.principal_element_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.rational_point_def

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
  have ht : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := valuation_weight_filtration.coeff_in_filter_scaled.teichmuller_valuation h0
  have hs : valuation_weight_filtration.coeff_in_filter_scaled Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.neg_2
  have hneg : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (-1 : WittVector p S) := (valuation_weight_filtration.coeff_in_filter_scaled.one_2 (Φ := Φ) (m := m)).neg_2
  refine valuation_weight_filtration.coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_equality (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def eval_degree_exponent {ι : Type} (dep : ι → ℕ) (v : tree_node_tree_pullback_submodule dep) : ℤ := (p : ℤ) ^ v.1.2

def weighted_homogeneous_graded_instance {ι : Type} (dep : ι → ℕ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) where
  F γ := (weightedHomogeneousSubmodule K (eval_degree_exponent p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (eval_degree_exponent p dep) (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem mem_weighted_homogeneous_iff_witt_vector_filtration_and_weighted_graded {ι : Type} (dep : ι → ℕ) {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℤ} :
    P ∈ (weighted_homogeneous_graded_instance p K dep).F γ ↔ IsWeightedHomogeneous (eval_degree_exponent p dep) P γ := Iff.rfl

theorem scalar_mul_preserves_graded_component {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (h : P ∈ (weighted_homogeneous_graded_instance p K dep).F γ) : c • P ∈ (weighted_homogeneous_graded_instance p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (eval_degree_exponent p dep) γ) c h

theorem finsupp_weight_eq_padic_weight {ι : Type} {dep : ι → ℕ} (a : spanning_communicator_condition dep) :
    Finsupp.weight (eval_degree_exponent p dep) a = (finsupp_p_weight p a : ℤ) := by
  rw [finsupp_p_weight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [eval_degree_exponent]

theorem witt_vector_single_element {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    valuation_weight_filtration.coeff_in_filter_scaled (weighted_homogeneous_graded_instance p K dep) 1 m (teichm_ller_lift p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [variable_filtration_witt_coefficient.coeff_of_witt_poly_eq_X h, one_mul]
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

theorem ev_monomial_mem_filter {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {γ : ℤ}
    (z : triplet_structure p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : spanning_communicator_condition dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * finsupp_p_weight p a) := by
  have H_product_rule := valuation_filter_prod Φ a.support (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (finsupp_p_weight p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [finsupp_p_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : tree_node_tree_pullback_submodule dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact H_product_rule

theorem eval_teichmuller_scalar {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : triplet_structure p ι S) (a : spanning_communicator_condition dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ finsupp_p_weight p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, valuation_weight_filtration.teichmuller_mul_coeff_formula, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [finsupp_p_weight, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem valuation_of_monomial {ι : Type} (a : spanning_communicator_condition fun _ : ι => n) :
    degree_2 p 1 a = (finsupp_p_weight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [degree_2, finsupp_p_weight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [dvd_map, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem padic_weight_upper_bound {ι : Type} (hn : 0 < n) {a : spanning_communicator_condition fun _ : ι => n} {k : ℕ} (h : degree_2 p 1 a ≤ k) :
    finsupp_p_weight p a ≤ p ^ (n - 1) * k := by
  rw [valuation_of_monomial] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (finsupp_p_weight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (finsupp_p_weight p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (finsupp_p_weight p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem mem_frobenius_filter_weighted {ι : Type} {P : local_chart_data_theta_series_lie_algebra K n ι} {W : ℕ}
    (hP : P ∈ (weighted_homogeneous_graded_instance p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ weight_eq_submodule p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | degree_2 p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (eval_degree_exponent p _) a = (W : ℤ) := (mem_weighted_homogeneous_iff_witt_vector_filtration_and_weighted_graded p K _).1 hP (mem_support_iff.1 ha)
  rw [finsupp_weight_eq_padic_weight] at hw
  have hW : finsupp_p_weight p a = W := by exact_mod_cast hw
  show degree_2 p 1 a = _
  rw [valuation_of_monomial, hW]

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

theorem map_to_filtration_membership {ζ : Type} (k : ℕ) (R : local_chart_data_theta_series_lie_algebra K n ζ) (hn : 0 < n) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) :
    option_extension_map p K n k R ∈ (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | degree_2 p 1 a ≤ (k : ℝ)} := hR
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
  have hL : finsupp_p_weight p a ≤ p ^ (n - 1) * k := padic_weight_upper_bound p hn (hR' ha)
  have hm := ev_monomial_mem_filter p K (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n))
    (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) * witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) hz a
  have h := (weighted_homogeneous_graded_instance p K (fun _ : Option ζ => n)).mul (pow_preserves_graded_component _ h0 (n * (p ^ (n - 1) * k - finsupp_p_weight p a))) hm
  have e : ((n * (p ^ (n - 1) * k - finsupp_p_weight p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (finsupp_p_weight p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem evaluation_of_mapped_element {ζ : Type} (k : ℕ) (R : local_chart_data_theta_series_lie_algebra K n ζ) (hn : 0 < n) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : triplet_structure p (Option ζ) S) (y : triplet_structure p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (option_extension_map p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | degree_2 p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S)
      (teichm_ller_lift p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    truncate_map_ev (K := K) (dep := fun _ : Option ζ => n) x l
  have moller_character_formula : ev K _ x ((teichm_ller_lift p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := variable_filtration_witt_coefficient.witt_truncate_eq_iff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (triplet_structure.map (ev K (fun _ : Option ζ => n) x : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S)
      (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) * witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, ghost_map_commutes_with_ring_hom, map_mul, hu, frobenius_truncate_congruence_witt_vector_filtration_and_weighted_graded hn n (hu none), ← map_mul, hxy,
      show x none * y w * witt_partial_sum n (x none) = y w * (x none * witt_partial_sum n (x none)) by ring, map_mul,
      truncate_frobenius_times_teichmuller, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : spanning_communicator_condition fun _ : ζ => n, ev K _ x (ev K _ (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) *
      witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * finsupp_p_weight p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [ev_commutes_with_alg_hom_graded_ideal_witt_constructions, eval_congr_on_vars (z := triplet_structure.map (ev K (fun _ : Option ζ => n) x : local_chart_data_theta_series_lie_algebra K n (Option ζ) →+* S) (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K
      (some w) * witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      eval_teichmuller_scalar, ← pow_mul]
  rw [option_extension_map, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : finsupp_p_weight p a ≤ p ^ (n - 1) * k := padic_weight_upper_bound p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - finsupp_p_weight p a) + n * finsupp_p_weight p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, moller_character_formula, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem mapped_element_nonzero {ζ : Type} (k : ℕ) (R : local_chart_data_theta_series_lie_algebra K n ζ) (hn : 0 < n) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (h0 : R ≠ 0) :
    option_extension_map p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ)) :=
    ((algebraMap (local_chart_data_theta_series_lie_algebra K n ζ) (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ))).comp (algebraMap K (local_chart_data_theta_series_lie_algebra K n ζ))).toAlgebra
  haveI : CharP (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ))).injective p
  let φ : local_chart_data_theta_series_lie_algebra K n ζ →ₐ[K] FractionRing (local_chart_data_theta_series_lie_algebra K n ζ) :=
    { algebraMap (local_chart_data_theta_series_lie_algebra K n ζ) (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ)) with commutes' := fun _ => rfl }
  have h := evaluation_of_mapped_element p K n k R hn hR (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ))
    (fun o => o.elim 1 (triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n ζ →+* FractionRing (local_chart_data_theta_series_lie_algebra K n ζ)) (teichm_ller_lift p _ K)))
    (triplet_structure.map (φ : local_chart_data_theta_series_lie_algebra K n ζ →+* FractionRing (local_chart_data_theta_series_lie_algebra K n ζ)) (teichm_ller_lift p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← ev_commutes_with_alg_hom_graded_ideal_witt_constructions, ev_of_teichmuller] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (local_chart_data_theta_series_lie_algebra K n ζ) (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ)) R =
      algebraMap (local_chart_data_theta_series_lie_algebra K n ζ) (FractionRing (local_chart_data_theta_series_lie_algebra K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), bounded_height_framework.height_bound_implications.rational_point_def.option_extension_property_witt_vector_polynomial_idioms_2 p K n := by
  intro p _ K _ _ n
  unfold bounded_height_framework.height_bound_implications.rational_point_def.option_extension_property_witt_vector_polynomial_idioms_2
  intro ζ _ k R hn hR
  refine ⟨option_extension_map p K n k R, ?_, mapped_element_nonzero p K n k R hn hR, ?_⟩
  · have h := mem_frobenius_filter_weighted p K (map_to_filtration_membership p K n k R hn hR)
    rwa [weight_scaling_identity_witt_vector_filtration_and_weighted_graded p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact evaluation_of_mapped_element p K n k R hn hR S x y hxy

end bounded_height_framework.height_bound_implications.principal_element_conditions
