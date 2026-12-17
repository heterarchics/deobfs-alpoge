module
public import Proofs.witt_vector_approximation_3
public import Proofs.frobenius_weighted_degree
public import Proofs.degree_shift_embedding
public import Proofs.witt_vector_evaluation_2
public import Proofs.weighted_degree_components
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra)

section weights

def finsupp_p_weight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) : ℤ := (p : ℤ) ^ v.1.2

theorem weight_scaled_by_constant {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem p_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : spanning_communicator_condition dep) :
    0 ≤ Finsupp.weight (finsupp_p_weight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [finsupp_p_weight, nsmul_eq_mul]; positivity

theorem p_weight_pos {ι : Type} {dep : ι → ℕ} {a : spanning_communicator_condition dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (finsupp_p_weight p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have boolean_component_weight := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • finsupp_p_weight p w := fun w _ => by
    simp only [finsupp_p_weight, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [finsupp_p_weight, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 boolean_component_weight
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem times_p_eq_weight {ι : Type} {n : ℕ} (hn : 0 < n) (a : spanning_communicator_condition fun _ : ι => n) :
    degree_2 p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (finsupp_p_weight p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [degree_2]
  | add a b ha hb => rw [total_degree_add, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [degree_2, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, dvd_map, finsupp_p_weight, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem weight_bound_from_coeff {ι : Type} {n : ℕ} (hn : 0 < n) {a : spanning_communicator_condition fun _ : ι => n} {c : ℕ}
    (h : degree_2 p 1 a ≤ c) : Finsupp.weight (finsupp_p_weight p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := times_p_eq_weight (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (finsupp_p_weight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem coeff_bound_from_weight {ι : Type} {n : ℕ} (hn : 0 < n) {a : spanning_communicator_condition fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (finsupp_p_weight p) a ≤ c * (p : ℤ) ^ (n - 1)) : degree_2 p 1 a ≤ c := by
  have h1 := times_p_eq_weight (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (finsupp_p_weight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem mem_filtration_from_weight_bound {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : local_chart_data_theta_series_lie_algebra K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (finsupp_p_weight p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c :=
  mem_closed_sublevel_iff.2 fun a ha => coeff_bound_from_weight hn ((valuation_weight_filtration.weight_filtration_mem_iff.1 hf a ha).trans hx)

end weights

section filter_ideal_mv_poly
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def filter_ideal_mv_poly : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem graded_valuation_monotone : Monotone (filter_ideal_mv_poly K wz ws).F := by
  intro x y hxy f hf b
  exact valuation_weight_filtration.weighted_flag_monotone wz (sub_le_sub_right hxy _) (hf b)

theorem constant_in_filtered_subring {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (filter_ideal_mv_poly K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem var_in_filtration_level (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (filter_ideal_mv_poly K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K wz).one
  · exact zero_mem _

end filter_ideal_mv_poly

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_map_constant {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : triplet_structure p ι B)
    (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : ev K dep (triplet_structure.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := ev_commutes_with_alg_hom_graded_ideal_witt_constructions (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem ev_monomial_one_eq_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : spanning_communicator_condition dep) :
    ev K dep (teichm_ller_lift p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := ev_of_teichmuller (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem ev_coeff_shifted_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : triplet_structure p ι B)
    (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (I : spanning_communicator_condition dep) :
    (ev K dep (triplet_structure.map (C : B →+* main_hypotheses_bundle_automorphic_transfer_framework_2 B dep) x + teichm_ller_lift p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [ev_add_eq_sum_D (triplet_structure.map C x) (teichm_ller_lift p dep B) R (s := insert I (distance_bound_for_approximants_probabilistic_independence_bounds p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [ev_map_constant, ev_monomial_one_eq_monomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ left_kernel_of_one_minus_eps
    rw [ev_map_constant, ev_monomial_one_eq_monomial, coeff_C_mul, coeff_monomial, if_neg left_kernel_of_one_minus_eps, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem ghost_component_verschiebung_property {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (main_hypotheses_bundle_automorphic_transfer_framework_2 R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : tree_node_tree_pullback_submodule dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (teichm_ller_lift p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (teichm_ller_lift p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (teichm_ller_lift p dep R l).coeff j = 0 := by simp [teichm_ller_lift, hj]
    rw [hc]
    exact zero_mem _

theorem ev_monomial_mem_filter {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : triplet_structure p ι S} {γ : ℤ} (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ γ (n - 1) (z l))
    (a : spanning_communicator_condition fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (finsupp_p_weight p) a) := by
  unfold ev
  refine Φ.valuation_filter_aeval_le hm hK (fun v => γ * finsupp_p_weight p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_scaled_by_constant]

end taylor

end bounded_height_framework.V.graded_valuation_witt_vectors.mv_polynomial_weighted_filtration
