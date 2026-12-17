import Proofs.hensel_lifting_filtration
import Proofs.frobenius_lift_filtration
import Proofs.degree_shift_injectivity
import Proofs.witt_vector_evaluation_3
import Proofs.graded_ideal_witt_constructions
import Auxiliary.witt_teichmuller_twist

noncomputable section

namespace multivariate_polynomial_homogeneous.hensel_lifting_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section weight_of_element

def weight_of_element (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem p_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) :
    0 ≤ Finsupp.weight (weight_of_element p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [weight_of_element, nsmul_eq_mul]; positivity

theorem weight_positive_hensel_lifting_filtration {ι : Type} {dep : ι → ℕ} {a : grid_index_type dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (weight_of_element p) a := by
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) boolean_component_weight)
  · simp only [weight_of_element, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 boolean_component_weight)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [weight_of_element, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem weight_eq_sum_coeff {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : grid_index_type dep) : Finsupp.weight (weight_of_element p) J = ∑ l, (level_weight p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [level_weight]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [level_weight, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [level_weight, weight_of_element, Finsupp.weight_single]
    · intro l _ hl
      simp [level_weight, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem p_pow_relation {ι : Type} (n : ℕ) (a : grid_index_type fun _ : ι => n) :
    field_extension_degree p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (weight_of_element p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, weight_of_element, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, monomial_weight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem valuation_le_iff_scaled_le {ι : Type} {n : ℕ} (hn : 0 < n) (a : grid_index_type fun _ : ι => n) (k : ℝ) :
    field_extension_degree p 1 a ≤ k ↔ (Finsupp.weight (weight_of_element p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (weight_of_element p) a : ℝ) = field_extension_degree p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← p_pow_relation, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem filtration_membership_from_weight_bound {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : number_field_height_closure.witt_polynomial_ring K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K (weight_of_element p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 c := by
  refine mem_closed_sublevel_iff.2 fun a ha => (valuation_le_iff_scaled_le hn a c).2 ?_
  exact_mod_cast (valuation_weight_filtration.weight_filtration_mem_iff.1 hf a ha).trans hx

end weight_of_element

section filtration_from_ball
variable {σ S : Type} [CommRing S]

def filtration_from_ball (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) (w : (σ →₀ ℕ) →+ ℤ) : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem graded_valuation_membership_iff {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (filtration_from_ball Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem transformed_filter_monotone {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (filtration_from_ball Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((graded_valuation_membership_iff.1 hP) J)

theorem transformed_filter_membership {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (filtration_from_ball Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem transformed_filter_contains_scaled_element {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (filtration_from_ball Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end filtration_from_ball

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem witt_vector_equiv_truncate {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    number_field_height_closure.witt_vector_prefix_eq n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem ev_map_C_commute {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : witt_vector_family p ι S) (Q : computable_with_exp_bound K dep) :
    ev K dep (witt_vector_family.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_commute (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem ev_monomial_identity {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : grid_index_type dep) : ev K dep (teichm_ller_lift p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := ev_teichmuller_id (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem ev_coeff_shifted {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : witt_vector_family p ι B) (R : computable_with_exp_bound K dep) (I : grid_index_type dep) :
    (ev K dep (witt_vector_family.map (C : B →+* computable_with_exp_bound B dep) x + teichm_ller_lift p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [truncated_binomial_matrix (witt_vector_family.map C x) (teichm_ller_lift p dep B) R (s := insert I (frobenius_composition p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [ev_map_C_commute, ev_monomial_identity, coeff_C_mul]
  · intro J _ left_kernel_of_one_minus_eps
    simp [ev_map_C_commute, ev_monomial_identity, coeff_C_mul, coeff_monomial, left_kernel_of_one_minus_eps]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem indicator_divisibility {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : tree_node_tree_pullback_submodule dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (teichm_ller_lift p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [teichm_ller_lift, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [teichm_ller_lift, hj]

omit [Fact p.Prime] in
theorem eval_monomial_in_filter {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : witt_vector_family p ι S} {γ : ℤ}
    (hz : ∀ l, valuation_weight_filtration.coeff_in_filter_scaled Φ γ (n - 1) (z l)) (a : grid_index_type fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (weight_of_element p) a) := by
  refine Φ.aeval_in_filtered_ring_bounded_weight hm hK (fun v => γ * weight_of_element p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end multivariate_polynomial_homogeneous.hensel_lifting_filtration
