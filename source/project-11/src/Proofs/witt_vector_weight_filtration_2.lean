import Proofs.witt_vector_evaluation_3
import Proofs.graded_ideal_witt_constructions
import Proofs.witt_vector_variables
import Auxiliary.witt_teichmuller_twist
import Auxiliary.mv_poly_weight_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.graded_valuation_witt_vectors
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weight_filtration

section Weight
variable (p : ℕ)

def weight_of_element {ι : Type} {dep : ι → ℕ} (a : grid_index_type dep) : ℤ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => (p : ℤ) ^ v.1.2) a

theorem weight_additive_witt_vector_weighted_filtration {ι : Type} {dep : ι → ℕ} (a b : grid_index_type dep) :
    weight_of_element p (a + b) = weight_of_element p a + weight_of_element p b := map_add _ _ _

theorem weight_zero_witt_vector_weighted_filtration {ι : Type} {dep : ι → ℕ} : weight_of_element p (0 : grid_index_type dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem p_pow_relation {ι : Type} (n : ℕ) (a : grid_index_type fun _ : ι => n) :
    field_extension_degree p 1 a * (p : ℝ) ^ n = p * (weight_of_element p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [field_extension_degree, weight_of_element, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, monomial_weight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem valuation_le_iff_scaled_le {ι : Type} {n : ℕ} (hn : 0 < n) (a : grid_index_type fun _ : ι => n) (k : ℝ) :
    field_extension_degree p 1 a ≤ k ↔ (weight_of_element p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := p_pow_relation p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (weight_of_element p a : ℝ) = field_extension_degree p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 := by
  classical
  rw [mem_closed_sublevel_iff]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def filtered_subgroup_witt_vector_weighted_filtration (x : ℤ) : AddSubgroup (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * field_extension_degree p 1 J) ∧
    (x < weight_of_element p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem constant_in_filtered_subgroup {h : computable_with_exp_bound K fun _ : Φ => n} (hh : h ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ filtered_subgroup_witt_vector_weighted_filtration p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · rw [coeff_C]
    split_ifs with ha
    · subst left_kernel_of_one_minus_eps ha
      refine ⟨by simpa [field_extension_degree] using hh, fun h => ?_⟩
      rw [weight_zero_witt_vector_weighted_filtration] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mapped_polynomial_in_filtered_class {P : computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * field_extension_degree p 1 J)) :
    (MvPolynomial.map C P : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ filtered_subgroup_witt_vector_weighted_filtration p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [weight_zero_witt_vector_weighted_filtration]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem constant_variable_in_filtered_class (v : tree_node_tree_pullback_submodule fun _ : ι => n) :
    (C (X v) : computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ filtered_subgroup_witt_vector_weighted_filtration p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with left_kernel_of_one_minus_eps
  · subst left_kernel_of_one_minus_eps
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [field_extension_degree] using C_mem p (1 : K),
        fun h => absurd h (by subst ha; simp [weight_of_element, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def filtration_is_ring_filter : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := filtered_subgroup_witt_vector_weighted_filtration p n N
  one := by simpa using constant_in_filtered_subgroup (ι := ι) (κ := κ) (N := N) (C_mem p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have left_kernel_of_one_minus_eps := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← weighted_sum_additive_in_finsupp, left_kernel_of_one_minus_eps] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, weight_additive_witt_vector_weighted_filtration] at h
      rcases lt_or_ge x (weight_of_element p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem filtration_monotone_witt_vector_weighted_filtration : Monotone (filtration_is_ring_filter (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebra_map_in_filtration_zero_weight_filtration (c : K) :
    algebraMap K (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (filtration_is_ring_filter p n N).F 0 := by
  have : algebraMap K (computable_with_exp_bound (computable_with_exp_bound (computable_with_exp_bound K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact constant_in_filtered_subgroup (C_mem p c) le_rfl

theorem pow_mem_f_zero {S : Type} [CommRing S] (Ψ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

end weight_filtration
end multivariate_polynomial_homogeneous.witt_vector_height_assembly.graded_valuation_witt_vectors
