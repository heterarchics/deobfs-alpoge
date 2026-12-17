import Proofs.witt_vector_filtration_5
import Proofs.filtered_submodule_aeval
import Auxiliary.witt_teichmuller_twist

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

variable (p K n x) in
theorem valuation_monotone_witt_vector_valuation_filtration_2 : Monotone (witt_vector_weight_submodule p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 hQ d hd).trans hab

variable (p n x) in
theorem algebraMap_mem_valuation (c : K) : algebraMap K S c ∈ witt_vector_weight_submodule p K n x 0 := by
  classical
  refine ⟨MvPolynomial.C c, mem_closed_sublevel_iff.2 fun d hd => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  obtain rfl : 0 = d := by by_contra h; simp [h] at hd
  simp [field_extension_degree]

variable (p K n x) in
theorem one_mem_valuation : (1 : S) ∈ witt_vector_weight_submodule p K n x 0 := by
  simpa using algebraMap_mem_valuation p n x (1 : K)

theorem mul_mem_valuation {a b : ℝ} {y z : S} (hy : y ∈ witt_vector_weight_submodule p K n x a)
    (hz : z ∈ witt_vector_weight_submodule p K n x b) : y * z ∈ witt_vector_weight_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR, by simp⟩

theorem pow_mem_valuation_valuation_filtration_witt_vectors {a : ℝ} {y : S} (hy : y ∈ witt_vector_weight_submodule p K n x a) (e : ℕ) :
    y ^ e ∈ witt_vector_weight_submodule p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_valuation p K n x
  | succ e ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact mul_mem_valuation ih hy

theorem int_mul_mem_valuation (m : ℤ) {k : ℝ} {y : S} (hy : y ∈ witt_vector_weight_submodule p K n x k) :
    (m : S) * y ∈ witt_vector_weight_submodule p K n x k := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m

theorem aeval_mem_valuation {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ witt_vector_weight_submodule p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    MvPolynomial.aeval g P ∈ witt_vector_weight_submodule p K n x k :=
  multivariate_polynomial_homogeneous.aeval_weighted_filtration.aeval_in_filtered_submodule_aeval_weighted_filtration _ (valuation_monotone_witt_vector_valuation_filtration_2 p K n x) (one_mem_valuation p K n x)
    (fun _ _ _ _ => mul_mem_valuation) u g hg P k hP

variable (p K) in
theorem monomial_in_weighted_set_height_and_lattice_definitions (v : tree_node_tree_pullback_submodule fun _ : η => n) :
    (MvPolynomial.X v : computable_with_exp_bound K fun _ : η => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 (monomial_weight p v) :=
  mem_closed_sublevel_iff.2 fun d hd => by
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
    simp [hd, field_extension_degree, Finsupp.weight_single]

variable (K x) in
theorem coeff_in_finite_support_ideal (v : tree_node_tree_pullback_submodule fun _ : η => n) :
    (x v.1.1).coeff v.1.2 ∈ witt_vector_weight_submodule p K n x (monomial_weight p v) :=
  ⟨MvPolynomial.X v, monomial_in_weighted_set_height_and_lattice_definitions p K v, by simp [ev]⟩

variable (K n x) in
theorem one_in_finite_support_ideal (l : η) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact coeff_in_finite_support_ideal K x ⟨(l, j), hj⟩

variable (K n x) in
theorem zero_in_finite_support_ideal (m : ℤ) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul,
    zero_div]
  exact algebraMap_mem_valuation p n x _

variable (p K n x) in
private def finite_support_subgroup_def : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S where
  F z := (witt_vector_weight_submodule p K n x (z / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_valuation p K n x
  mul ha hb := by simpa [add_div] using mul_mem_valuation ha hb

private theorem finite_support_iff_subgroup_level {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a ↔ valuation_weight_filtration.coeff_in_filter_scaled (finite_support_subgroup_def p K n x) c (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key (j : ℕ) : (c : ℝ) * p ^ (j + 1) / p ^ n = ((c * p ^ j : ℤ) : ℝ) / p ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    field_simp
    push_cast
    ring
  refine forall_congr' fun j => ?_
  rw [key]
  exact ⟨fun h hj => h (by omega), fun h hj => h (by omega)⟩

omit [Fact p.Prime] in
private theorem witt_coefficient_membership_valuation_filtration_witt_vectors.divisibility_base_case {c : ℝ} {a : WittVector p S}
    (h : 0 < n → witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a :=
  fun j hj => h (by omega) j hj

section CharP

variable [CharP K p]

theorem witt_coefficient_membership_valuation_filtration_witt_vectors.add {c : ℕ} {a b : WittVector p S} (ha : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a)
    (hb : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c b) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (a + b) :=
  .divisibility_base_case fun hn => (finite_support_iff_subgroup_level hn).2
    (((finite_support_iff_subgroup_level hn).1 ha).add ((finite_support_iff_subgroup_level hn).1 hb))

theorem witt_coefficient_membership_valuation_filtration_witt_vectors.tag_negate {c : ℕ} {a : WittVector p S} (ha : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a) :
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (-a) :=
  .divisibility_base_case fun hn => (finite_support_iff_subgroup_level hn).2 ((finite_support_iff_subgroup_level hn).1 ha).tag_negate

theorem witt_coefficient_membership_valuation_filtration_witt_vectors.mul {c c' : ℕ} {a b : WittVector p S} (ha : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a)
    (hb : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' b) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x (c + c' : ℕ) (a * b) :=
  .divisibility_base_case fun hn => (finite_support_iff_subgroup_level hn).2
    ((((finite_support_iff_subgroup_level hn).1 ha).mul ((finite_support_iff_subgroup_level hn).1 hb)).approx_eq_gamma (by push_cast; rfl))

theorem norm_inequality_finite_support {η' : Type} {y : η' → WittVector p S} {c : ℕ}
    (hy : ∀ l, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (y l)) (k : ℝ) :
    witt_vector_weight_submodule p K n y k ≤ witt_vector_weight_submodule p K n x (c * k) := by
  rintro _ ⟨Q, hQ, rfl⟩
  refine aeval_mem_valuation (fun v : tree_node_tree_pullback_submodule fun _ : η' => n => (y v.1.1).coeff v.1.2)
    (fun v => c * monomial_weight p v) (fun v => ?_) Q fun d hd => ?_
  · simpa [mul_div_assoc, monomial_weight] using hy v.1.1 v.1.2 v.2
  · have hw : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : η' => n => (c : ℝ) * monomial_weight p v) d =
        c * field_extension_degree p 1 d := by
      simp [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    rw [hw]
    exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hQ d hd) c.cast_nonneg

end CharP

theorem witt_vector_property_placeholder : witt_filter_properties := fun p _ K _ _ n _ _ _ _ x =>
  ⟨valuation_monotone_witt_vector_valuation_filtration_2 p K n x, one_mem_valuation p K n x, fun _ _ _ _ => mul_mem_valuation,
    one_in_finite_support_ideal K n x, zero_in_finite_support_ideal K n x, fun _ _ _ ha hb => ⟨ha.add hb, ha.tag_negate⟩,
    fun _ _ _ _ => witt_coefficient_membership_valuation_filtration_witt_vectors.mul, fun _ _ _ k hy => norm_inequality_finite_support hy k⟩

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
