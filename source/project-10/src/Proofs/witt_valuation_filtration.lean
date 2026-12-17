module
public import Proofs.witt_filtration_axioms
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section f_is_additive
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem valuation_monotone_witt_vector_valuation_filtration_2 : Monotone (witt_filter_submodule p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_closed_sublevel_iff.2 fun d hd => (mem_closed_sublevel_iff.1 hQ d hd).trans hab

theorem algebraMap_in_valuation_zero (c : K) : algebraMap K S c ∈ witt_filter_submodule p K n x 0 := by
  classical
  refine ⟨C c, mem_closed_sublevel_iff.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [dual_vector_sum_formula]
    · exact absurd rfl hd
  · simp

theorem one_in_filtration_zero_filtration_submodule_properties : (1 : S) ∈ witt_filter_submodule p K n x 0 := by
  simpa using algebraMap_in_valuation_zero p K n x 1

theorem valuation_set_mul_closure {a b : ℝ} {y z : S} (hy : y ∈ witt_filter_submodule p K n x a) (hz : z ∈ witt_filter_submodule p K n x b) :
    y * z ∈ witt_filter_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR, by simp⟩

theorem valuation_set_pow_closure {a : ℝ} {y : S} (hy : y ∈ witt_filter_submodule p K n x a) (e : ℕ) :
    y ^ e ∈ witt_filter_submodule p K n x (e * a) := by
  induction e with
  | zero => simpa using one_in_filtration_zero_filtration_submodule_properties p K n x
  | succ e ih =>
    have h := valuation_set_mul_closure p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem aeval_valuation_bound_witt_vector_valuation_filtration_2 {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ witt_filter_submodule p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ witt_filter_submodule p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (valuation_monotone_witt_vector_valuation_filtration_2 p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ witt_filter_submodule p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_in_filtration_zero_filtration_submodule_properties p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact valuation_set_mul_closure p K n x (valuation_set_pow_closure p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem variable_in_valuation_set (v : tree_node_tree_pullback_submodule fun _ : η => n) : (X v : computable_with_exp_bound K fun _ : η => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 (monomial_weight p v) :=
  mem_closed_sublevel_iff.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [dual_vector_sum_formula, Finsupp.weight_single]

theorem ghost_component_valuation (l : η) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, variable_in_valuation_set p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem integer_witt_vector_valuation (m : ℤ) : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact algebraMap_in_valuation_zero p K n x _

def valuation_add_subgroup_witt_vector_valuation_filtration_2 : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S where
  F z := (witt_filter_submodule p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_in_filtration_zero_filtration_submodule_properties p K n x
  mul := fun ha hb => by
    have h := valuation_set_mul_closure p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem valuation_iff_filtration_mem {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c a ↔ valuation_weight_filtration.coeff_in_filter_scaled (valuation_add_subgroup_witt_vector_valuation_filtration_2 p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end f_is_additive

theorem witt_vector_ideal_instance : witt_filtration_axioms_witt_vector_valuation_filtration_2 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨valuation_monotone_witt_vector_valuation_filtration_2 p K n x, one_in_filtration_zero_filtration_submodule_properties p K n x, fun a b y z => valuation_set_mul_closure p K n x,
    ghost_component_valuation p K n x, integer_witt_vector_valuation p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (valuation_iff_filtration_mem p K n x hn).1 ha
      have hb' := (valuation_iff_filtration_mem p K n x hn).1 hb
      exact ⟨(valuation_iff_filtration_mem p K n x hn).2 (ha'.add hb'), (valuation_iff_filtration_mem p K n x hn).2 ha'.tag_negate⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (valuation_iff_filtration_mem p K n x hn).1 ha
      have hb' := (valuation_iff_filtration_mem p K n x hn).1 hb
      exact (valuation_iff_filtration_mem p K n x hn).2 ((ha'.mul hb').approx_eq_gamma (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine aeval_valuation_bound_witt_vector_valuation_filtration_2 p K n x (fun v : tree_node_tree_pullback_submodule fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * monomial_weight p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : η' => n => (c : ℝ) * monomial_weight p v) d = c * dual_vector_sum_formula p 1 d := by
        rw [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hQ d hd) (Nat.cast_nonneg c)

end bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization
