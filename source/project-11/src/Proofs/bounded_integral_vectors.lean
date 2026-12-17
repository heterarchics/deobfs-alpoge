import Proofs.diophantine_approximation_abstract
import Proofs.height_bound_trichotomy
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem nonzero_entry_of_nonzero_vector (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : no_proper_subsum_vanishes x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have kernel_nonzero : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) kernel_nonzero

omit [NumberField K] in
private theorem dot_product_nonzero_shifted (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : no_proper_subsum_vanishes x) (r : Fin (n + 1)) :
    unit_vector_matrix n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : unit_vector_matrix (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [unit_vector_matrix, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (nonzero_entry_of_nonzero_vector hn hx 0)
  | succ k =>
    have e : unit_vector_matrix (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [unit_vector_matrix, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact nonzero_entry_of_nonzero_vector hn hx _

private theorem bounded_integral_vectors_unit_matrix :
    bounded_integral_vectors (fun r j => ((1 : ℕ) : K) * unit_vector_matrix (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + sup_height_over_rows (unit_vector_matrix (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold unit_vector_matrix
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem main_propositional_implication_instance : abstract_diophantine_with_nonrepresentability := by
  intro G C₃ C₇ w_complexity hMin hMk h_transfer_4 hSP h_step_bound hSub n d t hn K _ _ hd x hs norm_sq_le_bound hA T h_infinite_place main_upper_bound_expression hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    nonzero_entry_of_nonzero_vector hn norm_sq_le_bound (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases trichotomy_linear_forms G C₃ C₇ (fun _ _ _ => 0) w_complexity hMin hMk h_transfer_4 hSP h_step_bound hn hd
      (unit_vector_matrix n) (fun _ => 1) (fun _ => Nat.one_pos) bounded_integral_vectors_unit_matrix (fun _ => by simp)
      T h_infinite_place main_upper_bound_expression hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (dot_product_nonzero_shifted hn hs norm_sq_le_bound r)
  · exact absurd norm_sq_le_bound (hSub n K U hU x hs hyU)
  · exact h

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
