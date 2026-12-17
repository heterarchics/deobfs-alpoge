module
public import Proofs.height_bound_definitions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def valuation_submultiplicativity_prop : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (a x : Fin (n + 1) → K), (∀ i, a i ≠ 0) →
    0 ≤ degree_weight_finsupp a ∧ degree_weight_finsupp x ≤ degree_weight_finsupp (fun i => a i * x i) + n * degree_weight_finsupp a

def add_n_to_triple_arg (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ := A n d t + n

theorem add_n_preserves_property {A : ℕ → ℕ → ℕ → ℕ} (hN : computable_bound_family A) (hC : valuation_submultiplicativity_prop) (hB : height_basic_inequalities) :
    uniform_height_bound_height_and_lattice_definitions_4 (add_n_to_triple_arg A) := by
  intro n d t hn K _ _ hd a x ha hsum norm_sq_le_bound
  obtain ⟨ha0, hx⟩ := hC K n a x ha
  have key := hN n d t hn K hd (fun i => a i * x i) hsum norm_sq_le_bound
  obtain ⟨_, hAD⟩ := hB.1 K 0 (fun _ => 0)
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [height_bound_alpha] at hAD; linarith
  have hcast : (add_n_to_triple_arg A n d t : ℝ) = (A n d t : ℝ) + n := by simp only [add_n_to_triple_arg]; push_cast; ring
  rw [hcast]
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A n d t := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + degree_weight_finsupp a) := mul_le_mul_of_nonneg_left (by linarith) h_poly_coeff_nonneg
  have h2 : (n : ℝ) * degree_weight_finsupp a ≤ (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + degree_weight_finsupp a) :=
    mul_le_mul_of_nonneg_left (by linarith) quadratic_form_real_part_nonnegativity
  have e1 : ((A n d t : ℝ) + n) * (1 + Real.log |(discr K : ℝ)| + degree_weight_finsupp a) =
      (A n d t : ℝ) * (1 + Real.log |(discr K : ℝ)| + degree_weight_finsupp a) + (n : ℝ) * (1 + Real.log |(discr K : ℝ)| + degree_weight_finsupp a) := by
    ring
  rw [e1]
  linarith

theorem conclusion_under_hypotheses (h : exists_computable_bound_height_and_lattice_definitions) (hC : valuation_submultiplicativity_prop) (hB : height_basic_inequalities) : computable_height_bound_height_and_lattice_definitions_3 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨fun p => A p + p.1, Primrec.nat_add.to_comp.comp hA Computable.fst,
    add_n_preserves_property hW hC hB⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
