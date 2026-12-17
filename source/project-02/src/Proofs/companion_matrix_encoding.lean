import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Proofs.complexity_bound_defs

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

def scaled_tower_exponent_bound (g k : ℕ) : ℕ := 16 * k * tower_exponent_bound_matrix_quadratic_forms g (16 * k)

def pair_to_nat_via_fin_equiv {g r : ℕ} (b : pair_of_fin_functions (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

end matrix_quadratic_forms

end

namespace multivariate_polynomial_homogeneous.computable_height_bounds.pairing_pattern_structure

open Finset Module

def bounded_rational_finite_set (B : ℕ) : Finset ℚ :=
  (range (2 * B + 1) ×ˢ range B).image fun z => (z.1 - B) / (z.2 + 1)

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def generalized_resultant_matrix (v : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := ∑ i, v i • (T i).map Int.cast

def bounded_vector_finite_set (B : ℕ) : Finset (Fin n → ℚ) := Fintype.piFinset fun _ =>
  bounded_rational_finite_set (n.factorial * (n * ((∑ i, ∑ j, ∑ k, (T i j k).natAbs) + B ^ 2) ^ 2) ^ n * B)

end multivariate_polynomial_homogeneous.computable_height_bounds.pairing_pattern_structure

section
open multivariate_polynomial_homogeneous.computable_height_bounds
namespace matrix_quadratic_forms.solution_search_encoding

open Finset Matrix

variable {s : ℕ} (f : Fin (s + 1) → ℤ)

def companion_matrix_solution_search_encoding : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ := fun i j =>
  if j = Fin.last s then f i else if i.1 = j.1 + 1 then 1 else 0

def short_element_data : Type := Algebra.adjoin ℚ {companion_matrix_solution_search_encoding f}

instance : CommRing (short_element_data f) :=
  { (inferInstance : Ring (Algebra.adjoin ℚ {companion_matrix_solution_search_encoding f})) with
    mul_comm := fun a b => Subtype.ext (Algebra.commute_of_mem_adjoin_singleton_of_commute b.2
      (Algebra.commute_of_mem_adjoin_self a.2).symm) }

instance : Algebra ℚ (short_element_data f) := inferInstanceAs (Algebra ℚ (Algebra.adjoin ℚ {companion_matrix_solution_search_encoding f}))

instance : DecidableEq (short_element_data f) := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

def punctured_nhdb_image_power : short_element_data f := ⟨companion_matrix_solution_search_encoding f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def polynomial_eval_set (Q : Finset ℚ) : Finset (short_element_data f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • punctured_nhdb_image_power f ^ i.1

def root_set_of_polynomial (B : ℕ) : Finset (short_element_data f) :=
  {r ∈ polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def preserved_under_relation (r x : short_element_data f) : short_element_data f := ∑ i, x.1 i 0 • r ^ i.1

def bounded_orbit_point {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → short_element_data f) :
    Prop :=
  (∀ x ∈ polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))),
    x = 0 ∨ x.1.det ≠ 0) ∧ #(root_set_of_polynomial f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H,
        P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : short_element_data f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → short_element_data f) :
    Decidable (bounded_orbit_point T H B κ) := by
  unfold bounded_orbit_point
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (short_element_data f)) (w : ι → ℕ) (z : ι →
    short_element_data f)

def weighted_sum_over_index_functions (k : ℕ) : ℚ :=
  (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, preserved_under_relation r (z (j r))).1 0 0

def equiv_structure (u : short_element_data f) : Prop :=
  let a := weighted_sum_over_index_functions Z w z
  let a' := weighted_sum_over_index_functions Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : short_element_data f) : Decidable (equiv_structure Z w z u) := by
  unfold equiv_structure
  infer_instance

def complexity_measure_of_matrix (x : short_element_data f) : ℕ :=
  (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def scaled_approximation_condition_solution_search_encoding (δ u : short_element_data f) : Prop :=
  equiv_structure Z w z (δ ^ ((s + 1) * (complexity_measure_of_matrix u * ∑ i, complexity_measure_of_matrix (z i))) * u)

instance (δ u : short_element_data f) : Decidable (scaled_approximation_condition_solution_search_encoding Z w z δ u) :=
  inferInstanceAs (Decidable (equiv_structure _ _ _ _))

end

variable (f) in
def mk_n_pair : ℕ :=
  (of fun i j : Fin (s + 1) => (companion_matrix_solution_search_encoding f ^ (i.1 + j.1)).trace).det.num.natAbs

def pigeonhole_element (Z : Finset (short_element_data f)) (v : Fin (s + 1) → Fin (mk_n_pair f + 1)) : short_element_data f :=
  let x := ∑ i, ((v i : ℕ) / mk_n_pair f : ℚ) • punctured_nhdb_image_power f ^ i.1
  if equiv_structure Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def commutation_or_special_condition {n : ℕ} (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ x y : short_element_data f) : Prop :=
  ∀ r ∈ Z, (∀ i, preserved_under_relation r (κ i) = κ i) → preserved_under_relation r x * y = x * preserved_under_relation r y ∨
    scaled_approximation_condition_solution_search_encoding Z (fun v => finFunctionFinEquiv v) (fun v =>
      preserved_under_relation r (pigeonhole_element Z v) - pigeonhole_element Z v) δ 1

instance {n : ℕ} (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ x y : short_element_data f) :
    Decidable (commutation_or_special_condition Z κ δ x y) := by
  unfold commutation_or_special_condition
  infer_instance

end matrix_quadratic_forms.solution_search_encoding

end

section
open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

open Finset Matrix multivariable_power_series_bounds

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def max_nonsingular_submatrix_rank {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ :=
  (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def sub_module_monotone_structure (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop :=
  ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (sub_module_monotone_structure q x y) := by
  unfold sub_module_monotone_structure
  infer_instance

variable {M : ℕ} (ζ : R) (y : pair_of_fin_functions (Fin g) M → R)

def indicator_map (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with sub_module_monotone_structure M (l + u) (pair_nat_to_int_cast r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((pair_nat_to_int_cast r).1 ⬝ᵥ q' -
    (pair_nat_to_int_cast r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def matrix_entry_family {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → pair_of_fin_functions (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (pair_nat_to_int_cast (μ j)).1 i) ∧ ∀ i i', ∑ j,
      (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (pair_nat_to_int_cast (μ j)).2) % M ^ 2).toNat)

def composite_hypothesis_on_root_and_rank : Prop :=
  let D := complexity_bound_B (bound_expression_g_M g M)
  let row_at_label := matrix_entry_family (g := g) (M := M) (D := D) (t := bound_expression_g_M g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : pair_of_fin_functions (Fin g) 4, ∃ b, sub_module_monotone_structure (M / 2) (pair_nat_to_int_cast b) ((M / 4) • pair_nat_to_int_cast a) ∧
      y b ≠ 0) ∧
      max_nonsingular_submatrix_rank (fun o : Option _ => o.elim (fun μ => ∏ j,
        ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) row_at_label) =
        max_nonsingular_submatrix_rank row_at_label

instance : Decidable (composite_hypothesis_on_root_and_rank ζ y) := by
  unfold composite_hypothesis_on_root_and_rank
  infer_instance

end matrix_quadratic_forms.solution_search_encoding

end
