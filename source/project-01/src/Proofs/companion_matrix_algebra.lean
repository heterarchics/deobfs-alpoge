import Proofs.rational_grid_height

namespace matrix_quadratic_forms_2.solution_search_encoding

open Finset Matrix rational_grid_height_bounds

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

def exists_root_extending_independent_tuple : short_element_data f := ⟨companion_matrix_solution_search_encoding f, Algebra.self_mem_adjoin_singleton ℚ _⟩

def polynomial_eval_set (Q : Finset ℚ) : Finset (short_element_data f) :=
  (Fintype.piFinset fun _ : Fin (s + 1) => Q).image fun v => ∑ i, v i • exists_root_extending_independent_tuple f ^ i.1

def root_set (B : ℕ) : Finset (short_element_data f) := {r ∈ polynomial_eval_set f (rational_grid B) | r ^ (s + 1) = ∑ i, f i • r ^ i.1}

variable {f}

def alt_preserves_relation (r x : short_element_data f) : short_element_data f := ∑ i, x.1 i 0 • r ^ i.1

def bounded_orbit_point {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → short_element_data f) : Prop :=
  (∀ x ∈ polynomial_eval_set f (rational_grid ((2 * (∑ i, (f i).natAbs + 1)) ^ (s + 1))), x = 0 ∨ x.1.det ≠ 0) ∧ #(root_set f B) = s + 1 ∧
    ((∃ i, κ i ≠ 0) ∧ ∀ i j, κ i * κ j = ∑ k, T i k j • κ k) ∧
      ∀ d ∈ range (H + 1), ∀ P ∈ Fintype.piFinset fun _ : Fin (d + 1) => Icc (-H : ℤ) H, P (Fin.last d) ≠ 0 →
        ∃ r ∈ Fintype.piFinset fun _ : Fin d => polynomial_eval_set f (rational_grid B), ∀ j ∈ range (d + 1),
          ((∑ i, P i * j ^ i.1 : ℤ) : short_element_data f) = P (Fin.last d) * ∏ i, (j - r i)

instance {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H B : ℕ) (κ : Fin n → short_element_data f) :
    Decidable (bounded_orbit_point T H B κ) := by
  unfold bounded_orbit_point
  infer_instance

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : Finset (short_element_data f)) (w : ι → ℕ) (z : ι → short_element_data f)

def matrix_power_coefficient (k : ℕ) : ℚ := (∑ j : Z → ι with ∑ r, w (j r) = k, ∏ r : Z, alt_preserves_relation r (z (j r))).1 0 0

def equiv_structure (u : short_element_data f) : Prop :=
  let a := matrix_power_coefficient Z w z
  let a' := matrix_power_coefficient Z (fun o : Option ι => o.elim 0 (w · + 1)) fun o => o.elim u z
  let I := range (#Z * (univ.sup w + 1) + 1)
  let Q : ℚ := ∏ k ∈ I, (a k).den * (a' k).den
  (∃ i, z i ≠ 0) ∧ ∀ k ∈ I, (I.gcd fun l => (Q * a l).num) ∣ (Q * a' k).num

instance (u : short_element_data f) : Decidable (equiv_structure Z w z u) := by
  unfold equiv_structure
  infer_instance

def size (x : short_element_data f) : ℕ := (∑ i, ∑ j, (x.1 i j).den).factorial ^ (s + 1) * (x.1.det.num.natAbs + 1)

def scaled_integrality_condition (δ u : short_element_data f) : Prop := equiv_structure Z w z (δ ^ ((s + 1) * (size u * ∑ i, size (z i))) * u)

instance (δ u : short_element_data f) : Decidable (scaled_integrality_condition Z w z δ u) := inferInstanceAs (Decidable (equiv_structure _ _ _ _))

end

variable (f) in
def mk_n_pair : ℕ := (of fun i j : Fin (s + 1) => (companion_matrix_solution_search_encoding f ^ (i.1 + j.1)).trace).det.num.natAbs

def pigeonhole_element (Z : Finset (short_element_data f)) (v : Fin (s + 1) → Fin (mk_n_pair f + 1)) : short_element_data f :=
  let x := ∑ i, ((v i : ℕ) / mk_n_pair f : ℚ) • exists_root_extending_independent_tuple f ^ i.1
  if equiv_structure Z (fun _ : Unit => 0) (fun _ => 1) x then x else 0

def commutator_or_integrality {n : ℕ} (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ x y : short_element_data f) : Prop :=
  ∀ r ∈ Z, (∀ i, alt_preserves_relation r (κ i) = κ i) → alt_preserves_relation r x * y = x * alt_preserves_relation r y ∨
    scaled_integrality_condition Z (fun v => finFunctionFinEquiv v) (fun v => alt_preserves_relation r (pigeonhole_element Z v) - pigeonhole_element Z v) δ 1

instance {n : ℕ} (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ x y : short_element_data f) :
    Decidable (commutator_or_integrality Z κ δ x y) := by
  unfold commutator_or_integrality
  infer_instance

end matrix_quadratic_forms_2.solution_search_encoding
