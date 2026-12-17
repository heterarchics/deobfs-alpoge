module
public import Proofs.tower_bound_independence

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure.decomposition_data_divisor_weight_renamings

open MvPolynomial NumberField bounded_height_framework_2.height_bound_conjectures

abbrev variable_type_sum (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev extended_variable_type (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev affine_cover_data_vanishing_ideal_cone_geometry (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := variable_type_sum k n T ⊕ extended_variable_type k n T

def embed_var_index {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : affine_cover_data_vanishing_ideal_cone_geometry k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def var_polynomial {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (affine_cover_data_vanishing_ideal_cone_geometry k n T) ℤ :=
  Fin.cases 0 (fun j => X (embed_var_index n T j)) a

def lift_edge_polynomial {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    extended_variable_type k n T → MvPolynomial (affine_cover_data_vanishing_ideal_cone_geometry k n T) ℤ
  | .inl b => rename (embed_var_index n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + var_polynomial n T p.2

def eval_total_var {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : affine_cover_data_vanishing_ideal_cone_geometry k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - cons_zero_extend ρ p.2

def map_sum_to_total {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : variable_type_sum k n T → affine_cover_data_vanishing_ideal_cone_geometry k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def local_degree_weight {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : variable_type_sum k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end bounded_height_framework_2.height_bound_conjectures.uniform_filtration_lift_structure.decomposition_data_divisor_weight_renamings
