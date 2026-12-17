import Proofs.valuation_ratio_axioms
import Proofs.jacobian_witt_relations

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_ratio_properties

abbrev frame_data_structure_height_bound_existence (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def frame_data_structure_height_bound_existence.finsupp_of_map (f : frame_data_structure_height_bound_existence B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def frame_data_structure_height_bound_existence.shift (f : frame_data_structure_height_bound_existence B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def frame_data_structure_height_bound_existence.degree_bound_valuation_ratio_properties (l c W : ℕ) (f : frame_data_structure_height_bound_existence B s A) : ℕ :=
  if f.2.1 = 0 then (if f.finsupp_of_map = 0 then 0 else min (l + c + ∑ i, (f.finsupp_of_map i).natAbs) W)
  else W

abbrev indexed_family_type (γ Φ B : Type) (s A : ℕ) :=
  number_field_height_closure.polynomial_system_data γ (Fin s ⊕ frame_data_structure_height_bound_existence B s A × Bool) (Φ ⊕ Unit ⊕ Fin s)
    (Option (Fin s)) (frame_data_structure_height_bound_existence B s A)

end multivariate_polynomial_homogeneous.valuation_ratio_properties

end
