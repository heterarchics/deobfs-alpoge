import Proofs.bilinear_form_box_bounds
import Proofs.metric_scale_bounds
import Proofs.log_weighted_summability

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

abbrev product_lattice_type (A : masking_structure) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.filter_add_step ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit

instance (A : masking_structure) : IsModularLattice (product_lattice_type A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : masking_structure}

def delta_object (S : A.M.Sub Unit) : product_lattice_type A := (S, fun ℓ => A.B.conjugate_tau ℓ S)

namespace product_lattice_type

def index (a : product_lattice_type A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.filter_add_step ℓ).T.rel (A.B.conjugate_tau ℓ a.1) (a.2 ℓ)

structure good_function_structure_probabilistic_independence_bounds (a : product_lattice_type A) : Prop where
  word : A.sub_module_closure_inductive a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.conjugate_tau ℓ a.1
  fin : log_weighted_summability (index a)

end product_lattice_type

def conv_sub_convolution (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : product_lattice_type A :=
  ideal_norm_height_bounds.conv r (fun j => delta_object (Y j)) (fun j => delta_object (Z j)) i

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.modular_lattice_convolution
