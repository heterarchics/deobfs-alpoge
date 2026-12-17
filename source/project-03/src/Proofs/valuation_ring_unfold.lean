import Proofs.galois_stabilizer_arithmetic
import Proofs.computable_function_closure
import Proofs.standard_etale_chart

open galois_stabilizer_arithmetic kz_exponential_property Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K F M M' : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev pair_to_fin2 (A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K) : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.X, A.grp, A.proper, A.integral⟩

variable {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {l r : ℕ} [Fact l.Prime]
end lattice_reindexing_linear_maps.galois_lattice_torsion

end
