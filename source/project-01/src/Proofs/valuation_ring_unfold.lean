import Proofs.galois_stabilizer_arithmetic
import Proofs.computable_function_closure
import Proofs.standard_etale_chart

open galois_stabilizer_arithmetic axiom_bundle Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K F M M' : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}

abbrev embed_real_vector (A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K) : proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.X, A.grp, A.proper, A.integral⟩

variable {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {l r : ℕ} [Fact l.Prime]
end lattice_reindexing_linear_maps.finite_cover_structure

end
