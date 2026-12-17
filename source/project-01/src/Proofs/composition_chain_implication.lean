import Proofs.matrix_gramian_commutator
import Proofs.near_unitary_convergence

namespace derivation_frame_existence.spectral_sl2_analytic
theorem theorem_composition_chain : matrix_embedding_properties_fock_space_operator_algebra_3 → coefficient_height_control → bounded_multilinear_analytic → inner_product_continuity := fun family_restrict_to_inl sl term_mul _ _ r _ h _ _ _ _ _ _ _ _ =>
  function_class_existence.matrix_content sl term_mul (fun Y i j => PiLp.norm_apply_le (to_int_finsupp Y) (i, j)) (fun Y Z => let ⟨a, b, c, d, _⟩ := (family_restrict_to_inl r).2 Y Z; ⟨a, b, c, d⟩) h
end derivation_frame_existence.spectral_sl2_analytic
