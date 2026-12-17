import Proofs.valuation_approximation_uniform

namespace bounded_height_framework.reduced_basis_valuation

def frame_extension_property : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
  (t : Ω), transcendental_extension_setup L t → ∀ X : Frame Ω F, ∃ C : derivation_interpolation_data L F t, C.X = X

def frame_basis_decomposition_statement : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω), transcendental_extension_setup L t → 2 ≤ genus_2 Ω F → ∀ (X : Frame Ω F) (b : ring_hom_data L t),
    ∃ (S : galois_frame_structure L) (M : reduction_problem_data Ω F S), full_reduction_structure_axioms X b.1 M ∧ S.degree_parity_condition ∧ S.group_action_transitive

def coordinate_jacobian_bound : Prop := uniform_property_across_extensions fun _ _ _ _ _ _ _ _ _ _ C => admissible_norm (C.ν 1) (C.X.R 1 0) ∧
  volume_of_submodule (C.ν 1) (C.X.R 1 0) = C.la ∧ ∀ n ≥ (1 : ℤ), volume_of_submodule (C.ν n) (C.X.R n 0) =
    (6 * n ^ 2 - 6 * n + 1) * volume_of_submodule (C.ν 1) (C.X.R 1 0) - n * (n - 1) / 2 * C.ultrametric_delta_infimum

namespace diophantine_approximation_bounds

def push_coefficient_bound_condition : Prop := frame_valuation_uniform_property fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ x, M.sp x ∉ S.count_in_N → ∀ k ≥ (1 : ℤ),
  ∀ y ∈ S.poly_degree_bound_structure 1 (M.push (Finsupp.single x k)),
    ∃ q ∈ X.R 1 (Finsupp.single x k), (∀ i, M.minimal_bound_implies_main X 1 i q ≤ 1) ∧ M.scaled_reduction X 1 q = y

def base_nonzero_condition : Prop := uniform_property_across_extensions fun _ _ _ _ _ _ _ _ _ _ C => admissible_norm (C.ν 1) (C.X.R 1 0)

end diophantine_approximation_bounds

end bounded_height_framework.reduced_basis_valuation
