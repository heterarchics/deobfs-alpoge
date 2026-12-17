import Proofs.flat_derivation_extension
import Proofs.moduli_field_invariant

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

open Module IntermediateField derivation_extension_lattice_reduction

def frame_degree_bound_conjecture : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F), frame_separates_derivations X →
  genus_2 k F + 2 ≤ 2 * finrank k⟮X.x⟯ F

def transcendental_rank_bound_conjecture : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k E] (_ : F →ₐ[k] E) (t : E), Transcendental k t →
    ∃ X : Frame k F, finrank k⟮X.x⟯ F ≤ finrank k⟮t⟯ E

def frame_transfer_conjecture : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω')
    (j : F →+* F'), compatible_field_extension i.toRingHom j → ∀ X : Frame Ω' F', frame_separates_derivations X

def quotient_etale_pderiv_vanishing : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  (∀ c, algebraMap Ω F c ∈ galois_invariant_subfield Ω F ↔ c ∈ finite_set_of_pullbacks Ω F) ∧ Submodule.span Ω (galois_invariant_subfield Ω F : Set F) = ⊤ ∧
  ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ galois_invariant_subfield Ω F) →
    (∀ c : ι → Ω, (∀ l, c l ∈ finite_set_of_pullbacks Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f

def ultraproduct_transfer_framework : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  ∀ (K : Type) [Field K] (i : Ω →+* K) (p : galois_invariant_subfield Ω F →+* K),
    (∀ (c : Ω) (f : galois_invariant_subfield Ω F), f.1 = algebraMap Ω F c → p f = i c) →
      ∃ j : F →+* K, (∀ c, j (algebraMap Ω F c) = i c) ∧ ∀ f : galois_invariant_subfield Ω F, j f.1 = p f

def height_approximation_main : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  ∃ t ∈ galois_invariant_subfield Ω F, Transcendental Ω t ∧ finrank Ω⟮t⟯ F ≤ 2 * g - 2

def transcendental_degree_lower_bound_conjecture : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], tensor_extension_data Ω F g n K →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    transcendental_extension_setup L t → ∀ (N : finite_intermediate_fields L t) (φ : K →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

def intermediate_field_transcendental_conjecture : Prop := ∀ g ≥ 3, ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g →
  ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℂ K], tensor_extension_data Ω F g (n + 1) K →
    ∃ (L : IntermediateField ℂ K) (t : K), Transcendental L t ∧ 0 < finrank L⟮t⟯ K ∧ finrank L⟮t⟯ K ≤ 2 * g - 2

structure main_prop_structure : Prop where
  def_X : conjecture_bundle_reduced_basis_valuation
  pairing : derivation_extension_and_trace
  derive : derivation_nondegeneracy
  standard_extension_exists_2 : standard_extension_exists
  ext : combined_properties_conjunction_derivation_extension_lattice_reduction
  basis_decomposition_implies_property : has_basis_decomposition
  complex_ext_aut_fixed_pts : complex_extension_automorphism_fixed_points
  sieve_swap_invariance : row_op_closed_property
  square : extension_frame_data
  trivial_aut_cond : trivial_automorphism_under_frame_condition
  descend : ramification_height
  intermediate_field_fixed_point : intermediate_field_finite_generation_and_fixed_point_property

def extended_scheme_implies_frame_degree_bound : Prop := main_prop_structure → frame_degree_bound_conjecture
def extended_scheme_implies_transcendental_rank_bound : Prop := main_prop_structure → transcendental_rank_bound_conjecture
def extended_scheme_implies_frame_transfer : Prop := main_prop_structure → frame_transfer_conjecture
def phi_property : Prop := main_prop_structure → frame_transfer_conjecture → quotient_etale_pderiv_vanishing
def rank_two_boundedness_prop : Prop := main_prop_structure → quotient_etale_pderiv_vanishing → ultraproduct_transfer_framework
def main_theorem_hypotheses_implies_weight_bound : Prop := main_prop_structure → frame_transfer_conjecture → quotient_etale_pderiv_vanishing → height_approximation_main
def long_chain_implies_transcendental_degree_lower_bound : Prop := main_prop_structure → height_bounded_by → frame_degree_bound_conjecture → transcendental_rank_bound_conjecture → frame_transfer_conjecture → quotient_etale_pderiv_vanishing → ultraproduct_transfer_framework → transcendental_degree_lower_bound_conjecture
def wittrig_weight_implies_intermediate_field_transcendental : Prop := main_prop_structure → quotient_etale_pderiv_vanishing → height_approximation_main → intermediate_field_transcendental_conjecture
def moduli_problem_main_implication : Prop := main_prop_structure → frame_transfer_conjecture → quotient_etale_pderiv_vanishing → moduli_field_extension_hypothesis

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
