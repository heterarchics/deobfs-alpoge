import Proofs.spectral_operator_sl2
import Proofs.operator_anticommutation_norm

set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem structural_identities_to_basis_transfer_continuity : structural_identities_prop → isomorphism_invariance_prop → basis_transfer_continuity_prop := by
  intro G_i_w_is_eval tr B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fr h_witness_77 j
  have T := fun t ht => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t ht) F.hodge_spectral (F.iso t ht) (fr t ht) h_witness_77).2.2.2.2.2.2.1 j
  have K := fun t ht => (G_i_w_is_eval (S t) (P t) (F.pack t ht).1).2.2.2.2
  refine completion_lipschitz_norm_bounds.matrix_content O P₀.σ (fun t => conjugate_operator (e t) (e' t) (P t).σ) _ (b₀ j) F.cont
    (fun s hs => ⟨_, sq_nonneg _, completion_lipschitz_norm_bounds.norm_bound_via_involution P₀.σ (P s).σ (e s) (e' s) (F.iso s hs).right (F.iso s hs).Q (K s hs).1⟩) fun s hs t ht => ?_
  obtain ⟨_, _, -, h1⟩ := (T t ht).1
  obtain ⟨_, h2, h3⟩ := (T s hs).2 _ (K s hs).2.1
  exact completion_lipschitz_norm_bounds.greedy_orthogonal_outside P₀.d P₀.σ F.hodge_spectral.1.h_antisymmetry h1 h2 h3

end ideal_saturation_main_theorems.spectral_sl2_analytic
