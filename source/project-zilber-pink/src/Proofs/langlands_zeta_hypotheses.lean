import Proofs.prime_ideal_norm_bounds
import Proofs.galois_prime_count_error
import Proofs.langlands_conjectures_bundle

theorem prime_ideal_norm_bounds.h_implies (H : invariant_function_structure.lie_submodule_congruence_data) : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2 := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.is_dedekind_domain K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, prime_ideal_norm_bounds.good_index_implies_submatrix_isomorphism (invariant_function_structure.galois_prime_count_error_bound_for_two H)⟩
theorem prime_ideal_norm_bounds.both : zeta_frobenius_hypotheses.combined_hypotheses_zeta_frobenius_hypotheses_2 := prime_ideal_norm_bounds.h_implies invariant_function_structure.weighted_family.Langlands_conjectures_bundle_holds
