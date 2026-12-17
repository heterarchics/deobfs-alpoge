import Proofs.equiv_polynomial_axioms
import Proofs.noether_normalization

open MvPolynomial

namespace ideal_saturation_main_theorems.E
open prime_ideal_divisibility_tools

theorem implication_chain_main_implication_chain_5_4 : auxiliary_data_spectral_sl2_analytic → environment_bundle → nondegenerate_implies_isolated_zero := by
  intro o _ N d k J _ _ _ _ G hG c
  refine ⟨fun s e x hx => ?_, fun h => implies_alg_closed fun x x0 hx => ker_eval_power_saturation o.construct_jacket_instance hx fun e => ?_⟩
  · obtain ⟨ι, κ, h, a, b⟩ := s k (RingHom.id k) x ⟨hx.1, fun f hf =>
      (show gen G ≤ RingHom.ker (eval x) from Ideal.span_le.2 (Set.range_subset_iff.2 hx.2)) hf⟩
    have b : eval x h * eval x (det_update_col_def G ι κ) ≠ 0 := (map_mul (eval x) h _).symm.trans_ne b
    refine ⟨ι, κ, right_ne_zero_of_mul b, fun j => ?_⟩
    obtain ⟨q, p, z⟩ := evaluation_2 e x (fun i => (hG (ι i)).totalDegree_le) (hG j).totalDegree_le (a j) (left_ne_zero_of_mul b)
    exact ⟨q, fun i => ⟨p i, fun _ => trivial⟩, z⟩
  · obtain ⟨ι, κ, a, b⟩ := h e x ⟨x0, hx⟩
    exact ⟨ι, κ, a, fun j => (b j).imp fun _ => And.right⟩

end ideal_saturation_main_theorems.E
