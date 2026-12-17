import Proofs.irreducibility_framework
import Proofs.valuation_le_bounding

set_option autoImplicit false
namespace ideal_saturation_main_theorems
theorem two_hypotheses_imply_opaque_conclusion_ideal_saturation_main_theorems : auxiliary_data_spectral_sl2_analytic → irreducibility_data → valuation_bound_for_adjoin := by
  intro _ _ k K ι κ _ _ _ _ _ z w h
  obtain ⟨P, l, n, a, b⟩ := valuation_le_bounding.all z h
  refine ⟨P, l + 1, l.succ_pos, n, fun O o => ?_⟩
  have g : 1 ≤ derivation_approximation_framework.ht z O := le_max_left _ _
  have c : ∀ i, O.valuation (z i) ≤ derivation_approximation_framework.ht z O := fun i => le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i))
  have p : 0 < O.valuation (MvPolynomial.aeval z P) := zero_lt_iff.2 ((map_ne_zero _).2 n)
  refine le_trans ((le_div_iff₀' p).1 (max_le ((le_div_iff₀' p).2 ((mul_one _).trans_le (a O _ o g c))) (Finset.sup_le fun i _ => (le_div_iff₀' p).2 ?_))) (pow_le_pow_right₀ g l.le_succ)
  exact (map_mul _ _ _).ge.trans (b i O _ o g c)
end ideal_saturation_main_theorems
