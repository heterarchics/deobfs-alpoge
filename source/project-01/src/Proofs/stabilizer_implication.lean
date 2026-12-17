import Proofs.definable_valuation_fields
import Proofs.valuation_injectivity_finiteness
set_option autoImplicit false

namespace derivation_frame_existence
open MvPolynomial
theorem implication_chain_derivation_frame_existence_3 : subst_operational_identities → adelic_transcendence_setup → finite_stabilizer_homogeneous := fun pointwise_subset_of_family_eq sh n d L _ F d3 ho sum_is_type_fn => valuation_avoidance_and_finiteness.fin fun Γ i j h inj => by
  obtain ⟨Ω, _, π, O, c, o⟩ := valuation_avoidance_and_finiteness.valuation_log_sup inj
  have a : subst Γ.val (map (Pi.constRingHom ℕ L) F) = map (Pi.constRingHom ℕ L) F := MvPolynomial.ext _ _ fun α => funext fun m => by
    obtain ⟨g, q, e⟩ := h m
    have u : map (Pi.evalRingHom (fun _ => L) m) (map (Pi.constRingHom ℕ L) F) = F := (map_map _ _ F).trans (map_id F)
    have v := ((pointwise_subset_of_family_eq n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) m)).1 Γ.val
    rw [e, u, show subst g.val F = F from q] at v
    exact (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α).symm.trans ((congrArg (·.coeff α) (v.trans u.symm)).trans (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α))
  have b := ((pointwise_subset_of_family_eq n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 Ω π).1 Γ.val
  rw [a, map_map] at b
  have g : ramification_condition_ramification_uniformization O (map (π.comp (Pi.constRingHom ℕ L)) F) :=
    ⟨map ((π.comp (Pi.constRingHom ℕ L)).codRestrict O c) F, map_map _ _ F, ((pointwise_subset_of_family_eq n L F).2.2.2.2.2.1 O _).2.2.2.2 sum_is_type_fn⟩
  exact o (sh n d Ω O _ (Matrix.GeneralLinearGroup.map π Γ) d3 (ho.map _) g ((congrArg (ramification_condition_ramification_uniformization O) b).mp g) i j).1
end derivation_frame_existence
