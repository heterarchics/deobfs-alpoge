module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_kaehler_jacobian_transcendence

def kaehler_diff_transcendence_basis_prop_dual_kaehler_jacobian_transcendence_3 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L]
  (ι : Type) (x : ι → F), IsTranscendenceBasis L x →
    LinearIndependent F (fun i => KaehlerDifferential.D L F (x i)) ∧
      Submodule.span F (Set.range fun i => KaehlerDifferential.D L F (x i)) = ⊤

end dual_kaehler_jacobian_transcendence
end bounded_height_framework_2.gaussian_theta_transformations.Dual
