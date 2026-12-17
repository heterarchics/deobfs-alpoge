module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding

private theorem computability_preserved_under_iteration {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem computability_preservation_result : computability_preservation_algebraic_independence_bounding := fun _ hG =>
  computability_preserved_under_iteration hG (computability_preserved_under_iteration hG (Computable.const 99) Computable.id) Computable.id

end bounded_height_framework.V.algebraic_independence_bounding
