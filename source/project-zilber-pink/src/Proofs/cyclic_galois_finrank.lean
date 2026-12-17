import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.congruence_norm_subgroups
import Proofs.norm_inertia_degree
import Proofs.adic_completion_valuation
import Proofs.cyclic_galois_wronskian
import Proofs.tensor_norm_galois
import Proofs.tensor_norm_algebra

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem cyclic_galois_finrank_inequality (hcyc : IsCyclic Gal(M/K)) (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    (∃ κ : ℕ, ∀ k, κ ≤ k → Module.finrank K M / fiber_cardinality_over_ideal K M p ≤ congruence_norm_index K M p k) ∧
      (¬ has_ramification_above K M p → ∀ k, Module.finrank K M / fiber_cardinality_over_ideal K M p ≤ congruence_norm_index K M p k) := by
  refine ⟨?_, fun hunr k => modular_action_structure.finrank_bound_by_ramification_quantity p hp hunr k⟩
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨p, hp.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hp
      (NumberField.RingOfIntegers.not_isField K)⟩
  obtain ⟨κ, hκ⟩ := modular_action_structure.cyclic_galois_wronskian_bound (K := K) (M := M) (v := v) hcyc
  refine ⟨κ, fun k hk => ?_⟩
  have hH : ∀ y : Mˣ, Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
      (Units.map (Algebra.norm K : M →* K) y) ∈ modular_action_structure.adic_unit_subgroup_from_completion K M v := by
    intro y
    let f : M →* TensorProduct K (v.adicCompletion K) M :=
      (Algebra.TensorProduct.includeRight (R := K) (A := v.adicCompletion K) (B := M)).toMonoidHom
    apply Subgroup.subset_closure
    refine ⟨Units.map f y, ?_⟩
    have hf : ((Units.map f y : (TensorProduct K (v.adicCompletion K) M)ˣ) : TensorProduct K (v.adicCompletion K) M) =
        TensorProduct.tmul K (1 : v.adicCompletion K) (y : M) := rfl
    rw [hf, modular_action_structure.tensor_norm_algebra_map]
    rfl
  have h1 := (modular_action_structure.index_bound_by_norm_ideal (M := M) v k (modular_action_structure.adic_unit_subgroup_from_completion K M v) hH).1
  rw [sup_eq_right.mpr (hκ k hk), modular_action_structure.cyclic_group_index_formula hcyc] at h1
  exact h1

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
