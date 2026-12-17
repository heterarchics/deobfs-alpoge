import Proofs.definable_valuation_fields
import Proofs.galois_transcendence_valuation

set_option autoImplicit false
open Polynomial
namespace derivation_frame_existence

theorem uniform_bounded_galois_implies_fixed_point_in_algebraic_part : uniform_bounded_galois_interpolation_derivation_frame_existence_3 → bounded_galois_fixed_point_in_algebraic_part := by
  intro equiv_fin_to_finsupp k Ω _ _ _ _ _ _ _ T hT
  have hS : (⋃ t ∈ T, t.denom.rootSet ℂ).Finite := hT.biUnion fun t _ => rootSet_finite _ _
  obtain ⟨s, hs⟩ := equiv_fin_to_finsupp _ hS
  refine ⟨s, fun M _ _ hM => ?_⟩
  letI : Algebra k[X] M := ((algebraMap (RatFunc k) M).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsScalarTower k[X] (RatFunc k) M := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k k[X] M := IsScalarTower.of_algebraMap_eq fun c =>
    (IsScalarTower.algebraMap_apply k (RatFunc k) M c).trans
      (congrArg (algebraMap (RatFunc k) M) (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c))
  obtain ⟨B, _, _, ρ, x, h1, h2, h3, h4⟩ := galois_transcendence_valuation.exp_linear_map k M
  obtain ⟨g, hg⟩ := hs k B _ ρ x ⟨h1, h2, fun φ g hφ h => (h3 φ g h).elim id fun ⟨O, one_le_I1, one_le_two_pow_nat⟩ =>
    hM O (fun t ht => one_le_I1 t fun e => hφ (Set.mem_iUnion₂.2 ⟨t, ht, (mem_rootSet_of_ne t.denom_ne_zero).2 e⟩)) g one_le_two_pow_nat⟩
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨b, q, μ, q0, m1, rho_inv_mul_eq_one, implication_chain_14, galois_division_valuation⟩ := h4 y
  obtain ⟨p, hp⟩ := hg b fun i => implication_chain_14 _ (hy i)
  have := galois_transcendence_valuation.const_nat_is_pred k Ω _ hS μ m1 p (fun t ht => by
    obtain ⟨φ, e1, e2⟩ := hp t ht
    have h := galois_division_valuation φ
    rwa [e1, e2] at h) ((q • y : M) : Ω) ((IntermediateField.minpoly_eq (q • y : M)).symm.trans rho_inv_mul_eq_one)
  have e : (y : Ω) = q⁻¹ • ((q • y : M) : Ω) := (inv_smul_smul₀ q0 (y : Ω)).symm
  rw [e]
  exact (algebraic_part_over_rational_function k Ω).smul_mem this

end derivation_frame_existence
