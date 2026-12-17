module
public import Proofs.local_embedding_approximation
public import Proofs.padic_valuation_agreement

@[expose] public section

noncomputable section
open NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.Loc

theorem bounded_height_framework.height_bound_implications.Loc.integral_scaling_implies_valuation : bounded_height_framework.height_bound_implications.Loc.integral_scaling_implies_valuation_local_embedding_approximation := by
  unfold bounded_height_framework.height_bound_implications.Loc.integral_scaling_implies_valuation_local_embedding_approximation bounded_height_framework.height_bound_implications.Loc.valuation_le_power_local_embedding_approximation
  intro L _ _ w q V x hw hV hint
  have h1 : w.valuation L ((V : L) * x) ≤ 1 := by
    have e : (V : L) * x = algebraMap (𝓞 L) L (⟨(V : L) * x, hint⟩ : 𝓞 L) := rfl
    rw [e]
    exact w.valuation_le_one _
  rw [map_mul, valuation_of_nat_via_padic hw hV.ne'] at h1
  have ha : w.valuation L (q : L) ^ padicValNat q V ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero))
  calc w.valuation L x
      = (w.valuation L (q : L) ^ padicValNat q V)⁻¹ *
          (w.valuation L (q : L) ^ padicValNat q V * w.valuation L x) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ ≤ (w.valuation L (q : L) ^ padicValNat q V)⁻¹ * 1 := by gcongr
    _ = w.valuation L ((q : L) ^ (-(padicValNat q V : ℤ))) := by
        rw [mul_one, map_zpow₀, zpow_neg, zpow_natCast]
