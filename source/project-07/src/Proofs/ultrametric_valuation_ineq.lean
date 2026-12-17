module
public import Proofs.height_valuation_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain

private theorem valuation_min_inequality {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v.valuation F z ≤ v.valuation F y) : min (valuation_log_at v x) (valuation_log_at v y) ≤ valuation_log_at v z := by
  have nonvanishing_log_representation : (v.valuation F z).log ≤ (v.valuation F y).log :=
    (WithZero.log_le_log ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr hy)).2 h
  exact (min_le_right _ _).trans (by unfold valuation_log_at; exact neg_le_neg nonvanishing_log_representation)

theorem valuation_satisfies_ultrametric_inequality : valuation_ultrametric := by
  intro F _ _ v x y hx hy hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvx : v.valuation F x ≠ 0 := (map_ne_zero _).mpr hx
  have hvy : v.valuation F y ≠ 0 := (map_ne_zero _).mpr hy
  constructor
  · rcases le_total (v.valuation F x) (v.valuation F y) with h | h
    · exact valuation_min_inequality v hy hd
        ((Valuation.map_sub _ x y).trans (max_eq_right h).le)
    · rw [min_comm]
      exact valuation_min_inequality v hx hd
        ((Valuation.map_sub _ x y).trans (max_eq_left h).le)
  · intro kernel_nonzero
    have hne' : v.valuation F x ≠ v.valuation F y := fun h => kernel_nonzero (by unfold valuation_log_at; rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · have nonvanishing_log_representation := (WithZero.log_lt_log hvx hvy).2 h
      rw [min_eq_right (by unfold valuation_log_at; exact (neg_lt_neg nonvanishing_log_representation).le)]
      unfold valuation_log_at
      rw [Valuation.map_sub_eq_of_lt_right _ h]
    · have nonvanishing_log_representation := (WithZero.log_lt_log hvy hvx).2 h
      rw [min_eq_left (by unfold valuation_log_at; exact (neg_lt_neg nonvanishing_log_representation).le)]
      unfold valuation_log_at
      rw [Valuation.map_sub_eq_of_lt_left _ h]

end bounded_height_framework.height_valuation_decomposition
