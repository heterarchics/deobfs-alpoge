import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open Height

namespace height_sum_elim_eq

theorem sup_absolute_value_with_unit_extension {F : Type} [Field F] {κ : Type} [Finite κ] (b : κ → F) {k : κ}
    (hk : b k = 1) (v : AbsoluteValue F ℝ) :
    ⨆ j, v (Sum.elim (fun _ : Unit => (1 : F)) b j) = ⨆ i, v (b i) := by
  have : Nonempty κ := ⟨k⟩
  refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun i => Finite.le_ciSup_of_le (.inr i) le_rfl)
  cases j with
  | inl _ => exact Finite.le_ciSup_of_le k (by simp [hk])
  | inr i => exact Finite.le_ciSup_of_le i le_rfl

end height_sum_elim_eq

open height_sum_elim_eq in
theorem alias_sup_absolute_value_with_unit_extension : height_sum_elim_eq := by
  intro F _ _ κ _ b hb
  rcases hb with rfl | ⟨k, hk⟩
  · rw [logHeight_zero, logHeight_sumElim_zero_eq, logHeight_eq_zero_of_subsingleton]
  · have hb : b ≠ 0 := fun h => one_ne_zero (hk.symm.trans (congrFun h k))
    have hb' : Sum.elim (fun _ : Unit => (1 : F)) b ≠ 0 := fun h => one_ne_zero (congrFun h (.inl ()))
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_eq hb, mulHeight_eq hb']
    congr <;> ext1 v
    · exact sup_absolute_value_with_unit_extension b hk v
    · exact sup_absolute_value_with_unit_extension b hk v.val

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
