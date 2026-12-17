import Proofs.irreducibility_framework
import Proofs.log_height_evaluation
set_option autoImplicit false

noncomputable section
open MvPolynomial Height
namespace ideal_saturation_main_theorems

open log_height_evaluation_bounds in
theorem cone_point_representability : auxiliary_data_spectral_sl2_analytic → specialization_height_bound_ideal_saturation_main_theorems := by
  intro _ K ι _ _ _ x T t
  classical
  choose p q n e using isomorphic_extension_criterion t
  choose c hc using aeval_homogeneous_scaling_independence_valuation (ι := ι)
  have u0 : aeval x (∏ w ∈ T, q w) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w
  refine ⟨∏ w ∈ T, q w, log_height_evaluation_bounds.implies_loc x (∏ w ∈ T, q w), ∑ w ∈ T, (c (p w) + c (q w)), u0, fun w hw => ⟨(∏ w ∈ T.erase w, q w) * p w, 1, ?_⟩,
    fun i => ⟨X i, 0, by simp⟩, ?_, fun F _ _ y h o => ⟨log_height_evaluation_bounds.hom h o, log_height_evaluation_bounds.ev x y, fun _ => rfl,
      funext fun i => ev_eq_z h ⟨X i, 1, by simp, by simp, by simp⟩, fun w hw => ?_⟩⟩
  · rw [pow_one, ← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]
  · rintro w ⟨r, m, f⟩ z
    refine ⟨r, ?_, (∏ w ∈ T, q w) ^ m, 0, ?_⟩
    · rw [← f, map_pow]; exact mul_ne_zero (pow_ne_zero _ u0) z
    · rw [← f, pow_zero, map_one, one_mul, mul_div_cancel_right₀ _ z]
  · rw [map_prod] at o
    have o' := Finset.prod_ne_zero_iff.1 o w hw
    rw [ev_eq_z h ⟨p w, q w, o', e w, mul_div_cancel₀ _ o'⟩]
    refine (log_height_division_bound _ _).trans ((add_le_add (hc (p w) F y) (hc (q w) F y)).trans ?_)
    rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.single_le_sum (f := fun w => c (p w) + c (q w)) (fun _ _ => Nat.zero_le _) hw))
      (add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _))

end ideal_saturation_main_theorems
