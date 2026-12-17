module
public import Proofs.vanishing_ideal_degree_bound

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem unit_ratio_in_set (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ ratio_subalgebra_descent_data_frobenius_lifting R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem ratio_cocycle_identity_descent_data_frobenius_lifting (x : C → Kˣ) (a c c' : C) :
    ((x c * (x c')⁻¹ : Kˣ) : K) * ((x a * (x c)⁻¹ : Kˣ) : K) = ((x a * (x c')⁻¹ : Kˣ) : K) := by
  rw [← Units.val_mul, mul_comm (x c * _), mul_assoc, inv_mul_cancel_left]

private theorem unit_scaling_in_set (x : C → Kˣ) (o : C) (ho : x o = 1)
    (htop : Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) = ⊤) (c : C) (v : K) :
    ∃ τ ∈ ratio_subalgebra_descent_data_frobenius_lifting R x c, IsUnit τ ∧ τ * v ∈ ratio_subalgebra_descent_data_frobenius_lifting R x c := by
  have ratio_le_sum_cross : v ∈ Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) := htop ▸ Algebra.mem_top
  induction ratio_le_sum_cross using Algebra.adjoin_induction with
  | mem v ratio_le_sum_cross =>
    rcases ratio_le_sum_cross with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨_, unit_ratio_in_set x o c, Units.isUnit _, ?_⟩
      rw [ho, one_mul, ← Units.val_mul, mul_comm]
      exact unit_ratio_in_set x a c
    · refine ⟨_, unit_ratio_in_set x a c, Units.isUnit _, ?_⟩
      rw [← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul, ← one_mul (x c)⁻¹, ← ho]
      exact unit_ratio_in_set x o c
  | algebraMap r =>
    exact ⟨1, one_mem _, isUnit_one, by simp⟩
  | add v w _ _ ratio_le_sum_cross hw =>
    obtain ⟨τ, hτ, h_bool_weight, h_val_eq_shift⟩ := ratio_le_sum_cross
    obtain ⟨σ, hσ, h_sigma_property_3, h_sigma_prop_5⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_bool_weight.mul h_sigma_property_3, ?_⟩
    convert add_mem (mul_mem hσ h_val_eq_shift) (mul_mem hτ h_sigma_prop_5) using 1
    ring
  | mul v w _ _ ratio_le_sum_cross hw =>
    obtain ⟨τ, hτ, h_bool_weight, h_val_eq_shift⟩ := ratio_le_sum_cross
    obtain ⟨σ, hσ, h_sigma_property_3, h_sigma_prop_5⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, h_bool_weight.mul h_sigma_property_3, ?_⟩
    convert mul_mem h_val_eq_shift h_sigma_prop_5 using 1
    ring

private theorem power_transfer_between_sets (x : C → Kˣ) (c c' : C) (v : K)
    (ratio_le_sum_cross : v ∈ ratio_subalgebra_descent_data_frobenius_lifting R x c) :
    ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ ratio_subalgebra_descent_data_frobenius_lifting R x c' := by
  have hr := unit_ratio_in_set (R := R) x c c'
  unfold ratio_subalgebra_descent_data_frobenius_lifting at ratio_le_sum_cross
  induction ratio_le_sum_cross using Algebra.adjoin_induction with
  | mem v ratio_le_sum_cross =>
    obtain ⟨a, rfl⟩ := ratio_le_sum_cross
    exact ⟨1, by rw [pow_one, ratio_cocycle_identity_descent_data_frobenius_lifting]; exact unit_ratio_in_set x a c'⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add v w _ _ ratio_le_sum_cross hw =>
    obtain ⟨M, hM⟩ := ratio_le_sum_cross
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert add_mem (mul_mem (pow_mem hr N) hM) (mul_mem (pow_mem hr M) hN) using 1
    ring
  | mul v w _ _ ratio_le_sum_cross hw =>
    obtain ⟨M, hM⟩ := ratio_le_sum_cross
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert mul_mem hM hN using 1
    ring

theorem unit_ratio_closure_property_conclusion : unit_ratio_closure_property :=
  fun _ _ _ _ _ _ x o ho =>
    ⟨fun htop c v => unit_scaling_in_set x o ho htop c v,
      fun c c' v ratio_le_sum_cross => power_transfer_between_sets x c c' v ratio_le_sum_cross⟩

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
