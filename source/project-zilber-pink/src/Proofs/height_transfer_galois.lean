import Proofs.gaussian_scaling_identities

set_option autoImplicit false
set_option pp.maxSteps 22
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D apply_group_element_at_index structure_morphism_data section_retraction_structure truncated_composition_in_kernel)

theorem semisimple_implies_diagonalizable (f1 : bilinear_form_shift_operator.solve_linear_system) : height_transfer_under_map := by
  intro ι _ _
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), fun E J θ k _ w N T h hσ => ?_⟩
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N y) (apply_group_element_at_index N b) / 2) * structure_morphism_data E (apply_group_element_at_index N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => definable_x E θ N w p.1 / definable_x E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (definable_x E θ N w a) = s / bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D b) w / 2) * F (fun i j => u i j, truncated_composition_in_kernel N (N • b)) a := fun a => by
        have e1 := congrFun (gaussian_shift_composition (E := E) (apply_group_element_at_index N (N • b)) (apply_group_element_at_index N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : truncated_composition_in_kernel N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            truncated_composition_in_kernel N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [truncated_composition_in_kernel, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : truncated_composition_in_kernel N (N • b) = truncated_composition_in_kernel N fun i => (truncated_composition_in_kernel N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← scaling_additive_bilinear_form_shift_operator, root_of_unity_congruence_mod_N h r1 r2, gaussian_congruence_mod_N T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (truncated_composition_in_kernel N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          scaling_N_times_N_is_identity h] at e1
        rw [definable_x, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (ne_zero_graded_complex_eigenspace _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / bilinear_form_shift_operator.exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have reduction_coordinate_height_dichotomy := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have z_sub_x_ne_zero : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add reduction_coordinate_height_dichotomy h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ z_sub_x_ne_zero))

end theta_series_lie_algebra.lie_algebra_height_and_submodule
