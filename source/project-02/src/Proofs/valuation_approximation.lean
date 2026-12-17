import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem main_approximation_under_valuation_hypothesis : main_approximation_under_val_hypothesis := by
  intro T K _ _ _ X s b hb v β N w r p e frame_derivative_formula hN h1 p0 p1 hw hi hs lo up
  have cs : ∀ {c ρ μ}, 0 < ρ → local_data_structure_discriminant_height_main β X.x c ρ μ → ∀ a, μ (algebraMap dual_algebraic_closure_Q K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly dual_algebraic_closure_Q β c ρ hρ).const] at this
    exact_mod_cast this
  have mem : ∀ a : Fin r → dual_algebraic_closure_Q, ∑ j, a j • e j ∈ X.R w 0 := fun a =>
    hs.le (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have ho := T.double_variable_polynomial_map dual_algebraic_closure_Q K X s b hb v v.nonneg v.map_zero v.map_mul w
  have one : ∀ a : Fin r → dual_algebraic_closure_Q, (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → 1 ≤ pairwise_sup_bound v X b w (∑ j, a j • e j) :=
    fun a a1 a2 => by
    by_contra! h
    have q0 : 0 < v p := v.pos (by exact_mod_cast p0)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one q0 h
    have drop_first_var_aeval : k ≠ 0 := fun h' => by
      rw [h', pow_zero] at hk
      linarith
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : dual_algebraic_closure_Q) (Nat.pos_of_ne_zero drop_first_var_aeval)
    rw [← hl, map_pow] at hk p1 q0
    have relative_measure_of_cell_submodule : 0 < v l := (v.nonneg l).lt_of_ne fun h' => by simp [← h', drop_first_var_aeval] at q0
    obtain ⟨V, v1, v2⟩ := up a (Finset.univ.image fun i => X.x - algebraMap dual_algebraic_closure_Q K (b i)) a1 a2
    obtain ⟨i, m⟩ := T.subring_membership_3 dual_algebraic_closure_Q K X s b hb β N w V hN (by rw [frame_derivative_formula] at h1; exact NNReal.coe_eq_one.mp h1)
      (fun c => (v1 c).trans (by rw [frame_derivative_formula]; exact NNReal.coe_le_one)) _ (Submodule.smul_mem _ l⁻¹ (mem a)) (by
        rw [← frame_derivative_formula, (ho _ (mem a) _).2.2, map_inv₀]
        exact inv_mul_le_one_of_le₀ (lt_of_pow_lt_pow_left₀ k relative_measure_of_cell_submodule.le hk).le relative_measure_of_cell_submodule.le)
    have pair_zero_eq_encode_decode_state : ∑ j, a j • e j ≠ 0 := fun h' => by
      obtain ⟨j, hj⟩ := a2
      simp [Fintype.linearIndependent_iff.mp hi a h' j] at hj
    have x0 : X.x - algebraMap dual_algebraic_closure_Q K (b i) ≠ 0 := sub_ne_zero.mpr fun h' =>
      (T.index_indicator dual_algebraic_closure_Q K X s b hb).1 (h' ▸ isAlgebraic_algebraMap _)
    have := V.mul_mem _ _ m (v2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero, Algebra.smul_def] at this
    have := (v1 l⁻¹).mp (by convert this using 1; rw [div_pow, one_pow]; field_simp)
    rw [map_inv₀, inv_le_one₀ relative_measure_of_cell_submodule] at this
    exact (one_le_pow₀ this).not_gt p1
  refine ⟨hs, fun a => ?_⟩
  rw [Real.exp_zero, one_mul, one_mul]
  have s0 : 0 ≤ ⨆ i, v (a i) := Real.iSup_nonneg fun i => v.nonneg _
  refine ⟨Real.iSup_le (fun i => ?_) (ho _ (mem a) 0).2.1, Real.iSup_le (fun π => ?_) s0⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => v (a j)) ⟨i, Finset.mem_univ _⟩
    refine (hj i (Finset.mem_univ _)).trans ?_
    by_cases a0 : a j = 0
    · simpa [a0] using (ho _ (mem a) 0).2.1
    have := one (fun k => (a j)⁻¹ * a k) (fun k => by
      rw [map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hj k (Finset.mem_univ _)) (v.nonneg _)) ⟨j, by simp [a0]⟩
    simp only [mul_smul, ← Finset.smul_sum] at this
    rwa [(ho _ (mem a) _).2.2, map_inv₀, one_le_inv_mul₀ (v.pos a0)] at this
  · rcases (v.nonneg (b π.1 - b π.2)).eq_or_lt with h | h
    · rwa [g_image_finset, ← h, zero_div, zero_pow hw.ne', mul_zero]
    obtain ⟨μ, m1, double_poly_map⟩ := T.valuation_upper_bound dual_algebraic_closure_Q K X s b hb β _ _ (mem a) (b π.1) _ h
    rw [← frame_derivative_formula] at double_poly_map
    refine double_poly_map.trans ((le_div_iff₀ (pow_pos h w)).mp (NNReal.coe_le_coe.mpr (μ.map_sum_le
      (g := ⟨_, div_nonneg s0 (pow_pos h w).le⟩) fun j _ => NNReal.coe_le_coe.mp ((le_div_iff₀ (pow_pos h w)).mpr ?_))))
    rw [Algebra.smul_def, map_mul, cs h m1, NNReal.coe_mul, mul_assoc]
    exact (mul_le_of_le_one_right (NNReal.coe_nonneg _) (lo j _ _ h μ m1)).trans
      ((congrFun frame_derivative_formula _).ge.trans (le_ciSup (Finite.bddAbove_range fun i => v (a i)) j))

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
