import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K]

def valuation_subring_instance (cl : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation k K) (β : Valuation k ℝ≥0) : ValuationSubring K where
  carrier := {a | ∃ c, compatibility_condition_extension_data_boundedness y a c ∧ β c ≤ 1}
  mul_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.mul cl h', by rw [map_mul]; exact mul_le_one' hc hc'⟩
  one_mem' := ⟨1, by simpa using compatibility_condition_extension_data_boundedness.const cl (y := y) 1, by simp⟩
  add_mem' := fun ⟨_, h, hc⟩ ⟨_, h', hc'⟩ => ⟨_, h.add cl h', β.map_add_le hc hc'⟩
  zero_mem' := ⟨0, by simpa using compatibility_condition_extension_data_boundedness.const cl (y := y) 0, by simp⟩
  neg_mem' := fun ⟨_, h, hc⟩ => ⟨_, h.neg_mem_2 cl, by simpa using hc⟩
  mem_or_inv_mem' a := by
    by_cases h : y.upper_tail_sup 0 a
    · rcases le_or_gt (β (y.val a)) 1 with h1 | h1
      · exact .inl ⟨_, ⟨h, rfl⟩, h1⟩
      · refine .inr ⟨_, compatibility_condition_extension_data_boundedness.one_inv_x cl ⟨h, rfl⟩ fun e => by simp [e] at h1, ?_⟩
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h1.le
    · exact .inr ⟨0, .sup_det_log_bound cl h, by simp⟩

theorem exists_preimage_under_valuation (va : Val.entropy_admissibility) {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : tower_solution X b) (β : Valuation k ℝ≥0)
    (w : ℕ) (φ : K) : ∃ e, pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ = β e := by
  have := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) K
  have : Nonempty (Fin s) := ⟨⟨0, by have := hb.two; omega⟩⟩
  have : Nonempty (Fin (degree_2 X)) := ⟨⟨0, (va.index_indicator k K X s b hb).2.2.1⟩⟩
  have h1 (p c e) : ∃ a, val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p c (β e) = β a := by
    by_cases he : e = 0
    · have h (j) : weight_function_sieve_bilinear_intersection_axioms β ((Polynomial.taylor c p).coeff j) * (β e : ℝ) ^ j ≤ β ((Polynomial.taylor c p).coeff 0) := by
        cases j <;> simp [he]
      exact ⟨_, le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr h⟩ 0 (by simp))⟩
    · obtain ⟨j, hj⟩ := (va.poly k β c _ (by exact_mod_cast (Valuation.pos_iff β).mpr he)).is_match_at p
      exact ⟨(Polynomial.taylor c p).coeff j * e ^ j, by simpa using hj⟩
  obtain ⟨π, hπ⟩ := exists_eq_ciSup_of_finite
    (f := fun π : Fin s × Fin s => g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b w φ (b π.1) (weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b π.2)))
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin (degree_2 X) =>
    val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) (b π.1) (weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b π.2)) ^ (1 / (i.1 + 1 : ℝ)))
  obtain ⟨a, ha⟩ := h1 (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (i.1 + 1))) (b π.1) (b π.1 - b π.2)
  obtain ⟨a', rfl⟩ := IsAlgClosed.exists_pow_nat_eq a i.1.succ_pos
  have h2 (j) : ∃ c, max (weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b π.2)) (weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b j)) = β c :=
    (max_choice _ _).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  choose c hc using h2
  refine ⟨a' * ((b π.1 - b π.2) / ∏ j, c j) ^ w, ?_⟩
  rw [pairwise_sup_bound, ← hπ, g_image_finset, ← hi, ha, map_pow, NNReal.coe_pow, one_div, ← Nat.cast_succ,
    Real.pow_rpow_inv_natCast (NNReal.coe_nonneg _) i.1.succ_ne_zero]
  simp [hc]

theorem lattice_reduction_implies_frame_valuation_bound : implies_val_to := by
  intro cl va re k K _ _ _ _ X s b hb β N w hN h1 φ hφ
  obtain ⟨one_le_I1, three_le_two_pow_I1, -⟩ := va.index_indicator k K X s b hb
  have hom := va.double_variable_polynomial_map k K X s b hb (weight_function_sieve_bilinear_intersection_axioms β) (fun _ => NNReal.coe_nonneg _) (by simp [weight_function_sieve_bilinear_intersection_axioms]) (by simp [weight_function_sieve_bilinear_intersection_axioms]) w φ hφ
  have pos (h : φ ≠ 0) : 0 < pairwise_sup_bound (weight_function_sieve_bilinear_intersection_axioms β) X b w φ := by
    have := hb.two
    have hρ : 0 < weight_function_sieve_bilinear_intersection_axioms β (b ⟨0, by omega⟩ - b ⟨1, by omega⟩) := by
      exact_mod_cast (Valuation.pos_iff β).mpr (sub_ne_zero.mpr (hb.inj.ne (by simp)))
    obtain ⟨ν, hν⟩ := (va.affine_ratio_map k K β X.x (b ⟨0, by omega⟩)).1 _ hρ one_le_I1 inferInstance
    have h2 : (0 : ℝ) < ν φ := by exact_mod_cast (Valuation.pos_iff ν).mpr h
    exact ((mul_pos h2 (pow_pos hρ w)).trans_le (va.below k K X s b hb β N w hN h1 φ hφ _ _ hρ ν hν)).trans_le
      (le_ciSup (f := fun π : Fin s × Fin s => g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b w φ (b π.1) (weight_function_sieve_bilinear_intersection_axioms β (b π.1 - b π.2)))
        (Finite.bddAbove_range _) (_, _))
  refine ⟨pos, fun y hy hc => ?_⟩
  by_cases h0 : φ = 0
  · have : y.val φ = 0 := by simpa [h0] using (compatibility_condition_extension_data_boundedness.const cl (y := y) 0).2
    simpa [this, weight_function_sieve_bilinear_intersection_axioms] using (hom 0).2.1
  obtain ⟨e, he⟩ := exists_preimage_under_valuation va hb β w φ
  have h2 := he ▸ pos h0
  obtain ⟨i, c, h3, h4⟩ := va.subring_membership_3 k K X s b hb β N w (valuation_subring_instance cl y β) hN h1
    (fun a => ⟨fun ⟨_, h, hc⟩ => by rwa [← h.2, (compatibility_condition_extension_data_boundedness.const cl a).2] at hc, fun h => ⟨a, .const cl a, h⟩⟩)
    (e⁻¹ • φ) (Submodule.smul_mem _ _ hφ) (by rw [(hom _).2.2, he]; simp [weight_function_sieve_bilinear_intersection_axioms, h2.ne'])
  have h5 := ((compatibility_condition_extension_data_boundedness.smul cl ⟨((re k K X s b hb w φ hφ).2.2.2 y hy hc).1, rfl⟩ e⁻¹).mul cl
    ((compatibility_condition_extension_data_boundedness.sub_2 cl ⟨hy, rfl⟩ (.const cl (b i))).pow cl w)).2
  rw [← h3.2, h5, mul_assoc, map_mul, map_inv₀, inv_mul_le_iff₀ (by exact_mod_cast h2), mul_one, map_mul,
    map_pow] at h4
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.iInf_nonneg fun _ => NNReal.coe_nonneg _)
    (ciInf_le (Finite.bddBelow_range _) i) w) (NNReal.coe_nonneg _)) (by exact_mod_cast h4)

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
