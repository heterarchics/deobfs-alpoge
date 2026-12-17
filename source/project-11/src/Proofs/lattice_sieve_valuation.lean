module

public import Proofs.lattice_transform_invariance

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)

private theorem phi_app_composition {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (singletons_iInf A) = singletons_iInf (M := N) fun j => φ.app Unit (A j) := by
  rw [singletons_iInf, singletons_iInf, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.hom_map_finset_inf_hom_submodule_lattice_action_2 _ _).trans (congrArg _ (funext fun _ => φ.reindex_t_app _ _))

private theorem app_iSup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.hom_map_finset_sup_hom_submodule_lattice_action_2 _ _

theorem basis_hom_map_commutes (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) (c : pair_with_step_bound M)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z') :
    (𝔟.hom φ).proj_map_x g c' = φ.app Unit (𝔟.proj_map_x g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have chain_backward_step_eq_level_set : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : is_step_function_matrix_step_filtration_foundations c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.hom_map_top_hom_submodule_lattice_action_2], by rw [step, c.int.2.2, φ.hom_map_bot_hom_submodule_lattice_action_2]⟩
  rw [← evaluation_independent_of_z_coordinates hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.H_dominates_image, int⟩) rfl rfl, integral_element_structure.proj_map_x, integral_element_structure.proj_map_x, app_iSup]
  simp only [integral_element_structure.stab_sup_pi, step, chain_backward_step_eq_level_set, φ.hom_map_inf_hom_submodule_lattice_action_2, φ.hom_map_sup_hom_submodule_lattice_action_2, φ.graded_component_homomorphism_compat, phi_app_composition, 𝔟.hom_lattice_eq_app φ hφ]
end Hom

private theorem valuation_smul_bound_shifted_submodule_hilbert_sieve {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : step_at_integer ((q : ℝ≥0) • z) k ≤ step_at_integer z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [step_at_integer, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine step_at_integer_antitone z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem pull_select_index {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : base_tag_true M.W (matrix_selector K q r e) x j = x k := by
  rw [mulVec_apply_x, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), matrix_selector, ite_eq_left h, one_smul]
  rw [matrix_selector, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem subsample_membership (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (good_tuple_structure_truncated_gauge_approximation.pull q (𝔟.truncation_submodule g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.truncation_submodule g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.map_trunc_compatibility_filtration_winding_number_lattice_2 hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.truncation_submodule g _).reindex_T (matrix_selector K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [trunc_cast_le_explicit le]
  exact funext fun i => pull_select_index x _ _ (hf i)

theorem pull_smul_commutes (𝔟 : integral_element_structure M) (c : pair_with_step_bound M) (Λ : chain_threshold_structure K) (s : OnePoint K) :
    (𝔟.pull Λ).proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations s) (c.smul Λ.q) = 𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (one_point_to_matrix_matrix_step_filtration_foundations s).det ≠ 0 := fun s => by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  refine finite_strict_complete_distance.rank_antisymm_matroid_filtration_valuation_2 ?_ (by rw [swap_image_rank_one (hg _), swap_image_rank_one (hg _), (𝔟.pull_scales Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [filtration_join_formula, filtration_join_formula]
  refine iSup_le fun j' => submodule_le_imp_sub_le fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have h_j_lt_bound : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, h_j_lt_bound⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := membership_in_step_infimum.1 hw.1
    rw [𝔟.pull_lattice_eq_scaled_pull] at hx
    refine sub_unit_le_implies_mem (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.stab_sup_pi (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) c.z c.R j ⊓ step_at_integer c.z' (-(c.R - j))) ⟨j, h_j_lt_bound⟩) (mem_inf_iff_mem_both.2 ⟨membership_in_step_infimum.2
        ⟨_, subsample_membership (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine sub_unit_le_implies_mem (valuation_smul_bound_shifted_submodule_hilbert_sieve c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine sub_unit_le_implies_mem (valuation_smul_bound_shifted_submodule_hilbert_sieve c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine sub_unit_le_implies_mem (valuation_smul_bound_shifted_submodule_hilbert_sieve c.pair_snd_has_int_bound Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [intersecting_filters_implies_zero (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (sub_unit_le_implies_mem (valuation_smul_bound_shifted_submodule_hilbert_sieve c.int Λ.q_pos (by linarith)) (sub_unit_le_implies_mem (cell_monotone _ _ _ j') hw.1))
      (sub_unit_le_implies_mem (valuation_smul_bound_shifted_submodule_hilbert_sieve c.pair_snd_has_int_bound Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end matrix_step_filtration_foundations.shifted_submodule_hilbert_sieve
end entropy_decomposition_determinant
