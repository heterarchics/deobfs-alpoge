import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem prop_imp_chain_f_holds_lattice_reduction_valuation_main_results : prop_imp_chain_f := by
  intro hC h_bound_39 hN hL hK main_implication_20 k F _ _ _ _ X hg Q E i hE s hs hs0 P' P hP
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := Submodule.mem_inf.1 hs
  obtain ⟨r, u, q, hu, hq, u_exists_x, h_q_exists_10, rfl⟩ := hN k F F (bounded_element_submodule k E) (bounded_element_submodule k E) _ hs1
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp at hs0
    · exact h
  have zero_character_bounded_denominator : ∀ l, q l ≠ 0 := fun l => hq.ne_zero l
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.exists_min_image Finset.univ (fun l => P.to_fin_conversion (q l)) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  set e := P.to_fin_conversion (q l₀) with he
  have exists_orthogonal_nilpotent_element : ∀ l, e ≤ P.to_fin_conversion (q l) := fun l => hl₀ l (Finset.mem_univ _)
  obtain ⟨-, -, h_result_3⟩ := (hK k F X hg Q).1 P' P hP
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have h_tail_sup_map : ∀ f, P.upper_tail_sup 0 f → P'.upper_tail_sup 0 (Q.j f) := by
    intro f hf
    by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [hP f]; exact (P.iff_le_valuation h0).1 hf
  have h_ne_erase : ∀ f, f ≠ 0 → Q.j f ≠ 0 := fun f h0 h => h0 (Q.j.toRingHom.injective (by simpa using h))
  set t := P.frame_K_of_other_place with t_def
  have ht : P.to_fin_conversion t = 1 := P.valuation_uniformizer_val hC.h_val_surjective
  have height_of_finite_family_nonneg : t ≠ 0 := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  set q' : Fin r → F := fun l => q l * t ^ (-e) with h_forall_a_b
  have q_ne_zero_3 : ∀ l, q' l ≠ 0 := fun l => mul_ne_zero (zero_character_bounded_denominator l) (zpow_ne_zero _ height_of_finite_family_nonneg)
  have h_base_change : ∀ l, P.to_fin_conversion (q' l) = P.to_fin_conversion (q l) - e := fun l => by
    show P.to_fin_conversion (q l * t ^ (-e)) = _
    rw [hM k F P _ _ (zero_character_bounded_denominator l) (zpow_ne_zero _ height_of_finite_family_nonneg), P.valuation_int_pow_scales hM height_of_finite_family_nonneg, ht]; ring
  have h_upper_tail_sup_10 : ∀ l, P.upper_tail_sup 0 (q' l) := fun l => (P.iff_le_valuation (q_ne_zero_3 l)).2 (by rw [h_base_change]; linarith [exists_orthogonal_nilpotent_element l])
  have h_eq_q : ∀ l, q l = q' l * t ^ e := fun l => by
    rw [h_forall_a_b, mul_assoc, ← zpow_add₀ height_of_finite_family_nonneg, neg_add_cancel, zpow_zero, mul_one]
  set c : Fin r → k := fun l => P.val (q' l) with h_c_def_4
  have hc0 : c l₀ ≠ 0 := by
    intro h
    have := P.val_residue_exists hC.val_residue_approx (h_upper_tail_sup_10 l₀)
    rw [show P.val (q' l₀) = 0 from h, map_zero, sub_zero, P.iff_le_valuation (q_ne_zero_3 l₀), h_base_change] at this
    omega
  set w : Q.G := ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) * Q.j (q' l) with h_w_def_2
  have iota_sum_eq_j_pow : Q.ι (∑ l, u l ⊗ₜ[k] q l) = Q.j t ^ e * w := by
    rw [h_w_def_2, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [extension_frame_data.iota_tmul_eq, h_eq_q l, map_mul, map_zpow₀]
    ring
  have h_exp_le_w : P'.upper_tail_sup 0 w := P'.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ 0 _ fun l _ => by
    simpa using P'.field_valuation_mul hM (P'.zero_algebraMap hC.trivial_on_base _) (h_tail_sup_map _ (h_upper_tail_sup_10 l))
  have h_val_ext_2 : P'.val w = Q.i (∑ l, c l • u l) := by
    rw [map_sum]
    apply P'.val_one_eq hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
    have e1 : w - algebraMap Q.Φ Q.G (∑ l, Q.i (c l • u l)) = ∑ l, algebraMap Q.Φ Q.G (Q.i (u l)) *
        (Q.j (q' l) - algebraMap Q.Φ Q.G (P'.val (Q.j (q' l)))) := by
      rw [h_w_def_2, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_result_3 _ (h_upper_tail_sup_10 l), map_smul, Algebra.smul_def, h_c_def_4]
      simp only [map_mul, mul_sub]
      ring
    rw [e1]
    refine P'.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ 1 _ fun l _ => ?_
    simpa using P'.field_valuation_mul hM (P'.zero_algebraMap hC.trivial_on_base _) (P'.val_residue_exists hC.val_residue_approx (h_tail_sup_map _ (h_upper_tail_sup_10 l)))
  have cons_le_sum_pairs : P'.val w ≠ 0 := by
    rw [h_val_ext_2]
    intro h
    have h2 : ∑ l, c l • u l = 0 := Q.i.toRingHom.injective (by simpa using h)
    exact hc0 (Fintype.linearIndependent_iff.1 hu c h2 l₀)
  have hw0 : w ≠ 0 := fun h => cons_le_sum_pairs (by
    rw [h]; exact P'.val_one_eq hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (c := 0) (Or.inl (by simp)))
  have h_intro_88 : P'.to_fin_conversion w = 0 := by
    have h0 := (P'.iff_le_valuation hw0).1 h_exp_le_w
    by_contra kernel_nonzero
    apply cons_le_sum_pairs
    exact P'.val_one_eq hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (c := 0) (Or.inr (by rw [map_zero, sub_zero]; omega))
  have h_jt_ne_zero : Q.j t ^ e ≠ 0 := zpow_ne_zero _ (h_ne_erase t height_of_finite_family_nonneg)
  have h_base_change_eq_3 : P'.to_fin_conversion (Q.ι (∑ l, u l ⊗ₜ[k] q l)) = e := by
    rw [iota_sum_eq_j_pow, hM Q.Φ Q.G P' _ _ h_jt_ne_zero hw0, P'.valuation_int_pow_scales hM (h_ne_erase t height_of_finite_family_nonneg), hP t, ht, h_intro_88]
    ring
  have dual_alg_hom : Q.ι (∑ l, u l ⊗ₜ[k] q l) ≠ 0 := by rw [iota_sum_eq_j_pow]; exact mul_ne_zero h_jt_ne_zero hw0
  have h_conjugation : -E P ≤ e := (P.iff_le_valuation (zero_character_bounded_denominator l₀)).1 ((hC.valuation_ring_membership k F _ _).1 (h_q_exists_10 l₀) P)
  set E₁ : divisor_data k F := E + Finsupp.single P (-e - E P) with h_approx_condition
  have h_full_commutation : ∀ l, q l ∈ bounded_element_submodule k E₁ := by
    intro l
    refine (hC.valuation_ring_membership k F _ _).2 fun P'' => ?_
    by_cases h_closed_ball_prop : P'' = P
    · rw [h_closed_ball_prop, h_approx_condition, Finsupp.add_apply, Finsupp.single_eq_same]
      exact (P.iff_le_valuation (zero_character_bounded_denominator l)).2 (by have := exists_orthogonal_nilpotent_element l; omega)
    · rw [h_approx_condition, Finsupp.add_apply, Finsupp.single_eq_of_ne h_closed_ball_prop, add_zero]
      exact (hC.valuation_ring_membership k F _ _).1 (h_q_exists_10 l) P''
  set D₀ : divisor_data k F := (12 : ℤ) • X.K - E with h_eventually_2
  set D₁ : divisor_data k F := (12 : ℤ) • X.K - E₁ with obtain_extra
  have h_cond : (2 : ℤ) ≤ genus_2 k F := by exact_mod_cast hg
  have h_log_le_linear := hC.rank_formula_3 k F X
  have total_degree_nonneg : D₀.degree_2 = 12 * (2 * genus_2 k F - 2) - E.degree_2 := by rw [h_eventually_2, degree_sub, degree_smul, h_log_le_linear]
  have h_last_component_33 : D₁.degree_2 = 12 * (2 * genus_2 k F - 2) - (E.degree_2 - e - E P) := by
    rw [obtain_extra, h_approx_condition, degree_sub, degree_smul, h_log_le_linear, add_is_additive, witt_vector_single_valuation]; ring
  obtain ⟨-, -, -, h_d0_property, -, -, -⟩ := (h_bound_39 k F X).2 D₀
  obtain ⟨η, hη, h_cc_nonzero⟩ := h_d0_property (by rw [total_degree_nonneg]; linarith)
  obtain ⟨-, -, -, -, not_bounded_algebraic_dep, -, -⟩ := (h_bound_39 k F X).2 D₁
  obtain ⟨η', eta_bound, h_eta_pos_3, h_last_5⟩ := not_bounded_algebraic_dep (by rw [h_last_component_33]; linarith) P
  have h_d1_eq : D₁ P = 12 * X.K P + e := by
    rw [obtain_extra, h_approx_condition]
    simp [Finsupp.single_eq_same]
  refine ⟨η ⊗ₜ[k] η' * ∑ l, u l ⊗ₜ[k] q l, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine pure_tensor_in_box_submodule ?_ ?_
    · have := ((h_bound_39 k F X).2 D₀).2.1 E η hη (u l) (u_exists_x l)
      rwa [h_eventually_2, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
    · have := ((h_bound_39 k F X).2 D₁).2.1 E₁ η' eta_bound (q l) (h_full_commutation l)
      rwa [obtain_extra, sub_add_cancel, ← add_zero ((12 : ℤ) • X.K)] at this
  · have := (hL k F X.D 1 η η' i _ pfaffian_as_determinant_of_submatrix).1
    rwa [one_smul] at this
  · have h_alg_map_ne_zero_2 : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]
      exact fun h => h_cc_nonzero (Q.i.toRingHom.injective (by simpa using h))
    intro h
    have := congrArg Q.ι h
    rw [map_mul, extension_frame_data.iota_tmul_eq, map_zero] at this
    exact mul_ne_zero (mul_ne_zero h_alg_map_ne_zero_2 (h_ne_erase η' h_eta_pos_3)) dual_alg_hom this
  · have h_alg_map_ne_zero_2 : Q.i η ≠ 0 := fun h => h_cc_nonzero (Q.i.toRingHom.injective (by simpa using h))
    have hc : algebraMap Q.Φ Q.G (Q.i η) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap Q.Φ Q.G).injective]; exact h_alg_map_ne_zero_2
    rw [map_mul, extension_frame_data.iota_tmul_eq, hM Q.Φ Q.G P' _ _ (mul_ne_zero hc (h_ne_erase η' h_eta_pos_3)) dual_alg_hom,
      hM Q.Φ Q.G P' _ _ hc (h_ne_erase η' h_eta_pos_3), hC.trivial_on_base Q.Φ Q.G P' _ h_alg_map_ne_zero_2, hP η', h_base_change_eq_3]
    rw [h_d1_eq] at h_last_5
    linarith

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
