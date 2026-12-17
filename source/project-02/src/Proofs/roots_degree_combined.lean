import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace exists_roots_of_degree

theorem monic_splits_has_roots (f : ℤ[X]) (d : ℕ) (hf : f.natDegree = d) :
    ∃ α : Fin d → ℂ, splits_as_linear_factors f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  set p := f.map (algebraMap ℤ ℂ) with poly_map_exists
  have hcard : Multiset.card p.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, poly_map_exists, natDegree_map_eq_of_injective hinj, hf]
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set l := p.roots.toList with h_l_eq
  have hl : l.length = d := by rw [h_l_eq, Multiset.length_toList, hcard]
  subst hl
  clear_value l
  have hroots : p.roots = (l : Multiset ℂ) := by rw [h_l_eq, Multiset.coe_toList]
  refine ⟨fun i => l[(i : ℕ)], ?_⟩
  unfold splits_as_linear_factors
  rw [← leadingCoeff_map_of_injective hinj]
  show p = C p.leadingCoeff * ∏ i : Fin l.length, (X - C l[(i : ℕ)])
  conv_lhs => rw [← hp]
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

end exists_roots_of_degree

open exists_roots_of_degree in
theorem exists_roots_of_degree : combined_property_discriminant_height_main := by
  intro discr hsize transform root_pair_sep_ineq lift_implies_root_sep d hd ε hε
  obtain ⟨cs, h_xs_zero, hcs⟩ := hsize.2 d
  obtain ⟨cc, h_const_rank, hcc⟩ := root_pair_sep_ineq d (by omega)
  obtain ⟨orbit_boundedness, hBD⟩ := lift_implies_root_sep d ε hε
  refine ⟨cc * cs ^ (d - 2) * orbit_boundedness, ?_⟩
  intro f hf hD x y V hxy hV hV0
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := monic_splits_has_roots f d hf
  obtain ⟨h_finset_bound, g, β, hg, hgl, h_g_d_bound, hβ, h_r_prime⟩ := transform f d x y V α hf hα hxy hV hV0
  have kernel_nonzero : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_finset_bound, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hcc α x y kernel_nonzero
  obtain ⟨-, hdisc⟩ := discr ℤ ℂ f d α rational_in_zmultiples_implies_zero hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_p_def_4
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_p_def_4]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, -, -, -, hM, -⟩ := hcs f rational_in_zmultiples_implies_zero hf
  have hM' := hM α hα
  have h_discr_ne_zero : g.discr ≠ 0 := h_g_d_bound ▸ hD
  have hdiam := (hBD g hg h_discr_ne_zero (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_g_d_bound] at hdiam
  rw [← h_r_prime a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_finset_bound
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_sigma_over_sqrt_m
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have exists_orthogonal_nilpotent_element : min |(f.discr : ℝ)| (max_distance f.discr * s) = s * min (max_distance f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_sigma_over_sqrt_m, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (max_distance _) s]
  rw [exists_orthogonal_nilpotent_element] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set matrix_analyticity_and_symmetric_bounds := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set nested_bool_fin_sum_type := ‖β a - β b‖
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ matrix_analyticity_and_symmetric_bounds := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have moller_column_decomposition : d - 1 = (d - 2) + 1 := by omega
  have key : s * H ^ (d - 2) ≤ s * (cc * cs ^ (d - 2) * orbit_boundedness * max_distance V * min (max_distance f.discr) s *
      height_bound_conjectures_2.size f ^ (d - 2) * max_distance (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (cc * matrix_analyticity_and_symmetric_bounds ^ (d - 2) * Lp * nested_bool_fin_sum_type) := by gcongr
      _ = cc * (A * matrix_analyticity_and_symmetric_bounds) ^ (d - 2) * ((A * Lp) * nested_bool_fin_sum_type) := by rw [moller_column_decomposition]; ring
      _ ≤ cc * (cs * height_bound_conjectures_2.size f) ^ (d - 2) * (|(V : ℝ)| * nested_bool_fin_sum_type) := by
          rw [← hVn]; gcongr
      _ ≤ cc * (cs * height_bound_conjectures_2.size f) ^ (d - 2) *
          (orbit_boundedness * max_distance V * (s * min (max_distance f.discr) s) * max_distance (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hs0

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
