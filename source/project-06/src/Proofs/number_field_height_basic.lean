import Proofs.number_field_height_bound_3

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.field_jacobian_criterion_main (tale_point_data conductor_sum existence_of_auxiliary_data_solution_point_auxiliary_data)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.iterate_growth_bounds_3 (g_lower_bound_linear pointwise_domination system_condition_monotone_degree)

private theorem discriminant_nonneg_number_field_height_bound (F : Type) [Field F] [NumberField F] : 0 ≤ bounded_height_framework.algebraic_number_theory_minkowski.height_bound_constant_def F := by
  unfold bounded_height_framework.algebraic_number_theory_minkowski.height_bound_constant_def bounded_height_framework.algebraic_number_theory_minkowski.normalized_log_discriminant_algebraic_number_theory_minkowski
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem monotone_number_field_degree_bound {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : height_bound_exists_diophantine_approximation_framework_2 e R t) : height_bound_exists_diophantine_approximation_framework_2 e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem one_le_height_bound {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ conductor_sum c := by
  unfold bounded_height_framework.field_jacobian_criterion_main.conductor_sum
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => height_nonneg_height_reduction_main_theorem (c k)]

theorem linear_combination_of_decomposition_components : cone_module_product_expansion := by
  intro h_finite_dim hSE h_holomorphic_inv h_log_le_2 _ hT main_implication_3 h_kernel_bound_3 a G G' reduce_polynomial_identity_to_S h_smooth_param h_dim_bound_2 h_tau_2 h_moment_condition F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize h_extra_17
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have one_le_h : 1 ≤ conductor_sum c₀ := one_le_height_bound c₀
  have he₀ : 0 ≤ bounded_height_framework.algebraic_number_theory_minkowski.height_bound_constant_def F := discriminant_nonneg_number_field_height_bound F
  have hgg : G g ≤ G' g := pointwise_domination reduce_polynomial_identity_to_S g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have nonneg_cast : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases h_smooth_param F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize h_extra_17 with hrel | ⟨γ, _, 𝒮, c, ϑ, h_intro_68, hc, complex_sign_to_zmod2, hreg, hypothesis_name,
    hq, h_reg_3, hlast⟩
  · refine Or.inr (Or.inl (monotone_number_field_degree_bound hgg ?_ hrel))
    exact (h_log_le_2 a G G' reduce_polynomial_identity_to_S g (card σ) r 𝓛.s (conductor_sum c₀) _ 0 hs ha one_le_h he₀ le_rfl
      (mul_nonneg nonneg_cast (mul_nonneg nonneg_cast (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := g_lower_bound_linear reduce_polynomial_identity_to_S.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, h_kappa_prop, hY⟩ := h_tau_2 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (system_condition_monotone_degree 𝒮 ρ h1 h_intro_68)
  rcases hSE hT a G G' reduce_polynomial_identity_to_S h_dim_bound_2 h_moment_condition F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' h_intro_68 complex_sign_to_zmod2 hreg hypothesis_name hι h_kappa_prop
      (fun S _ _ c z q t₀ h_total_degree_bound_4 hw => (hY S c).1 z q t₀ h_total_degree_bound_4 hw) with h_extra_26 | h_solution_exists
  · exact Or.inl h_extra_26
  obtain ⟨E, _, _, _, im_norm_product_bound, z, q, t₀, h_total_degree_bound_4, hw, total_coeff_degree, hcard, aux_bound, hzy, hq_mem⟩ :=
    h_holomorphic_inv main_implication_3 F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι h_kappa_prop (fun S _ _ c y hy => (hY S c).2 y hy) h_solution_exists
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => height_nonneg_height_reduction_main_theorem (c j)
  have h_s_le_bound : S ≤ G g * (G g * conductor_sum c₀) := by
    calc S ≤ ∑ _j : γ, (G g * conductor_sum c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * conductor_sum c₀) := by simp
      _ ≤ G g * (G g * conductor_sum c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_intro_68.1) (mul_nonneg nonneg_cast (by linarith))
  obtain ⟨h_first_result, term_vtivpy, h_reduce_poly_id⟩ := h_log_le_2 a G G' reduce_polynomial_identity_to_S g (card σ) r 𝓛.s (conductor_sum c₀) _ S hs ha one_le_h he₀ hS0 h_s_le_bound
  have bilinear_form_action_on_e_j : 1 ≤ option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) := by
    unfold option_elimination_reduction.aux_bound_exp
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (option_elimination_reduction.aux_bound_exp (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast bilinear_form_action_on_e_j)
    nlinarith
  obtain ⟨z', h_z_prime, span_quotient_mk_eq_bot, norm_product_bound⟩ := h_kernel_bound_3 F γ σ E 𝓛.s r (G (G g)) (tower_bound_exponent_number_field_height_bound G g (card σ) r 𝓛.s) 𝒮 ρ c _ im_norm_product_bound
    z q t₀ h_total_degree_bound_4 hw (total_coeff_degree.trans (by unfold tower_bound_exponent_number_field_height_bound; omega)) (hcard.trans (by unfold tower_bound_exponent_number_field_height_bound; omega))
    (by unfold tower_bound_exponent_number_field_height_bound; omega) hh aux_bound hzy hq_mem
  have le_max_left_2 : 0 ≤ height_bound_real_value G g (card σ) r 𝓛.s S (bounded_height_framework.algebraic_number_theory_minkowski.height_bound_constant_def F) := by
    unfold height_bound_real_value
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ h_total_degree_bound_4 (height_bound_real_value G g (card σ) r 𝓛.s S (bounded_height_framework.algebraic_number_theory_minkowski.height_bound_constant_def F)) h_z_prime hw.2.1
      span_quotient_mk_eq_bot with hrel | h_deformation
  · exact Or.inr (Or.inl (monotone_number_field_degree_bound hgg term_vtivpy hrel))
  refine Or.inr (Or.inr ?_)
  exact h_finite_dim a G G' reduce_polynomial_identity_to_S F γ σ r g 𝓛 c₀ x V A ha h_extra_17 ρ hρ 𝒮 c t ϑ _ _ rfl h_intro_68 le_max_left_2 h_first_result
    (fun k => (hc k).trans h_reduce_poly_id) hreg hypothesis_name hq h_reg_3 z' h_z_prime h_deformation (norm_product_bound t ϑ hreg)

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound
