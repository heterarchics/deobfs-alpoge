module

public import Proofs.symplectic_theta_conjecture

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma gauss_sum_quadratic_form_splitting {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    {u α' w β' b tower_function_growth_tower_construction v : Fin g → ℂ} (hw : w = u + α') (hb : tower_function_growth_tower_construction = β' + b)
    (boolean_component_weight : v = τ *ᵥ α' + β' + b) :
    exp (Real.pi * I * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * (w ⬝ᵥ tower_function_growth_tower_construction)) =
      exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))) *
        exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ v)) := by
  subst hw hb boolean_component_weight
  have hsym : α' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linear_combination (Real.pi * I) * hsym

private lemma modular_bound_for_fin2 {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    m * ((a : ℕ) + 2 * (b : ℕ)) < 4 * m := by
  fin_cases a <;> fin_cases b <;> simp <;> omega

private def embed_fin2_to_fin4 {m : ℕ} (hm : 0 < m) (e h : derivation_rank_kernel_structure g 2) :
    derivation_rank_kernel_structure g (4 * m) :=
  (fun j => ⟨m * ((e.1 j : ℕ) + 2 * (h.1 j : ℕ)), modular_bound_for_fin2 hm _ _⟩,
    fun j => ⟨m * ((e.2 j : ℕ) + 2 * (h.2 j : ℕ)), modular_bound_for_fin2 hm _ _⟩)

private def scaled_matrix_vector_shift (τ : Matrix (Fin g) (Fin g) ℂ) (e : derivation_rank_kernel_structure g 2) : Fin g → ℂ :=
  τ *ᵥ (fun j => ((e.1 j : ℕ) : ℂ) / 4) + fun j => ((e.2 j : ℕ) : ℂ) / 4

private lemma inverse_of_scaled_construction {m : ℕ} (hm : 0 < m) (e h : derivation_rank_kernel_structure g 2) :
    mod2_reduction (4 * m) (embed_fin2_to_fin4 hm e h) = (fun j => (e.1 j : ℕ), fun j => (e.2 j : ℕ)) := by
  have key : ∀ a b : Fin 2, 4 * (m * ((a : ℕ) + 2 * (b : ℕ))) / (4 * m) % 2 = a := by
    intro a b
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    omega
  ext j
  · exact key (e.1 j) (h.1 j)
  · exact key (e.2 j) (h.2 j)

private lemma scaled_construction_satisfies_property {m : ℕ} (hm : 0 < m) (e h : derivation_rank_kernel_structure g 2) :
    divisibility_condition_gaussian_theta_transformations (4 * m) (embed_fin2_to_fin4 hm e h) := by
  intro j
  refine ⟨⟨(e.1 j : ℕ) + 2 * (h.1 j : ℕ), ?_⟩, ⟨(e.2 j : ℕ) + 2 * (h.2 j : ℕ), ?_⟩⟩ <;>
    simp only [embed_fin2_to_fin4] <;> ring

private lemma scaled_construction_factors_through_simplified {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (e h : derivation_rank_kernel_structure g 2) :
    ∃ K : ℂ, K ≠ 0 ∧ theta_series_zero_linear_term (4 * m) τ (embed_fin2_to_fin4 hm e h) =
      K * theta_series_with_shift_gaussian_theta_transformations_3 2 τ (scaled_matrix_vector_shift τ e) h := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set α' : Fin g → ℂ := fun j => ((e.1 j : ℕ) : ℂ) / 4
  set β' : Fin g → ℂ := fun j => ((e.2 j : ℕ) : ℂ) / 4
  set b : Fin g → ℂ := fun j => ((h.2 j : ℕ) : ℂ) / 2
  refine ⟨exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))),
    exp_ne_zero _, ?_⟩
  unfold theta_series_zero_linear_term theta_series_with_shift_gaussian_theta_transformations_3
  rw [← tsum_mul_left]
  refine tsum_congr fun n => gauss_sum_quadratic_form_splitting hτ ?_ ?_ ?_
  · funext j
    simp only [embed_fin2_to_fin4, Pi.add_apply, α']
    push_cast
    field_simp
    ring
  · funext j
    simp only [embed_fin2_to_fin4, Pi.add_apply, Pi.zero_apply, β', b]
    push_cast
    field_simp
    ring
  · funext j
    simp only [scaled_matrix_vector_shift, Pi.add_apply, α', β', b]
    push_cast
    ring

public theorem level_two_implies_main_nonvanishing : level_two_nonvanishing_implies_divisible_level_nonvanishing := by
  intro H g M hM h4 τ hτ
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  choose if_then_pick generic_point_eq using fun e : derivation_rank_kernel_structure g 2 => H g τ hτ (scaled_matrix_vector_shift τ e)
  refine ⟨Finset.univ.image fun e => embed_fin2_to_fin4 hm e (if_then_pick e), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    exact scaled_construction_satisfies_property hm e (if_then_pick e)
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    rw [inverse_of_scaled_construction]
    exact fun j => ⟨(e.1 j).isLt, (e.2 j).isLt⟩
  · intro c hc c' hc' hcc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [inverse_of_scaled_construction, inverse_of_scaled_construction, Prod.mk.injEq] at hcc
    have : e = e' := Prod.ext (funext fun j => Fin.ext (congrFun hcc.1 j))
      (funext fun j => Fin.ext (congrFun hcc.2 j))
    rw [this]
  · intro p hp
    let e : derivation_rank_kernel_structure g 2 := (fun j => ⟨p.1 j, (hp j).1⟩, fun j => ⟨p.2 j, (hp j).2⟩)
    refine ⟨embed_fin2_to_fin4 hm e (if_then_pick e), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ e)), ?_⟩
    rw [inverse_of_scaled_construction]
  · simp only [product_of_variables_gaussian_theta_transformations, map_prod, eval_X, eval_tau_at_c]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨K, hK, hθ⟩ := scaled_construction_factors_through_simplified hm hτ.1 e (if_then_pick e)
    rw [hθ]
    exact mul_ne_zero hK (generic_point_eq e)

end bounded_height_framework.gaussian_theta_transformations
