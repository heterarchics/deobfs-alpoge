import Proofs.height_defect_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

namespace ratio_mod_p

theorem extremal_degree_bound (h x y a μ η r1 R G g : ℝ) (hη : 0 < η) (eta_le_one_2 : η ≤ 1)
    (ha : 0 ≤ a) (hr1 : 1 ≤ r1) (hR : r1 ≤ R) (hG : G = μ * r1 + g) (hg : 0 ≤ g)
    (h_valuation_eq : μ ≤ a) (hμ : -η ≤ μ) (hx : h * r1 * x ≤ η + (μ * r1) ^ 2)
    (hy : h * y ≤ (μ + η) * g) :
    h * (x + y) ≤ a * G + η * (1 + R * (a + 1) + G + R) := by
  have h1 : h * x ≤ η + μ ^ 2 * r1 := by
    by_cases hc : h * x ≤ μ ^ 2 * r1
    · linarith
    · replace hc := (not_le.mp hc)
      have hc' : 0 ≤ h * x - μ ^ 2 * r1 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) hc']
  have h2 : μ ^ 2 ≤ a * μ + η * (a + η) := by
    have h_eta_prop : 0 ≤ η * (a + η) := by positivity
    by_cases hm : 0 ≤ μ
    · nlinarith [mul_nonneg hm (sub_nonneg.2 h_valuation_eq)]
    · replace hm := (not_le.mp hm)
      have e1 : -μ ≤ η := by linarith
      have e2 : a - μ ≤ a + η := by linarith
      have eval_one_neg_three_sum_twelve : 0 ≤ a - μ := by linarith
      nlinarith [mul_le_mul e1 e2 eval_one_neg_three_sum_twelve hη.le]
  have hr0 : 0 ≤ r1 := by linarith
  have h3 : μ ^ 2 * r1 ≤ a * μ * r1 + R * (η * (a + η)) := by
    have h_eta_prop : 0 ≤ η * (a + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, mul_le_mul_of_nonneg_right hR h_eta_prop]
  have h4 : (μ + η) * g ≤ a * g + η * g := by nlinarith [mul_le_mul_of_nonneg_right h_valuation_eq hg]
  have h5 : η * g ≤ η * (G + η * R) := by
    have : g ≤ G + η * R := by nlinarith [mul_le_mul_of_nonneg_left hR hη.le]
    exact mul_le_mul_of_nonneg_left this hη.le
  have r_nonneg : 0 ≤ R := by linarith
  have reduction_coordinate_height_dichotomy : η * (η * R) ≤ η * R := by
    have : η * R ≤ R := by nlinarith [mul_le_mul_of_nonneg_right eta_le_one_2 r_nonneg]
    nlinarith [mul_le_mul_of_nonneg_left this hη.le]
  have h7 : R * (η * (a + η)) ≤ η * (R * (a + 1)) := by
    have : a + η ≤ a + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg r_nonneg hη.le)
    nlinarith
  nlinarith

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

theorem chi_additive_decomposition (Z : height_data_structure_scheme_height_bounds K W N) (A A₁ : Submodule K W) :
    sup_value Z 0 A ⊤ = sup_value Z 0 A A₁ + sup_value Z 0 A₁ ⊤ := by
  simp only [sup_value, map_sub, zero_mul, add_zero]
  ring

theorem chi_nonneg (Z : height_data_structure_scheme_height_bounds K W N) (morphism_evaluation_at_points : Z.entropy_admissibility) (A : Submodule K W) :
    0 ≤ sup_value Z 0 A ⊤ := by
  have := morphism_evaluation_at_points.pos A
  simp only [sup_value, map_sub, zero_mul, add_zero]
  linarith

theorem h_vanishes_on_U (hI : index_type_resolution_approximation_system) (hF : congruence_subgroups_units) (Z : height_data_structure_scheme_height_bounds K W N) (morphism_evaluation_at_points : Z.entropy_admissibility) :
    ∀ k : ℕ, ∀ A : Submodule K W, finrank K W - finrank K A = k → ∀ a : ℝ,
      (∀ A'', A ≤ A'' → sup_value Z 0 A A'' ≤ a * rank_in_subset A A'') →
        Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * sup_value Z 0 A ⊤ := by
  have := morphism_evaluation_at_points.fin
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk a hA
  by_cases htop : A = ⊤
  · subst htop
    simp [sup_value]
  obtain ⟨_, hs, -, -⟩ := hI K W N Z morphism_evaluation_at_points
  have hlt : A < ⊤ := lt_top_iff_ne_top.2 htop
  have support_finite_2 : finrank K A < finrank K (⊤ : Submodule K W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hR1 : 1 ≤ rank_in_subset A (⊤ : Submodule K W) := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Nat.succ_le_of_lt support_finite_2
    simp only [rank_in_subset]
    linarith
  have h_min_spec := chi_nonneg Z morphism_evaluation_at_points A
  have ha : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := hA ⊤ le_top
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < rank_in_subset A ⊤)
    linarith
  set R := rank_in_subset A (⊤ : Submodule K W) with r_def
  set G := sup_value Z 0 A ⊤ with h_zero
  set power_bound_property : ℝ := 1 + R * (a + 1) + G + R with hKc
  have hK : 0 < power_bound_property := by
    have : 0 ≤ R * (a + 1) := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min 1 (ε / power_bound_property) with eta_def_2
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have eta_le_one_2 : η ≤ 1 := min_le_left _ _
  have h_eta_5 : η * power_bound_property ≤ ε := by
    have : η ≤ ε / power_bound_property := min_le_right _ _
    exact (le_div_iff₀ hK).1 this
  obtain ⟨A₁, μ, hA₁, main_theorem_assembly_3, hμ, -, bound_monotone_exponent, hdisc⟩ := hF K W N Z morphism_evaluation_at_points A htop η hη
  have nonlattice_tuple_shift : finrank K A < finrank K A₁ := Submodule.finrank_lt_finrank_of_lt hA₁
  have h_minkowski_growth : finrank K A₁ ≤ finrank K W := Submodule.finrank_le A₁
  have hr1 : 1 ≤ rank_in_subset A A₁ := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K A₁ := by
      exact_mod_cast Nat.succ_le_of_lt nonlattice_tuple_shift
    simp only [rank_in_subset]
    linarith
  have hrR : rank_in_subset A A₁ ≤ R := by
    have : (finrank K A₁ : ℝ) ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Submodule.finrank_mono (le_top : A₁ ≤ ⊤)
    simp only [r_def, rank_in_subset]
    linarith
  have ih_result_5 := ih (finrank K W - finrank K A₁) (by omega) A₁ rfl (μ + η) bound_monotone_exponent
  have h_valuation_eq : μ ≤ a := by
    have h1 := hA A₁ hA₁.le
    rw [main_theorem_assembly_3] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hidx := hs 0 le_rfl (Z.c A₁ - Z.c A)
  simp only [mul_zero, zero_mul, add_zero] at hidx
  have comp_matrix_eq : Z.B Z.H (Z.c A₁ - Z.c A) = μ * rank_in_subset A A₁ := by
    rw [← main_theorem_assembly_3]
    simp only [sup_value, zero_mul, add_zero]
  rw [comp_matrix_eq] at hidx
  have hx : Z.B Z.H Z.H * rank_in_subset A A₁ * (Z.ch A₁ - Z.ch A) ≤ η + (μ * rank_in_subset A A₁) ^ 2 := by
    simp only [affine_ratio_map] at hdisc
    nlinarith
  have hg0 := chi_nonneg Z morphism_evaluation_at_points A₁
  have h_step_witness : G = μ * rank_in_subset A A₁ + sup_value Z 0 A₁ ⊤ := by
    rw [h_zero, chi_additive_decomposition Z A A₁, main_theorem_assembly_3]
  have key := extremal_degree_bound (Z.B Z.H Z.H) (Z.ch A₁ - Z.ch A) (Z.ch ⊤ - Z.ch A₁) a μ η (rank_in_subset A A₁) R G
    (sup_value Z 0 A₁ ⊤) hη eta_le_one_2 ha hr1 hrR h_step_witness hg0 h_valuation_eq hμ hx ih_result_5
  have : Z.ch A₁ - Z.ch A + (Z.ch ⊤ - Z.ch A₁) = Z.ch ⊤ - Z.ch A := by ring
  rw [this] at key
  linarith

end ratio_mod_p

theorem ratio_mod_p : base_implies_global_bound := by
  intro hI hF K W N _ _ _ _ _ Z morphism_evaluation_at_points A a hA
  exact ratio_mod_p.h_vanishes_on_U hI hF Z morphism_evaluation_at_points _ A rfl a hA

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
