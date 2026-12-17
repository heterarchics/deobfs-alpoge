import Proofs.weil_height_norm_bounds
import Proofs.abc_height_conjecture
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField

theorem height_basic_identities (F : Type) [Field F] [NumberField F] (y : F) :
    diophantine_approximation_height_bounds.ht (y + 1) ≤ diophantine_approximation_height_bounds.ht y + Real.log 2 ∧ diophantine_approximation_height_bounds.ht (2 * y) ≤ diophantine_approximation_height_bounds.ht y + Real.log 2 ∧
      diophantine_approximation_height_bounds.ht y⁻¹ = diophantine_approximation_height_bounds.ht y ∧ diophantine_approximation_height_bounds.ht (y ^ 2) = 2 * diophantine_approximation_height_bounds.ht y ∧
      diophantine_approximation_height_bounds.ht (-y) = diophantine_approximation_height_bounds.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have level_weight : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, level_weight] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, level_weight] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold diophantine_approximation_height_bounds.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem height_mobius_transform_bound {F : Type} [Field F] [NumberField F] (y : F) :
    diophantine_approximation_height_bounds.ht (2 * (1 + y)⁻¹ - 1) ≤ diophantine_approximation_height_bounds.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := height_basic_identities F y
  obtain ⟨-, -, B, -, -⟩ := height_basic_identities F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := height_basic_identities F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := height_basic_identities F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := height_basic_identities F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := height_basic_identities F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc diophantine_approximation_height_bounds.ht (2 * (1 + y)⁻¹ - 1) = diophantine_approximation_height_bounds.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ diophantine_approximation_height_bounds.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ diophantine_approximation_height_bounds.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ diophantine_approximation_height_bounds.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = diophantine_approximation_height_bounds.ht y + 3 * Real.log 2 := by ring

theorem height_transformation_bounds {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * diophantine_approximation_height_bounds.ht X - 5 ≤ diophantine_approximation_height_bounds.ht (harmonic_mean_like X) ∧ diophantine_approximation_height_bounds.ht (harmonic_mean_like X) ≤ 2 * diophantine_approximation_height_bounds.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have nonvanishing_log_representation : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with h_y_def_3
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [h_y_def_3, add_sub_cancel]
    field_simp
    ring
  have energy_approx_eq : harmonic_mean_like X = -(Y ^ 2) + 1 := by
    rw [harmonic_mean_like, h_y_def_3]
    field_simp
    ring
  have hY := height_mobius_transform_bound Y
  rw [hXY] at hY
  have hX' := height_mobius_transform_bound X
  rw [← h_y_def_3] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := height_basic_identities F Y
  obtain ⟨independent_set_extension_defect_element, -, -, -, -⟩ := height_basic_identities F (-(Y ^ 2))
  obtain ⟨-, -, -, -, derivation_integrality⟩ := height_basic_identities F (Y ^ 2)
  obtain ⟨eval_subst_valuation, -, -, -, -⟩ := height_basic_identities F (-harmonic_mean_like X)
  obtain ⟨-, -, -, -, gl_lift_valuation_cover⟩ := height_basic_identities F (harmonic_mean_like X)
  rw [← energy_approx_eq, derivation_integrality, hsq] at independent_set_extension_defect_element
  rw [show -harmonic_mean_like X + 1 = Y ^ 2 by rw [energy_approx_eq]; ring, gl_lift_valuation_cover, hsq] at eval_subst_valuation
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' independent_set_extension_defect_element eval_subst_valuation

end multivariate_polynomial_homogeneous.weil_height_bounds_2
