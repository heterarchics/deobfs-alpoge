import Proofs.reduced_triangular_bound
import Proofs.height_upper_bound

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.N
open matrix_quadratic_form_bounds.extended_scheme_height_properties bounded_height_framework.gaussian_theta_transformations Matrix Complex

section
open matrix_quadratic_forms NumberField Module

def N_factorial_bound (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  def_factorial_power_bound g * (adjoin_finite_rank G (tower_degree_bound_matrix_quadratic_forms g (def_factorial_power_bound g)) g (def_factorial_power_bound g)).factorial
def step_family (G : ℕ → ℕ) (g : ℕ) : ℕ := schmidt_evertse_ferretti_toolkit.bound G (size (tower_degree_bound_matrix_quadratic_forms g (def_factorial_power_bound g)) g (def_factorial_power_bound g))
def N_sum_bound (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (step_family G g), G n + 1
def N_combined_bound (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  step_family G g * (multivariable_power_series_bounds.auxiliary_height_coefficient (aux_total_bound_g_M_R g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (step_family G g), G n

theorem factorial_bound_is_positive (G : ℕ → ℕ) (g : ℕ) : 0 < N_factorial_bound G g := by unfold N_factorial_bound def_factorial_power_bound; positivity

theorem divisibility_implies_representation {G : ℕ → ℕ} (h : elimination_height_bounds.determinant_height_bound_statement G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : N_factorial_bound G g ∣ M) : height_bound_property_matrix_quadratic_forms_2 g M fun d => N_combined_bound G g M * d ^ N_sum_bound G g := by
  have triangular_action_conditions : def_factorial_power_bound g ≠ 0 := by unfold def_factorial_power_bound; positivity
  have bilinear_trace_bound : 4 ∣ def_factorial_power_bound g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := divisibility_bound_with_sum h symmetric_matrix_vanishing_condition_holds height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3
    (final_conclusion_matrix_quadratic_forms_2 symmetric_matrix_vanishing_condition_holds height_bounded_proportional_point_exists weighted_homogeneous_nonvanishing_matrix_quadratic_forms_3) (even_iff_two_dvd.2 (dvd_trans (by norm_num) bilinear_trace_bound))
    ((matrix_set_nonempty g).period_lattice_property theta_quasi_periodicity_holds reduction_implies_equivalence_holds triangular_action_conditions) M0 hM
    ((matrix_set_nonempty g).divisibility_conclusion theta_quasi_periodicity_holds reduction_implies_equivalence_holds theta_nonvanishing_holds derivation_nilpotence_bounded_matrix_quadratic_forms tangent_approximation_property_holds (by positivity) M0 bilinear_trace_bound
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [N_combined_bound, N_sum_bound, ← step_family, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem representation_implies_property {tag_of B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < tag_of g)
    (h : ∀ g M, M ≠ 0 → tag_of g ∣ M → matrix_quadratic_forms.height_bound_property_matrix_quadratic_forms_2 g M fun d => A' g M * d ^ B' g) : log_height_bound_siegel_theta_bound tag_of A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
  choose n hn using fun i => symmetric_tau_power_decay (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← exp_mul_int]
    refine Eq.trans ?_ (exp_int_one 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (prod_pow_units.symm c) / ζ ^ n (prod_pow_units.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ring_automorphism_lifting.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, rational_theta_series M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := prod_pow_units.surjective c
      have h1 : algebraMap k ℂ (y i) = rational_theta_series M τ i / rational_theta_series M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := complex_exp_ne_zero_torus_fourier_theta_series (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : shift_pair g M => y (prod_pow_units.symm c) / ζ ^ n (prod_pow_units.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (prod_pow_units (g := g) (M := M)).symm y]
    refine matrix_quadratic_forms.logHeight_eq_of_absVal_eq fun v c => ?_
    have boolean_component_weight : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, boolean_component_weight, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

theorem size_function_has_property : log_height_bound_siegel_theta_bound (N_factorial_bound iterated_growth_bounds.size) (N_combined_bound iterated_growth_bounds.size) (N_sum_bound iterated_growth_bounds.size) :=
  representation_implies_property (factorial_bound_is_positive _) (divisibility_implies_representation iterated_growth_bounds.size_product_property)

end matrix_quadratic_form_bounds.N
