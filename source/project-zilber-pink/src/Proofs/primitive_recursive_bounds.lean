module
public import Proofs.gaussian_theta_good_pair
public import Proofs.uniform_density_bound
public import Proofs.gaussian_theta_existence
public import Proofs.gaussian_theta_frame_lift
public import Proofs.gaussian_theta_bounds_2
public import Proofs.integral_closure_localization_2
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

private theorem nat_pow_primrec_gaussian_theta_transformations : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem factorial_is_primrec_root_height_bounds_3 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem triangular_number_is_primitive_recursive : Primrec triangular_number_gaussian_theta_transformations :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp .id (Primrec.nat_add.comp .id (.const 1))) (.const 2)

private theorem bound_expression_is_primitive_recursive : Primrec bound_expression := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (nat_pow_primrec_gaussian_theta_transformations.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (nat_pow_primrec_gaussian_theta_transformations.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (nat_pow_primrec_gaussian_theta_transformations.comp .id (.const 2))) (nat_pow_primrec_gaussian_theta_transformations.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (nat_pow_primrec_gaussian_theta_transformations.comp h2 .id) (.const 1))

private theorem factorial_bound_is_primitive_recursive : Primrec factorial_bound_gaussian_theta_transformations := by
  have hs : Primrec fun g : ℕ => triangular_number_gaussian_theta_transformations g + 1 := Primrec.nat_add.comp triangular_number_is_primitive_recursive (.const 1)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
    (factorial_is_primrec_root_height_bounds_3.comp hs)) hs) (nat_pow_primrec_gaussian_theta_transformations.comp (.const 2) hs)

private theorem discriminant_bound_is_primitive_recursive : Primrec₂ discriminant_bound_gaussian_theta_transformations_3 := by
  have local_cont_diff_congruence : Primrec fun p : ℕ × ℕ => p.2 ^ 2 := nat_pow_primrec_gaussian_theta_transformations.comp .snd (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 4 * p.1 * p.2 ^ 2 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 4) .fst) local_cont_diff_congruence)
  have h2 : Primrec fun p : ℕ × ℕ => 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) :=
    nat_pow_primrec_gaussian_theta_transformations.comp (.const 3)
      (Primrec.nat_add.comp .fst (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 16) .fst) local_cont_diff_congruence))
  have h3 : Primrec fun p : ℕ × ℕ => 48 * 3 ^ (p.1 + 16 * p.1 * p.2 ^ 2) * p.2 ^ 6 * factorial_bound_gaussian_theta_transformations p.1 :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 48) h2)
      (nat_pow_primrec_gaussian_theta_transformations.comp .snd (.const 6))) (factorial_bound_is_primitive_recursive.comp .fst)
  exact Primrec.nat_add.comp h1 h3

theorem computability_of_dual_property_bound : Computable dual_bound_is_twice_factorial_bound_times_expression :=
  (Primrec.nat_mul.comp (.const 2) (discriminant_bound_is_primitive_recursive.comp .id bound_expression_is_primitive_recursive)).to_comp.of_eq fun g =>
    (dual_bound_is_twice_factorial_bound_times_expression.eq_1 g).symm

theorem good_pair_condition_from_dual_bound {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hle : dual_bound_is_twice_factorial_bound_times_expression g ≤ M) :
    good_pair_condition_gaussian_theta_transformations_3 g (1 / bound_expression g) M := by
  have hD : (0 : ℝ) < bound_expression g := by exact_mod_cast bound_expression_is_positive g
  have hL : 2 * discriminant_bound_gaussian_theta_transformations_3 g (bound_expression g) ≤ M := (dual_bound_is_twice_factorial_bound_times_expression.eq_1 g).symm.trans_le hle
  refine ⟨one_div_pos.mpr hD, hM, h4, fun g' hg' => ?_, density_bound_gives_prop (bound_expression_is_positive g) (by omega),
    density_bound_gives_prop (bound_expression_is_positive g) (by omega)⟩
  refine (main_bound_with_explicit_constant g' hM h4).mono_order (one_div_le_one_div_of_le ?_ ?_)
  · exact_mod_cast bound_expression_is_positive g'
  · exact_mod_cast opaque_quantity_monotone_in_g hg'

theorem main_existence_of_four_properties : ∀ g : ℕ, 2 ≤ g → ∀ M : ℕ, 0 < M → dual_bound_is_twice_factorial_bound_times_expression g ≤ M → 4 ∣ M →
    (∃ T : ConeData g M, T.cyclotomic_specialization_structure) ∧ transcendence_degree_bound_gaussian_theta_transformations_4 g M ∧ frame_lift_property g M ∧
      linear_independence_preservation_gaussian_theta_transformations_3 g M := by
  intro g hg M hM hle h4
  have hL := good_pair_condition_from_dual_bound hM h4 hle
  have hF : ∀ g' ≤ g, all_properties_at_M g' M := fun g' hg' => lower_bound_implies_upper_bound (hL.mono hg')
  obtain ⟨hfin, pred_trace, -, -, log_height_rational_bound⟩ := hF g le_rfl
  exact ⟨exists_tower_with_property integral_closure_weighted_homogeneous.integrally_closed_extension_holds integral_closure_weighted_homogeneous.span_avoidance_regular_quotient_thm
    integral_closure_weighted_homogeneous.height_bound_from_codimension_two_thm integral_closure_weighted_homogeneous.smul_regular_spreading_thm hg hL hF, pred_trace, of_gaussian_theta_transformations_2 hfin, log_height_rational_bound⟩

end bounded_height_framework.gaussian_theta_transformations
