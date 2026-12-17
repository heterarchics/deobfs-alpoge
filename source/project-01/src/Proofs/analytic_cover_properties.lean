import Proofs.hyperfilter_growth_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F

noncomputable section

open Filter Topology

def sum_lo_sq_times {local_state_type : Type} {ℓ : ℕ} (κ : local_state_type → Fin ℓ → ℚ) (β : local_state_type →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def weierstrass_preparation_analytic_properties_cover_refinement : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def analytic_division_monomial : Prop :=
  ∀ (Λ I local_state_type : Type) [Fintype Λ] [Fintype I] [Fintype local_state_type] (ℓ : ℕ)
    (lt : (local_state_type →₀ ℕ) → (local_state_type →₀ ℕ) → Prop), IsStrictTotalOrder (local_state_type →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : local_state_type → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (local_state_type →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ sum_lo_sq_times κ (β i) = sum_lo_sq_times κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (local_state_type → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (local_state_type →₀ ℕ)))
          (a : (I →₀ ℕ) × (local_state_type →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (local_state_type →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (local_state_type → ℂ) → ℂ),
          Set.InjOn (sum_lo_sq_times κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (local_state_type →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (local_state_type → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def analytic_approximation_bound_analytic_properties_cover_refinement : Prop :=
  ∀ (Λ local_state_type I : Type) [Fintype Λ] [Fintype local_state_type] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (local_state_type → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (local_state_type → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def analytic_curve_selection : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def all_analytic_properties : Prop := weierstrass_preparation_analytic_properties_cover_refinement ∧ analytic_division_monomial ∧ analytic_approximation_bound_analytic_properties_cover_refinement ∧ analytic_curve_selection

def finite_cover_decomposition_property : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : finite_set_sequence α) (ι : Type) [Fintype ι]
    (F : ι → finite_set_sequence α), growth_param_conditions T S → (∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : finite_set_sequence α), subset_sequence S' S ∧ growth_param_conditions T S' ∧ subset_sequence S' (F i)

def small_cover_decomposition_property : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : finite_set_sequence α) (η : ℝ), 0 < η →
    (∀ᶠ m in graded_data_structure, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ val_compatibility : ℕ → Finset (Finset α),
      (∀ᶠ m in graded_data_structure, ((val_compatibility m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ val_compatibility m, x ∈ B) →
      ∃ S' : finite_set_sequence α, subset_sequence S' S ∧ growth_param_conditions T S' ∧ ∀ᶠ m in graded_data_structure, ∃ B ∈ val_compatibility m, S' m ⊆ B

theorem finite_cover_decomposition_instance (h : finite_cover_decomposition_property) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T graded_data_structure atTop) (S : ultrafilter_limit_homomorphism N ℓ)
    (ι : Type) [Fintype ι] (F : ι → ultrafilter_limit_homomorphism N ℓ) (hS : growth_param_conditions T S)
    (hF : ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : ultrafilter_limit_homomorphism N ℓ), subset_sequence S' S ∧ growth_param_conditions T S' ∧ subset_sequence S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem small_cover_decomposition_instance (h : small_cover_decomposition_property) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T graded_data_structure atTop) (S : ultrafilter_limit_homomorphism N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in graded_data_structure, T m ^ η ≤ ((S m).card : ℝ))
    (val_compatibility : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in graded_data_structure, ((val_compatibility m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ val_compatibility m, x ∈ B) :
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧ ∀ᶠ m in graded_data_structure, ∃ B ∈ val_compatibility m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS val_compatibility hc

def neighborhood_limit_transfer_property_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ) (Q : π.W N → Prop),
    Base T S → good_sequence_properties T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      is_pull_family S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def refinement_transitivity_property_analytic_properties_cover_refinement : Prop := ∀ (ℓ : ℕ) (sieve_param π' π : sieve_parameter_conditions ℓ), main_data_structure_sieve_bilinear_intersection_axioms_2 sieve_param π' → main_data_structure_sieve_bilinear_intersection_axioms_2 π' π → main_data_structure_sieve_bilinear_intersection_axioms_2 sieve_param π

def refinement_meet_property_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism N ℓ) (π₁ π₂ : sieve_parameter_conditions ℓ),
    ∃ π : sieve_parameter_conditions ℓ, main_data_structure_sieve_bilinear_intersection_axioms_2 π π₁ ∧ main_data_structure_sieve_bilinear_intersection_axioms_2 π π₂ ∧ (good_sequence_properties T π₁ S → good_sequence_properties T π₂ S → good_sequence_properties T π S)

def function_transfer_across_refinement_property_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ : ℕ) (S : ultrafilter_limit_homomorphism N ℓ) (π' π : sieve_parameter_conditions ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    main_data_structure_sieve_bilinear_intersection_axioms_2 π' π → analytic_factorization_analytic_properties_cover_refinement π S Φ f → ∃ Φ' : π'.W N → ℂ, analytic_factorization_analytic_properties_cover_refinement π' S Φ' f

def polynomial_transfer_across_refinement_property_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (s : ℕ) (π' π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    admissible_frame_data T S s π A P → main_data_structure_sieve_bilinear_intersection_axioms_2 π' π → good_sequence_properties T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, admissible_frame_data T S s π' A P' ∧ ∀ᶠ m in graded_data_structure, variety_of_ideal π' P' m = variety_of_ideal π P m

def vanishing_coefficient_extension_property : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ graded_data_structure (𝓝 0) →
      ∃ π' : sieve_parameter_conditions ℓ, main_data_structure_sieve_bilinear_intersection_axioms_2 π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (good_sequence_properties T π S → good_sequence_properties T π' S)

def nonvanishing_coefficient_extension_property : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : sieve_parameter_conditions ℓ, main_data_structure_sieve_bilinear_intersection_axioms_2 π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (good_sequence_properties T π S →
          (∀ C : ℝ, is_pull_family S (fun m x => ∀ i,
            ‖c' m i * e_anticommutation (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          good_sequence_properties T π' S)

def single_coefficient_division_property : Prop :=
  ∀ (ℓ : ℕ) (π : sieve_parameter_conditions ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b graded_data_structure (𝓝 0) →
    ∃ π' : sieve_parameter_conditions ℓ, main_data_structure_sieve_bilinear_intersection_axioms_2 π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def sieve_parameter_conditions.append_vanishing_coefficients {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (is_homogeneous_5 : Tendsto (fun m => Fin.append (π.lam m) (b m)) graded_data_structure (𝓝 0)) : sieve_parameter_conditions ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  parameter_c_is_nonzero := fun m j => div_ne_zero (π.parameter_c_is_nonzero m j) (hb m j)
  lam_tendsto_at_top_sieve_tower_construction := is_homogeneous_5

def bounded_inverse_append_property : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b graded_data_structure (𝓝 0) →
    (∀ᶠ m in graded_data_structure, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ is_homogeneous_5 : Tendsto (fun m => Fin.append (π.lam m) (b m)) graded_data_structure (𝓝 0),
      main_data_structure_sieve_bilinear_intersection_axioms_2 (π.append_vanishing_coefficients b hb is_homogeneous_5) π ∧ (good_sequence_properties T π S → good_sequence_properties T (π.append_vanishing_coefficients b hb is_homogeneous_5) S)

def sum_closure_property_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (f g : ℕ → X N ℓ → ℂ),
    has_analytic_factorization T S f → has_analytic_factorization T S g → has_analytic_factorization T S (fun m x => f m x + g m x)

def main_theorem_chain_1_elliptic_curve_torsion_height_bounds : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (f g : ℕ → X N ℓ → ℂ),
    has_analytic_factorization T S f → has_analytic_factorization T S g → has_analytic_factorization T S (fun m x => f m x * g m x)

def closure_under_scalar_mult_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), has_analytic_factorization T S f → has_analytic_factorization T S (fun m x => a m * f m x)

def closure_under_fderiv : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → has_analytic_factorization T S f → ∀ v : X N ℓ, has_analytic_factorization T S (fun m x => fderiv ℂ (f m) x v)

def constants_and_coordinates_in_class_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ S : ultrafilter_limit_homomorphism N ℓ,
    has_analytic_factorization T S (fun _ _ => 1) ∧ ∀ i : Fin N, has_analytic_factorization T S (fun _ x => x.1 i)

def invariance_under_refinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : ultrafilter_limit_homomorphism N ℓ) (f : ℕ → X N ℓ → ℂ),
    subset_sequence S' S → has_analytic_factorization T S f → has_analytic_factorization T S' f

def zero_set_refinement_step : Prop :=
  all_analytic_properties → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    growth_param_conditions T S → Base T S → admissible_frame_data T S s π A P → has_analytic_factorization T S f →
    is_pull_family S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[variety_of_ideal π P m] x, f m y ≠ 0) →
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧ (rational_linear_form_bounded T S' ∨ bounded_computable_fn T S' (s + 1))

def zmod_two : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) graded_data_structure atTop) ∧
      (∀ᶠ m in graded_data_structure, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) graded_data_structure atTop

def admissible_polynomial_tuple {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ depends_on_finitely_many_coords A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (moment_generating_function N j))) =ᶠ[𝓝 0] fun _ => 0)

def ideal_membership_decomposition_analytic_properties_cover_refinement : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), admissible_polynomial_tuple A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ depends_on_finitely_many_coords A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def integral_dependence_analytic_properties_cover_refinement : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), admissible_polynomial_tuple A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ depends_on_finitely_many_coords A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def finite_index_zero_locus_transfer : Prop :=
  all_analytic_properties → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    growth_param_conditions T S → Base T S → admissible_frame_data T S s π A P → AnalyticAt ℂ Φ 0 → depends_on_finitely_many_coords A s Φ →
    is_pull_family S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧ (rational_linear_form_bounded T S' ∨ bounded_computable_fn T S' (s + 1))

def main_implication_analytic_properties_cover_refinement : Prop := zmod_two → ideal_membership_decomposition_analytic_properties_cover_refinement → integral_dependence_analytic_properties_cover_refinement → finite_index_zero_locus_transfer → all_analytic_properties → zero_set_refinement_step

def compose_polynomial_with_arg {N ℓ s : ℕ} (π : sieve_parameter_conditions ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def lift_basis_vector {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (moment_generating_function N k), 0)

abbrev reduced_index_type (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def reduced_coordinate_embedding {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : reduced_index_type N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (moment_generating_function N (s + k)), 0)) (fun k => (0, moment_generating_function ℓ k))

def reduced_coordinate_projection {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : reduced_index_type N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def jacobian_determinant_analytic_properties_cover_refinement {N ℓ s : ℕ} (π : sieve_parameter_conditions ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (compose_polynomial_with_arg π P m j) y (lift_basis_vector A k)).det

def bordered_determinant_analytic_properties_cover_refinement {N ℓ s : ℕ} (π : sieve_parameter_conditions ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : reduced_index_type N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (reduced_coordinate_embedding A s i) fun k => lift_basis_vector A k))
      fun j => fderiv ℂ (compose_polynomial_with_arg π P m j) y (b.elim (reduced_coordinate_embedding A s i) fun k => lift_basis_vector A k)).det

def local_analytic_chart_condition : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → admissible_frame_data T S s π A P →
    is_pull_family S (fun m x => jacobian_determinant_analytic_properties_cover_refinement π A P m x ≠ 0 ∧
      ∃ Ψ : (reduced_index_type N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ variety_of_ideal π P m ∧ reduced_coordinate_projection A s (Ψ y) = reduced_coordinate_projection A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : reduced_index_type N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * jacobian_determinant_analytic_properties_cover_refinement π A P m (Ψ y) =
            bordered_determinant_analytic_properties_cover_refinement π A P h m i (Ψ y))

def bordered_determinant_growth_condition : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → admissible_frame_data T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : reduced_index_type N s ℓ), has_analytic_factorization T S (fun m => bordered_determinant_analytic_properties_cover_refinement π A P (h m) m i)

def integrality_on_coordinates {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def inductive_hypothesis : Prop :=
  all_analytic_properties → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → admissible_frame_data T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → is_pull_family S (integrality_on_coordinates T J) →
      ∃ D : ℕ, ∀ᶠ m in graded_data_structure, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def zero_dimensional_contradiction : Prop :=
  all_analytic_properties → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → growth_param_conditions T S → Base T S → admissible_frame_data T S N π A P → False

def exponential_concentration : Prop :=
  all_analytic_properties → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ (S : ultrafilter_limit_homomorphism N ℓ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    growth_param_conditions T S → Base T S → admissible_frame_data T S N π A P →
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧
      ∀ C : ℝ, ∀ᶠ m in graded_data_structure, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def main_dichotomy_analytic_properties_cover_refinement : Prop :=
  ∀ (N ℓ a w_second k : ℕ) (T : ℕ → ℝ), Tendsto T graded_data_structure atTop → ∀ S : ultrafilter_limit_homomorphism N ℓ, growth_param_conditions T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, has_analytic_factorization T S (f i)) → (∀ i, is_pull_family S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin w_second → ℂ), w_second ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → is_pull_family S (integrality_on_coordinates T J) →
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧
      (rational_linear_form_bounded T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in graded_data_structure, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = w_second ∧ ∀ C : ℝ, ∀ᶠ m in graded_data_structure, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       is_pull_family S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
                      ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                        (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ is_pull_family S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def gl_final_implication : Prop :=
  all_analytic_properties → finite_cover_decomposition_property → small_cover_decomposition_property → neighborhood_limit_transfer_property_analytic_properties_cover_refinement → refinement_transitivity_property_analytic_properties_cover_refinement → refinement_meet_property_analytic_properties_cover_refinement → function_transfer_across_refinement_property_analytic_properties_cover_refinement → polynomial_transfer_across_refinement_property_analytic_properties_cover_refinement → vanishing_coefficient_extension_property → nonvanishing_coefficient_extension_property → single_coefficient_division_property →
    sum_closure_property_analytic_properties_cover_refinement → main_theorem_chain_1_elliptic_curve_torsion_height_bounds → closure_under_scalar_mult_analytic_properties_cover_refinement → closure_under_fderiv → constants_and_coordinates_in_class_analytic_properties_cover_refinement → invariance_under_refinement → zero_set_refinement_step → local_analytic_chart_condition → bordered_determinant_growth_condition → inductive_hypothesis → zero_dimensional_contradiction → exponential_concentration → main_dichotomy_analytic_properties_cover_refinement

theorem analytic_factorization_invariance_under_refinement : invariance_under_refinement := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, h_main_implication_7⟩ := hf
  exact ⟨π, Φ, fun C => holds_respects_refinement (hA C) hs, hΦ, γ, hγ, holds_respects_refinement h_main_implication_7 hs⟩

theorem refinement_transitivity : refinement_transitivity_property_analytic_properties_cover_refinement := by
  intro ℓ sieve_param π' π ⟨R₁, hR₁, h_ring_mem, h₁⟩ ⟨R₂, hR₂, h_r2, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [h_ring_mem, h_r2], ?_⟩
  · exact AnalyticAt.comp (by rw [h_ring_mem]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end ideal_geometry_conjectures.F
