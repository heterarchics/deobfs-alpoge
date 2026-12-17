import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F

noncomputable section

open Filter Topology

abbrev graded_data_structure : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev finite_set_sequence (α : Type) : Type := ℕ → Finset α

abbrev ultrafilter_limit_homomorphism (N ℓ : ℕ) : Type := finite_set_sequence (X N ℓ)

def e_anticommutation (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def delta_integrality_condition (T : ℕ → ℝ) (m : ℕ) : ℝ := Real.log (T m) ^ 2

def is_pull_family {α : Type} (S : finite_set_sequence α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, P m x

def growth_param_conditions {α : Type} (T : ℕ → ℝ) (S : finite_set_sequence α) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in graded_data_structure, T m ^ η ≤ ((S m).card : ℝ)

def subset_sequence {α : Type} (S' S : finite_set_sequence α) : Prop := ∀ m, S' m ⊆ S m

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ is_pull_family S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure sieve_parameter_conditions (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  parameter_c_is_nonzero : ∀ m j, c m j ≠ 0
  lam_tendsto_at_top_sieve_tower_construction : Tendsto lam graded_data_structure (𝓝 0)

def sieve_parameter_conditions.nonunit_iff_has_zero {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * e_anticommutation (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev sieve_parameter_conditions.W {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def sieve_parameter_conditions.arg {N ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.nonunit_iff_has_zero m x.2, x.1)

def good_sequence_properties {N ℓ : ℕ} (T : ℕ → ℝ) (π : sieve_parameter_conditions ℓ) (S : ultrafilter_limit_homomorphism N ℓ) : Prop :=
  ∀ C : ℝ, is_pull_family S (fun m x => ‖π.nonunit_iff_has_zero m x.2‖ ≤ T m ^ (-C))

def main_data_structure_sieve_bilinear_intersection_axioms_2 {ℓ : ℕ} (π' π : sieve_parameter_conditions ℓ) : Prop :=
  ∃ R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ),
    AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ m in graded_data_structure, ∀ E : Fin ℓ → ℂ, (π.lam m, π.nonunit_iff_has_zero m E) = R (π'.lam m, π'.nonunit_iff_has_zero m E)

def analytic_factorization_analytic_properties_cover_refinement {N ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (S : ultrafilter_limit_homomorphism N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    is_pull_family S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def has_analytic_factorization {N ℓ : ℕ} (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : sieve_parameter_conditions ℓ) (Φ : π.W N → ℂ), good_sequence_properties T π S ∧ analytic_factorization_analytic_properties_cover_refinement π S Φ f

def truncate_below {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def moment_generating_function (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def depends_on_finitely_many_coords {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (truncate_below j (A w.2.2)))

def admissible_frame_data {N ℓ : ℕ} (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism N ℓ) (s : ℕ) (π : sieve_parameter_conditions ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ good_sequence_properties T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ depends_on_finitely_many_coords A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (moment_generating_function N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      is_pull_family S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (moment_generating_function N j)) ≠ 0)

def bounded_computable_fn {N ℓ : ℕ} (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism N ℓ) (s : ℕ) : Prop :=
  ∃ (π : sieve_parameter_conditions ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), admissible_frame_data T S s π A P

def variety_of_ideal {N ℓ s : ℕ} (π : sieve_parameter_conditions ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) : Set (X N ℓ) :=
  {y | ∀ j, P j (π.arg m y) = 0}

def rational_linear_form_bounded {N ℓ : ℕ} (T : ℕ → ℝ) (S : ultrafilter_limit_homomorphism N ℓ) : Prop :=
  ∃ κ : Fin ℓ → ℚ, κ ≠ 0 ∧ ∀ᶠ m in graded_data_structure, ∃ c : ℝ, ∀ x ∈ S m,
    |(∑ i, ((κ i : ℚ) : ℂ) * x.2 i).im - c| ≤ delta_integrality_condition T m

theorem reflexivity_of_refinement {α : Type} (S : finite_set_sequence α) : subset_sequence S S := fun _ => subset_rfl

theorem holds_monotone {α : Type} {S : finite_set_sequence α} {P Q : ℕ → α → Prop} (h : is_pull_family S P)
    (hPQ : ∀ m x, P m x → Q m x) : is_pull_family S Q :=
  h.mono fun m hm x hx => hPQ m x (hm x hx)

theorem holds_respects_refinement {α : Type} {S S' : finite_set_sequence α} {P : ℕ → α → Prop} (h : is_pull_family S P) (hs : subset_sequence S' S) :
    is_pull_family S' P :=
  h.mono fun m hm x hx => hm x (hs m hx)

theorem not_holds_empty_finset {α : Type} (T : ℕ → ℝ) (hT : Tendsto T graded_data_structure atTop) :
    ¬ growth_param_conditions T (fun _ => (∅ : Finset α)) := by
  rintro ⟨η, -, h⟩
  have h2 : ∀ᶠ m in graded_data_structure, 1 ≤ T m := hT.eventually_ge_atTop 1
  obtain ⟨m, hm, h1⟩ := (h.and h2).exists
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  simp at hm
  linarith

end

end ideal_geometry_conjectures.F
