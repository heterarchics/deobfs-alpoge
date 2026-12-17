import Mathlib
import Proofs.analytic_foundation_beta
import Proofs.weierstrass_curve_points
import Proofs.weierstrass_period_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev germ_at_zero : Type := Germ (𝓝 (0 : ℂ)) ℂ

def main_hypotheses_bundle_automorphic_transfer_framework_2 : Subring germ_at_zero where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : germ_at_zero) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def main_hypotheses_bundle_automorphic_transfer_framework_2.const (c : ℂ) : main_hypotheses_bundle_automorphic_transfer_framework_2 := ⟨((fun _ => c : ℂ → ℂ) : germ_at_zero), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : main_hypotheses_bundle_automorphic_transfer_framework_2 →+* ℂ := Germ.valueRingHom.comp main_hypotheses_bundle_automorphic_transfer_framework_2.subtype

def identity_germ : main_hypotheses_bundle_automorphic_transfer_framework_2 := ⟨((fun t => t : ℂ → ℂ) : germ_at_zero), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendsto_pow_at_zero (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def germ_pow_ring_hom (e : ℕ+) : germ_at_zero →+* germ_at_zero where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_at_zero e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def sc_implies (e : ℕ+) : main_hypotheses_bundle_automorphic_transfer_framework_2 →+* main_hypotheses_bundle_automorphic_transfer_framework_2 :=
  ((germ_pow_ring_hom e).comp main_hypotheses_bundle_automorphic_transfer_framework_2.subtype).codRestrict main_hypotheses_bundle_automorphic_transfer_framework_2 (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_pow_at_zero e)).symm)

def of_Over_pair (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : ℂ → ℂ := Quotient.out (f : germ_at_zero)

theorem representative_coeq (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : ((of_Over_pair f : ℂ → ℂ) : germ_at_zero) = f := Quotient.out_eq _

theorem exists_analytic_representative (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ of_Over_pair f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [representative_coeq, hgf]

def eval_polynomial_at (F : Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (of_Over_pair (F.coeff j) s) * Polynomial.X ^ j

theorem ev_const (c : ℂ) : ev (main_hypotheses_bundle_automorphic_transfer_framework_2.const c) = c := rfl

theorem ev_identity_germ : ev identity_germ = 0 := rfl

theorem ev_pow_invariant (e : ℕ+) (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : ev (sc_implies e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem pow_identity_germ (e : ℕ+) : sc_implies e identity_germ = identity_germ ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : germ_at_zero) =
    ((fun t : ℂ => t : ℂ → ℂ) : germ_at_zero) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem gl_rep_one {n : ℕ} (z : Fin n → ℂ) : multiplicative_action_instance (fun _ => 1) z = z := by
  funext k
  simp [multiplicative_action_instance, gamma_order_equiv]

theorem identity_germ_ne_zero_analytic_germ_lattice_correspondence : identity_germ ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : germ_at_zero) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : germ_at_zero) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def limit_of_frobenius_twists : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def galois_sum_bound : Prop :=
  (DifferentiableOn ℂ upper_half_part bounded_coefficient_condition_bounded_growth_radical ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) bounded_coefficient_condition_bounded_growth_radical) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), j_invariant_abc_analytic_foundation (γ • τ) = j_invariant_abc_analytic_foundation τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ y0_in_domain_X : ℝ, 0 < y0_in_domain_X → ∃ C : ℝ, ∀ τ : ℍ, y0_in_domain_X ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ limit_of_frobenius_twists 0 ∧ limit_of_frobenius_twists 0 = 0 ∧
    ∃ covering_property_fast_growing_bounds_algebraic C : ℝ, ∀ z : ℂ, covering_property_fast_growing_bounds_algebraic ≤ z.im →
      upper_half_part z * limit_of_frobenius_twists (exp_decay_factor z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖upper_half_part z‖

def s_unit_equation_bound : Prop := Function.Surjective j_invariant_abc_analytic_foundation

def left_mul_is_lie_hom (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def period_pair_determined_by_invariants_analytic_germ_lattice_correspondence : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def j_invariant_lattice_correspondence : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → left_mul_is_lie_hom L = upper_half_part (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), elliptic_torsion_conjecture.weierstrass_period_bounds.trace_nilpotency_bound L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l →
      left_mul_is_lie_hom L = (elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ) ∧
    ∀ L L' : PeriodPair, left_mul_is_lie_hom L = left_mul_is_lie_hom L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def j_invariant_fundamental_domain : Prop := ∀ τ τ' : ℍ, j_invariant_abc_analytic_foundation τ = j_invariant_abc_analytic_foundation τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def strip_domain_existence : Prop := period_pair_determined_by_invariants_analytic_germ_lattice_correspondence ∧ j_invariant_lattice_correspondence ∧ j_invariant_fundamental_domain

def poly_p : Prop :=
  (∀ (e e' : ℕ+) (f : main_hypotheses_bundle_automorphic_transfer_framework_2), sc_implies e (sc_implies e' f) = sc_implies (e * e') f) ∧
    (∀ f : main_hypotheses_bundle_automorphic_transfer_framework_2, f ≠ 0 → ∃ (k : ℕ) (u : main_hypotheses_bundle_automorphic_transfer_framework_2), IsUnit u ∧ f = identity_germ ^ k * u) ∧
    (∀ u : main_hypotheses_bundle_automorphic_transfer_framework_2, IsUnit u → ∃ g : main_hypotheses_bundle_automorphic_transfer_framework_2, (u : germ_at_zero) = Germ.map Complex.exp (g : germ_at_zero)) ∧
    IsDomain main_hypotheses_bundle_automorphic_transfer_framework_2

def poly_q : Prop :=
  ∀ (F : Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2) (y0_in_domain_X : ℂ), (F.map ev).rootMultiplicity y0_in_domain_X = 1 →
    ∃ y : main_hypotheses_bundle_automorphic_transfer_framework_2, ev y = y0_in_domain_X ∧ F.IsRoot y

def root_factorization_under_power_map : Prop :=
  ∀ (F : Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2) (y0_in_domain_X : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot y0_in_domain_X →
    ∃ (e : ℕ+) (y : main_hypotheses_bundle_automorphic_transfer_framework_2), ev y = y0_in_domain_X ∧ (F.map (sc_implies e)).IsRoot y

def monic_polynomial_splits_after_power : Prop :=
  ∀ F : Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2, F.Monic →
    ∃ (e : ℕ+) (m : Multiset main_hypotheses_bundle_automorphic_transfer_framework_2),
      F.map (sc_implies e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def newton_polygon_root_asymptotic : Prop :=
  ∀ F : Polynomial main_hypotheses_bundle_automorphic_transfer_framework_2, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset main_hypotheses_bundle_automorphic_transfer_framework_2), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (eval_polynomial_at F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = of_Over_pair y s / of_Over_pair F.leadingCoeff (s ^ (e : ℕ))

def lie_adjoint_and_bilinear_forms : Prop := root_factorization_under_power_map ∧ monic_polynomial_splits_after_power ∧ newton_polygon_root_asymptotic

def valuation_zero_divisor_factorization : Prop :=
  ∀ h y : main_hypotheses_bundle_automorphic_transfer_framework_2, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : main_hypotheses_bundle_automorphic_transfer_framework_2), ev ψ = 0 ∧ (fun s => of_Over_pair h (of_Over_pair ψ s)) =ᶠ[𝓝 0] of_Over_pair (sc_implies m y)

def ratio_approximation_by_modular_function : Prop :=
  ∀ a b : main_hypotheses_bundle_automorphic_transfer_framework_2, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : main_hypotheses_bundle_automorphic_transfer_framework_2),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ covering_property_fast_growing_bounds_algebraic : ℝ, ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im →
      of_Over_pair a (exp_decay_factor u ^ ((e * m : ℕ+) : ℕ)) / of_Over_pair b (exp_decay_factor u ^ ((e * m : ℕ+) : ℕ)) =
        upper_half_part ((e' : ℂ) * u + of_Over_pair φ (exp_decay_factor u))

def gaussian_sum_period_domain : Prop := valuation_zero_divisor_factorization ∧ ratio_approximation_by_modular_function

def local_parametrization_near_finite_point : Prop :=
  ∀ (n : ℕ) (V : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ bounded_coefficient_condition_bounded_growth_radical,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (analytic_data_structure n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ bounded_coefficient_condition_bounded_growth_radical) → componentwise_lift z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = multiplicative_action_instance γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ bounded_coefficient_condition_bounded_growth_radical, β.β u i = w

def local_parametrization_near_cusp : Prop :=
  ∀ (n : ℕ) (V : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (analytic_data_structure n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ bounded_coefficient_condition_bounded_growth_radical) → componentwise_lift z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = multiplicative_action_instance γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ bounded_coefficient_condition_bounded_growth_radical, β.β u i = w

def least_value_vanishing : Prop := local_parametrization_near_finite_point ∧ local_parametrization_near_cusp

def almost_finite_zeros : Prop :=
  ∀ (n : ℕ) (V : step_function_structure_matrix_step_filtration_foundations n), V.S.Nonempty →
    ∃ 𝓑 : Set (analytic_data_structure n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ kernel_vanishes_on_range_complement : Set (Fin n → ℂ), kernel_vanishes_on_range_complement.Finite ∧ V.V ⊆ kernel_vanishes_on_range_complement ∪ ⋃ β ∈ 𝓑, componentwise_lift '' (β.β '' R)

def all_parametrization_properties : Prop := poly_p ∧ poly_q ∧ lie_adjoint_and_bilinear_forms ∧ gaussian_sum_period_domain ∧ least_value_vanishing ∧ almost_finite_zeros

def main_parametrization_implication : Prop := galois_sum_bound → s_unit_equation_bound → strip_domain_existence → all_parametrization_properties

end

end abc_analytic_foundation.P
