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

def computable_with_exp_bound : Subring germ_at_zero where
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

def computable_with_exp_bound.const (c : ℂ) : computable_with_exp_bound := ⟨((fun _ => c : ℂ → ℂ) : germ_at_zero), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : computable_with_exp_bound →+* ℂ := Germ.valueRingHom.comp computable_with_exp_bound.subtype

def identity_germ : computable_with_exp_bound := ⟨((fun t => t : ℂ → ℂ) : germ_at_zero), ⟨fun t => t, analyticAt_id, rfl⟩⟩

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

def abs_val (e : ℕ+) : computable_with_exp_bound →+* computable_with_exp_bound :=
  ((germ_pow_ring_hom e).comp computable_with_exp_bound.subtype).codRestrict computable_with_exp_bound (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_pow_at_zero e)).symm)

def fin_succ_is_type_fn (f : computable_with_exp_bound) : ℂ → ℂ := Quotient.out (f : germ_at_zero)

theorem representative_coeq (f : computable_with_exp_bound) : ((fin_succ_is_type_fn f : ℂ → ℂ) : germ_at_zero) = f := Quotient.out_eq _

theorem exists_analytic_representative (f : computable_with_exp_bound) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ fin_succ_is_type_fn f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [representative_coeq, hgf]

def eval_polynomial_at (F : Polynomial computable_with_exp_bound) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (fin_succ_is_type_fn (F.coeff j) s) * Polynomial.X ^ j

theorem ev_const (c : ℂ) : ev (computable_with_exp_bound.const c) = c := rfl

theorem ev_identity_germ : ev identity_germ = 0 := rfl

theorem ev_pow_invariant (e : ℕ+) (f : computable_with_exp_bound) : ev (abs_val e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem pow_identity_germ (e : ℕ+) : abs_val e identity_germ = identity_germ ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : germ_at_zero) =
    ((fun t : ℂ => t : ℂ → ℂ) : germ_at_zero) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem mulVec_one_x {n : ℕ} (z : Fin n → ℂ) : H_det_one (fun _ => 1) z = z := by
  funext k
  simp [H_det_one, F_gl_action_compat]

theorem identity_germ_ne_zero_analytic_germ_lattice_correspondence : identity_germ ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : germ_at_zero) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : germ_at_zero) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def limit_of_frobenius_twists : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def galois_sum_bound : Prop :=
  (DifferentiableOn ℂ upper_half_part upper_half_plane_abc_analytic_foundation ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) upper_half_plane_abc_analytic_foundation) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), j_invariant_abc_analytic_foundation (γ • τ) = j_invariant_abc_analytic_foundation τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ residual_vector : ℝ, 0 < residual_vector → ∃ C : ℝ, ∀ τ : ℍ, residual_vector ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ limit_of_frobenius_twists 0 ∧ limit_of_frobenius_twists 0 = 0 ∧
    ∃ covering_property_fast_growing_bounds_algebraic C : ℝ, ∀ z : ℂ, covering_property_fast_growing_bounds_algebraic ≤ z.im →
      upper_half_part z * limit_of_frobenius_twists (e_anticommutation z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖upper_half_part z‖

def s_unit_equation_bound : Prop := Function.Surjective j_invariant_abc_analytic_foundation

def j_invariant_from_period_pair (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def period_pair_determined_by_invariants_analytic_germ_lattice_correspondence : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def j_invariant_lattice_correspondence : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → j_invariant_from_period_pair L = upper_half_part (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l →
      j_invariant_from_period_pair L = (elliptic_torsion_conjecture.augmented_label l).c₄ ^ 3 / (elliptic_torsion_conjecture.augmented_label l).Δ) ∧
    ∀ L L' : PeriodPair, j_invariant_from_period_pair L = j_invariant_from_period_pair L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def j_invariant_fundamental_domain : Prop := ∀ τ τ' : ℍ, j_invariant_abc_analytic_foundation τ = j_invariant_abc_analytic_foundation τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def strip_domain_existence : Prop := period_pair_determined_by_invariants_analytic_germ_lattice_correspondence ∧ j_invariant_lattice_correspondence ∧ j_invariant_fundamental_domain

def poly_p : Prop :=
  (∀ (e e' : ℕ+) (f : computable_with_exp_bound), abs_val e (abs_val e' f) = abs_val (e * e') f) ∧
    (∀ f : computable_with_exp_bound, f ≠ 0 → ∃ (k : ℕ) (u : computable_with_exp_bound), IsUnit u ∧ f = identity_germ ^ k * u) ∧
    (∀ u : computable_with_exp_bound, IsUnit u → ∃ g : computable_with_exp_bound, (u : germ_at_zero) = Germ.map Complex.exp (g : germ_at_zero)) ∧
    IsDomain computable_with_exp_bound

def poly_q : Prop :=
  ∀ (F : Polynomial computable_with_exp_bound) (residual_vector : ℂ), (F.map ev).rootMultiplicity residual_vector = 1 →
    ∃ y : computable_with_exp_bound, ev y = residual_vector ∧ F.IsRoot y

def root_factorization_under_power_map : Prop :=
  ∀ (F : Polynomial computable_with_exp_bound) (residual_vector : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot residual_vector →
    ∃ (e : ℕ+) (y : computable_with_exp_bound), ev y = residual_vector ∧ (F.map (abs_val e)).IsRoot y

def monic_polynomial_splits_after_power : Prop :=
  ∀ F : Polynomial computable_with_exp_bound, F.Monic →
    ∃ (e : ℕ+) (m : Multiset computable_with_exp_bound),
      F.map (abs_val e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def newton_polygon_root_asymptotic : Prop :=
  ∀ F : Polynomial computable_with_exp_bound, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset computable_with_exp_bound), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (eval_polynomial_at F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = fin_succ_is_type_fn y s / fin_succ_is_type_fn F.leadingCoeff (s ^ (e : ℕ))

def lie_adjoint_and_bilinear_forms : Prop := root_factorization_under_power_map ∧ monic_polynomial_splits_after_power ∧ newton_polygon_root_asymptotic

def valuation_zero_divisor_factorization : Prop :=
  ∀ h y : computable_with_exp_bound, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : computable_with_exp_bound), ev ψ = 0 ∧ (fun s => fin_succ_is_type_fn h (fin_succ_is_type_fn ψ s)) =ᶠ[𝓝 0] fin_succ_is_type_fn (abs_val m y)

def ratio_approximation_by_modular_function : Prop :=
  ∀ a b : computable_with_exp_bound, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : computable_with_exp_bound),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ covering_property_fast_growing_bounds_algebraic : ℝ, ∀ u : ℂ, covering_property_fast_growing_bounds_algebraic ≤ u.im →
      fin_succ_is_type_fn a (e_anticommutation u ^ ((e * m : ℕ+) : ℕ)) / fin_succ_is_type_fn b (e_anticommutation u ^ ((e * m : ℕ+) : ℕ)) =
        upper_half_part ((e' : ℂ) * u + fin_succ_is_type_fn φ (e_anticommutation u))

def matrix_bound_from_data : Prop := valuation_zero_divisor_factorization ∧ ratio_approximation_by_modular_function

def place_weight_symmetry : Prop :=
  ∀ (n : ℕ) (V : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ upper_half_plane_abc_analytic_foundation,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (analytic_data_structure n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ upper_half_plane_abc_analytic_foundation) → componentwise_lift z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = H_det_one γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ upper_half_plane_abc_analytic_foundation, β.β u i = w

def local_parametrization_near_cusp : Prop :=
  ∀ (n : ℕ) (V : step_function_structure_matrix_step_filtration_foundations n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (analytic_data_structure n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ upper_half_plane_abc_analytic_foundation) → componentwise_lift z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = H_det_one γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ upper_half_plane_abc_analytic_foundation, β.β u i = w

def least_value_vanishing : Prop := place_weight_symmetry ∧ local_parametrization_near_cusp

def almost_finite_zeros : Prop :=
  ∀ (n : ℕ) (V : step_function_structure_matrix_step_filtration_foundations n), V.S.Nonempty →
    ∃ 𝓑 : Set (analytic_data_structure n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ kernel_vanishes_on_range_complement : Set (Fin n → ℂ), kernel_vanishes_on_range_complement.Finite ∧ V.V ⊆ kernel_vanishes_on_range_complement ∪ ⋃ β ∈ 𝓑, componentwise_lift '' (β.β '' R)

def all_parametrization_properties : Prop := poly_p ∧ poly_q ∧ lie_adjoint_and_bilinear_forms ∧ matrix_bound_from_data ∧ least_value_vanishing ∧ almost_finite_zeros

def main_parametrization_implication : Prop := galois_sum_bound → s_unit_equation_bound → strip_domain_existence → all_parametrization_properties

end

end abc_analytic_foundation.P
