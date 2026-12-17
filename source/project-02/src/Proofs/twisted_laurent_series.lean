import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.laurent_series_twist
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def twist_laurent_series (C : step_function_structure_matrix_step_filtration_foundations R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : step_function_structure_matrix_step_filtration_foundations R g :=
  ⟨C.cardinality_delta_norm_bounds, fun j => ((μ ^ (j : ℤ) : Rˣ) : R) • Φ (C.f j)⟩

variable {C : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private theorem unit_power_mul_coe (μ : Rˣ) (a b : ℤ) :
    ((μ ^ a : Rˣ) : R) * ((μ ^ b : Rˣ) : R) = ((μ ^ (a + b) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem twisted_coeff_formula (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (j : ℕ) (n : ℤ) :
    ((twist_laurent_series C μ Φ).f j).coeff n = ((μ ^ ((j : ℤ) + n) : Rˣ) : R) * (C.f j).coeff n := by
  simp only [twist_laurent_series, HahnSeries.coeff_smul, smul_eq_mul, hcoeff, ← mul_assoc, unit_power_mul_coe]

theorem twist_preserves_relation (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    C.scale_constraints μ (twist_laurent_series C μ Φ) := by
  refine ⟨rfl, fun j w => ?_⟩
  simp only [step_function_structure_matrix_step_filtration_foundations.c, twisted_coeff_formula hcoeff, add_sub_cancel]

private theorem coeff_neg_support_finite (y : R⸨X⸩) (F : ℕ → R) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * F l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  simp only [Function.mem_support] at hl
  have h0 : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have : ¬ (-(l : ℤ) < y.order) := fun h => h0 (HahnSeries.coeff_eq_zero_of_lt_order h)
  simp only [Set.mem_Iic]
  omega


theorem twist_preserves_property_laurent_series_twist_2 (hC : C.good_hypotheses) (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (twist_laurent_series C μ Φ).good_hypotheses := by
  have hgen : ∀ y ∈ Submodule.span R (Set.range C.f), Φ y ∈ Submodule.span R (Set.range (twist_laurent_series C μ Φ).f) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      have : Φ (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (twist_laurent_series C μ Φ).f l := by
        simp only [twist_laurent_series, smul_smul, unit_power_mul_coe, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [alg_equiv_smul]; exact Submodule.smul_mem _ _ hx
  refine ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩
  · simp [twist_laurent_series, hC.one]
  · simp [twist_laurent_series, hC.zero j hj]
  · rw [twisted_coeff_formula hcoeff, hC.valuation_subring_span_decomposition j hj i hi]
    split_ifs with h
    · subst h; simp
    · simp
  · have : (twist_laurent_series C μ Φ).f i * (twist_laurent_series C μ Φ).f j =
        (((μ ^ (i : ℤ) : Rˣ) : R) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f i * C.f j) := by
      simp only [twist_laurent_series, map_mul, smul_eq_algebraMap_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hgen _ (hC.mul i j))

theorem twist_ring_map_eq : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (twist_laurent_series C μ Φ).ring := by
  rw [step_function_structure_matrix_step_filtration_foundations.ring, AlgHom.map_adjoin, step_function_structure_matrix_step_filtration_foundations.ring]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    have : (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (C.f l) = ((μ ^ (-(l : ℤ)) : Rˣ) : R) • (twist_laurent_series C μ Φ).f l := by
      simp only [twist_laurent_series, smul_smul, unit_power_mul_coe, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
      rfl
    rw [this]
    exact subalgebra_closed_under_smul_from_base _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    exact subalgebra_closed_under_smul_from_base _ _ (Algebra.subset_adjoin ⟨C.f l, ⟨l, rfl⟩, rfl⟩)

theorem twist_preserves_property_laurent_series_twist_3 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.global_zeta_properties) :
    (twist_laurent_series C μ Φ).global_zeta_properties := by
  intro j w hw
  rw [(twist_preserves_relation hcoeff).2, h j w hw, mul_zero]

theorem twist_single_coeff (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (n : ℤ) :
    Φ (single n 1) = ((μ ^ n : Rˣ) : R) • single n 1 := by
  ext m
  rw [hcoeff, HahnSeries.coeff_smul, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; simp
  · simp

theorem twist_preserves_property_laurent_series_twist_4 (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h : C.sub_equiv_mapped_inductive) :
    (twist_laurent_series C μ Φ).sub_equiv_mapped_inductive := by
  refine ⟨?_, fun k hk h_k_le_g => ?_⟩
  · change ((μ ^ ((2 * g : ℕ) : ℤ) : Rˣ) : R) • Φ (C.f (2 * g)) = _
    rw [h.1, twist_single_coeff hcoeff, smul_smul, unit_power_mul_coe]
    simp
  · change ((twist_laurent_series C μ Φ).f (C.top + 2 * g - k)).coeff (-(C.top : ℤ)) = 0
    rw [twisted_coeff_formula hcoeff, h.2 k hk h_k_le_g, mul_zero]

theorem twist_commutes_with_derivative (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (y : R⸨X⸩) :
    LaurentSeries.derivative R (Φ y) = (μ : R) • Φ (LaurentSeries.derivative R y) := by
  ext m
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hcoeff, HahnSeries.coeff_smul,
    smul_eq_mul, Nat.cast_one]
  rw [zpow_add_one, Units.val_mul, zsmul_eq_mul, zsmul_eq_mul]
  ring

theorem twist_valuation_formula (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (i : ℕ) (e : ℤ)
    (Y : R⸨X⸩) : (twist_laurent_series C μ Φ).swap_properties i (((μ ^ e : Rˣ) : R) • Φ Y) =
      ((μ ^ (e - i) : Rˣ) : R) * C.swap_properties i Y := by
  have key : ∀ l : ℕ, (((μ ^ e : Rˣ) : R) • Φ Y).coeff (-(l : ℤ)) * ((twist_laurent_series C μ Φ).f l).coeff (-(i : ℤ)) =
      ((μ ^ (e - i) : Rˣ) : R) * (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) := by
    intro l
    rw [HahnSeries.coeff_smul, smul_eq_mul, hcoeff, twisted_coeff_formula hcoeff]
    have : ((μ ^ e : Rˣ) : R) * ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ ((l : ℤ) + -(i : ℤ)) : Rˣ) : R) =
        ((μ ^ (e - i) : Rˣ) : R) := by
      rw [unit_power_mul_coe, unit_power_mul_coe]
      congr 2
      ring
    linear_combination (Y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))) * this
  unfold step_function_structure_matrix_step_filtration_foundations.swap_properties
  rw [finsum_congr key, ← mul_finsum' _ _ (coeff_neg_support_finite Y _), HahnSeries.coeff_smul, smul_eq_mul,
    hcoeff, ← mul_assoc, unit_power_mul_coe, ← sub_eq_add_neg]
  ring

theorem twist_product_derivative_identity (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) (h' k : ℕ) :
    single (2 * g + 1 : ℤ) 1 * (twist_laurent_series C μ Φ).f h' * LaurentSeries.derivative R ((twist_laurent_series C μ Φ).f k) =
      ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) •
        Φ (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f k)) := by
  have hs : (single (2 * g + 1 : ℤ) 1 : R⸨X⸩) =
      ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) • Φ (single (2 * g + 1 : ℤ) 1) := by
    rw [twist_single_coeff hcoeff, smul_smul, unit_power_mul_coe, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have hu : ((μ ^ ((h' : ℤ) + k - 2 * g) : Rˣ) : R) = ((μ ^ (-(2 * g + 1 : ℤ)) : Rˣ) : R) *
      (((μ ^ (h' : ℤ) : Rˣ) : R) * (((μ ^ (k : ℤ) : Rˣ) : R) * (μ : R))) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add_one, ← zpow_add, ← zpow_add]
    congr 2
    ring
  conv_lhs => rw [hs]
  rw [hu]
  simp only [twist_laurent_series, map_smul, twist_commutes_with_derivative hcoeff, map_mul]
  simp only [smul_eq_algebraMap_mul, map_mul]
  ring

theorem coeff_scaling_preserves_invariant (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    (twist_laurent_series C μ Φ).derivative_product = C.derivative_product := by
  unfold step_function_structure_matrix_step_filtration_foundations.derivative_product
  set M := Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardinality_delta_norm_bounds} => C.swap_properties C.top
    (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1))) with hM
  have hentry : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardinality_delta_norm_bounds} => (twist_laurent_series C μ Φ).swap_properties
      (twist_laurent_series C μ Φ).top (single (2 * g + 1 : ℤ) 1 * (twist_laurent_series C μ Φ).f h'.1 *
        LaurentSeries.derivative R ((twist_laurent_series C μ Φ).f ((twist_laurent_series C μ Φ).top + 2 * g - h.1)))) =
      Matrix.of fun h h' => ((μ ^ (h'.1.1 : ℤ) : Rˣ) : R) *
        (Matrix.of fun h h' => ((μ ^ (-(h.1.1 : ℤ)) : Rˣ) : R) * M h h') h h' := by
    ext h h'
    have hh : h.1.1 ≤ C.top + 2 * g := by have := h.1.isLt; omega
    simp only [Matrix.of_apply, hM, show (twist_laurent_series C μ Φ).top = C.top from rfl]
    rw [twist_product_derivative_identity hcoeff, twist_valuation_formula hcoeff, ← mul_assoc, unit_power_mul_coe, Nat.cast_sub hh]
    congr 3
    push_cast
    ring
  change Matrix.det (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.cardinality_delta_norm_bounds} => _) = M.det
  rw [hentry, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun x _ => by rw [unit_power_mul_coe, add_neg_cancel, zpow_zero, Units.val_one], one_mul]

theorem witt_vector_ev_factorization (hC : C.good_hypotheses) (hΦ : graded_automorphism μ Φ)
    (hcoeff : ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) :
    ∃ C' : step_function_structure_matrix_step_filtration_foundations R g, C'.good_hypotheses ∧ C.scale_constraints μ C' ∧ C.matroid_isomorphism C' μ Φ ∧ C'.derivative_product = C.derivative_product ∧ (C.sub_equiv_mapped_inductive → C'.sub_equiv_mapped_inductive) ∧
      (C.global_zeta_properties → C'.global_zeta_properties) :=
  ⟨twist_laurent_series C μ Φ, twist_preserves_property_laurent_series_twist_2 hC hcoeff, twist_preserves_relation hcoeff, ⟨hΦ, twist_ring_map_eq⟩, coeff_scaling_preserves_invariant hcoeff,
    twist_preserves_property_laurent_series_twist_4 hcoeff, twist_preserves_property_laurent_series_twist_3 hcoeff⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.laurent_series_twist
