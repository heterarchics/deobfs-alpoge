import Proofs.valuation_approximation_hierarchy

namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
open valuation_derivation_degree.V WithZero
open scoped LaurentSeries

namespace hahn_series_coefficient_bound_2
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]

theorem hahn_series_coefficient_bound (hE : valuation_approximation_hierarchy.has_laurent_expansion_property) {g m : ℕ} {x : place_type_measure_minkowski_constructions K L} {y : Fin m → place_type_measure_minkowski_constructions K L} {Δ : local_data_structure_discriminant_height_main K L} {ρ : K} (h0 : ρ ≠ 0)
    (ap : eventually_proj_converges x y) (G : Δ.good_function_structure_probabilistic_independence_bounds g x) {b : Set K} (h1 : 1 ∈ b)
    (hw : ∀ w : Fin Δ.n → K⸨X⸩, theta_system (HahnSeries.single 1 ρ) (fun i => x.ev (Δ.w i)) Δ.q w →
      (∀ i, ∀ l < 0, (w i).coeff l = 0) → ∀ i, ∀ l ≠ 0, (w i).coeff l ∈ b)
    (hy : ∀ k ∈ Set.Icc (2 * g) (4 * g + 1), ∀ j, ρ ^ k * (y j).ev (Δ.z k) ∈ b) :
    coefficient_boundedness_condition g x y (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) b := by
  intro J left_kernel_of_one_minus_eps k hk
  have hk' : k ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hk.1, hk.2.trans (Nat.le_succ _)⟩
  have E := (hE K L x (ρ⁻¹ • Δ.u)).2 J left_kernel_of_one_minus_eps
  obtain ⟨hz, ⟨i, hi⟩, frame_derivative_formula⟩ := G.pole k hk'
  have u : J Δ.u = HahnSeries.single 1 ρ := by
    have : Δ.u = algebraMap K L ρ * (ρ⁻¹ • Δ.u) := by rw [← Algebra.smul_def, smul_inv_smul₀ h0]
    rw [this, map_mul, left_kernel_of_one_minus_eps.1, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.single_mul_single, zero_add, mul_one]
  have s : theta_system (HahnSeries.single 1 ρ) (fun i => x.ev (Δ.w i)) Δ.q fun i => J (Δ.w i) := fun i => by
    have t := congrArg J (G.sys i)
    simp only [Algebra.smul_def, map_add, map_mul, map_sum, AlgHom.commutes, u] at t
    simpa only [Algebra.smul_def] using t
  have r : ∀ i, x.1 (Δ.w i) ≤ exp (0 : ℤ) := fun i => by simpa using G.reg i
  have c := hw _ s (fun i l hl => ((E _).1 0).1 (r i) l (by simpa using hl)) i
  have c0 : (J (Δ.w i)).coeff 0 = 1 := by simpa [← frame_derivative_formula, ← hi] using (E _).2.1 0 (r i)
  have e : ∀ l, (J (ρ ^ k • Δ.z k)).coeff l = (J (Δ.w i)).coeff (l + k) := fun l => by
    rw [← (E _).2.2 k l, hi, zpow_natCast, smul_pow, smul_mul_smul_comm, ← mul_pow, mul_inv_cancel₀ h0, one_pow,
      one_smul]
  refine ⟨Submodule.smul_mem _ _ hz, by rw [e, neg_add_cancel, c0], fun l => ?_, fun j => ?_⟩
  · rw [e]
    by_cases hl : l + k = 0
    · rw [hl, c0]; exact h1
    · exact c _ hl
  · have ne : y j ≠ x := fun e => ap.1 ⟨j, e⟩
    have z : (y j).1 (Δ.z k) ≤ 1 := by simpa [Finsupp.single_eq_of_ne ne] using mem_bounded_iff_valuation_bound.1 hz (y j)
    have a : (y j).ev (algebraMap K L (ρ ^ k)) = ρ ^ k := (y j).valuation_residue_unique (by simp)
    have := hy k hk' j
    rwa [← a, ← (y j).val_X_multiplicative (valuation_unit_bound_valuation_derivation_degree _ _) z, ← Algebra.smul_def] at this

end hahn_series_coefficient_bound_2

theorem implies_valuation_ring_core_3 (h : prop_level_5_valuation_approximation_hierarchy_3) : valuation_approximation_hierarchy.scale_params := by
  intro K L _ _ _ _ _ _ g m N x y Δ ρ hg hN ap G
  have n0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine ⟨fun R hρ hb => ?_, fun χ hρ hn hb => ?_⟩
  · refine hahn_series_coefficient_bound_2.hahn_series_coefficient_bound h.has_laurent_expansion (hρ ▸ pow_ne_zero _ n0) ap G (one_mem R)
      (fun w s hw => (h.hahn_series_bound K _ N ρ _ _ w hN s hw).1 R hρ hb.1 hb.2.1) fun k hk j => ?_
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := hk.1; omega⟩
    have t := mul_mem (pow_mem (natCast_mem R N) (3 * k' + 2)) (show _ ∈ R from hb.2.2 _ hk j)
    rw [hρ, SetLike.mem_coe]
    convert t using 1
    ring
  · refine hahn_series_coefficient_bound_2.hahn_series_coefficient_bound h.has_laurent_expansion (hρ ▸ inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ n0))) ap G (by simp)
      (fun w s hw => (h.hahn_series_bound K _ N ρ _ _ w hN s hw).2 χ hρ hn hb.1 hb.2.1) fun k hk j => ?_
    have e : ‖χ ρ‖ = (8 * (N : ℝ) ^ 5)⁻¹ := by simp [hρ, map_ofNat]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have t : ‖χ ((y j).ev (Δ.z k))‖ ≤ N := hb.2.2 _ hk j
    have p : (N : ℝ) ≤ N ^ 5 := le_self_pow₀ h1 (by norm_num)
    have p' : (8 * (N : ℝ) ^ 5) ≤ (8 * (N : ℝ) ^ 5) ^ k := le_self_pow₀ (by linarith) (by have := hk.1; omega)
    change ‖χ _‖ ≤ 1
    rw [map_mul, norm_mul, map_pow, norm_pow, e, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy
