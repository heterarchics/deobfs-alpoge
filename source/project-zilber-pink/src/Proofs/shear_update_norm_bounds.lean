module

public import Proofs.admissible_sequence_asymptotics
public import Proofs.ultrafilter_limit_independence_2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev}
  (E : ∀ p : ℕ × Nat.Primes, σ → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev update_single_index_shear_update_and_product_bounds (u : ℤ) : S.bounded_lattice_approximation := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev combined_zeta_def (s₁ s₂ : integer_sequences) : S.bounded_lattice_approximation := fun p =>
  S.ζ p (Function.update (E p) α fun ω =>
    (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : integer_sequences}

theorem update_preserves_relation_shear_update_and_product_bounds_3 (hE : R.zmod_equidistribution_main Z E) (kernel_nonzero : α ≠ γ) (u : ℤ) :
    R.zmod_equidistribution_main (Function.update Z α (Z α + (fun _ => u : integer_sequences) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa using hE.apply_equiv_x kernel_nonzero (β := 1) (ultrafilter_growth_data.constant_is_subexponential 1) (.of_forall fun _ => one_ne_zero)
    (χ := fun _ => u)

theorem lipschitz_bound_for_combined (hN : Function.Injective N) (u u' : Fin k → S.bounded_lattice_approximation) (s₁ s₂ : integer_sequences) :
    ∀ᶠ p in R.density_zero_filter_primes, dist (eval_mod_p_with_shift N u s₁ s₂ p) (eval_mod_p_with_shift N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      normed_smul_metric_space.p_adic_norm_formula (eval_mod_p_with_shift N u s₁ s₂ p) ≤ ∑ v, normed_smul_metric_space.p_adic_norm_formula (u v p) := by
  filter_upwards [function_injective R hN] with p inj
  exact lipschitz_and_norm_bound_measure_minkowski_constructions_3 (S.A.res p.2).mass p.2 (zmod_unit_injective.comp inj) _ _ _

theorem supremum_squared_upper_bound (hE : R.zmod_equidistribution_main Z E) (kernel_nonzero : α ≠ γ) (hN : Function.Injective N) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.density_zero_filter_primes,
    normed_smul_metric_space.p_adic_norm_formula (eval_mod_p_with_shift N (fun v => update_single_index_shear_update_and_product_bounds S E α γ w (N v)) s₁ s₂ p) ≤
      k * normed_smul_metric_space.p_adic_norm_formula (combined_zeta_def S E α γ w s₁ s₂ p) := by
  filter_upwards [lipschitz_bound_for_combined S hN (fun v => update_single_index_shear_update_and_product_bounds S E α γ w (N v)) 0 s₁ s₂, S.property_row_ops_weighted_comb,
    (hE.apply_equiv_x kernel_nonzero h₂ unit (χ := s₁)).1, eventually_all.2 fun v => (update_preserves_relation_shear_update_and_product_bounds_3 hE kernel_nonzero (N v)).1]
    with p minimizer_stability hζ existence_special_eigenvector boolean_component_weight
  simpa [fun v => evaluation_norm_equality hζ (boolean_component_weight v) existence_special_eigenvector w] using minimizer_stability.2

theorem quadratic_form_inequality_shear_update_and_product_bounds (hn : 0 < R.n) (hE : R.zmod_equidistribution_main Z E) (kernel_nonzero : α ≠ γ) (hN : Function.Injective N)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.density_zero_filter_primes,
    k * normed_smul_metric_space.p_adic_norm_formula (combined_zeta_def S E α γ w s₁ s₂ p) ^ 2 - (lift_sum_formula R.n (S.iterate_f_bound p.1) (fun j => w (α, j)) -
        lift_sum_formula R.n (S.iterate_f_bound p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤ normed_smul_metric_space.fin_sum_inclusion
      (eval_mod_p_with_shift N (fun v => update_single_index_shear_update_and_product_bounds S E α γ w (N v)) s₁ s₂ p) (combined_zeta_def S E α γ w s₁ s₂ p) := by
  filter_upwards [S.combined_degree_parameter α γ w k ε kernel_nonzero hw hε, S.property_row_ops_weighted_comb, hE.1, function_injective R hN,
    (hE.apply_equiv_x kernel_nonzero h₂ unit (χ := s₁)).1, nonvanishing_mod_p_eventually h₂ unit, entropy_asymptotic_bounds.eventually_isUnit_mod_p_pow_n h₂ unit]
    with p bound hζ hu inj existence_special_eigenvector ne h_ne_special_eigvec
  simpa [zmod_reduction_compat hn, evaluation_norm_equality hζ existence_special_eigenvector hu w] using bound (E p) (N ·) (s₂ p.1) (s₁ p.1)
    (sc_bound_coefficient s₁ s₂ p) hu (by simpa [zmod_reduction_compat hn] using inj) h_ne_special_eigvec
    (by rw [zmod_reduction_compat hn, zmod_reduction_compat hn, sc_bound_coefficient, div_mul_cancel₀ _ ne])

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
