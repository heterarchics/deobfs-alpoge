module

public import Proofs.admissible_sequence_asymptotics
public import Proofs.perturbation_independence

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev}
  (E : ∀ p : ℕ × Nat.Primes, σ → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)) (α γ : σ) (w : σ × Fin R.n → ℝ≥0)

abbrev update_single_index_shear_update_and_product_bounds (u : ℤ) : S.bounded_lattice_approximation := fun p =>
  S.ζ p (Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω) w
abbrev update_linear_combination (s₁ s₂ : integer_sequences) : S.bounded_lattice_approximation := fun p =>
  S.ζ p (Function.update (E p) α fun ω => (s₂ p.1 : ZMod _) * E p α ω + (s₁ p.1 : ZMod _) * E p γ ω) w

variable {E α γ} {k : ℕ} {N : Fin k → ℤ} {s₁ s₂ : integer_sequences}

theorem update_preserves_relation_shear_update_and_product_bounds_2 (hE : R.zmod_equidistribution_main Z E) (kernel_nonzero : α ≠ γ) (u : ℤ) :
    R.zmod_equidistribution_main (Function.update Z α (Z α + (fun _ => u : integer_sequences) • Z γ)) fun p =>
      Function.update (E p) α fun ω => E p α ω + (u : ZMod _) * E p γ ω := by
  simpa only [one_smul, Pi.one_apply, Int.cast_one, one_mul] using
    hE.upper_unipotent_3x3 kernel_nonzero (β := 1) (χ := fun _ => u) (ultrafilter_growth_data.const_ultrafilter_limit_independence 1) (.of_forall fun _ => one_ne_zero)

theorem product_lipschitz_bound (hN : Function.Injective N) (u u' : Fin k → S.bounded_lattice_approximation) (s₁ s₂ : integer_sequences) : ∀ᶠ p in R.density_zero_filter_primes,
    dist (optimality_variance_bound N u s₁ s₂ p) (optimality_variance_bound N u' s₁ s₂ p) ≤ ∑ v, dist (u v p) (u' v p) ∧
      normed_smul_metric_space.norm_from_origin (optimality_variance_bound N u s₁ s₂ p) ≤ ∑ v, normed_smul_metric_space.norm_from_origin (u v p) :=
  (injective_N_mod_p_eventually R hN).mono fun p hp =>
    dist_and_weight_bound (S.A.res p.2).mass p.2 (zmod_to_algebraic_closure_injective.comp hp) (fun v => u v p) (fun v => u' v p) (embed_zmod_to_algebraic_closure (ratio_mod_p s₁ s₂ p))

theorem matroid_distance_bounds (hE : R.zmod_equidistribution_main Z E) (kernel_nonzero : α ≠ γ) (hN : Function.Injective N) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) : ∀ᶠ p in R.density_zero_filter_primes,
    normed_smul_metric_space.norm_from_origin (optimality_variance_bound N (fun v => update_single_index_shear_update_and_product_bounds S E α γ w (N v)) s₁ s₂ p) ≤ k * normed_smul_metric_space.norm_from_origin (update_linear_combination S E α γ w s₁ s₂ p) := by
  filter_upwards [product_lipschitz_bound S hN (fun v => update_single_index_shear_update_and_product_bounds S E α γ w (N v)) 0 s₁ s₂, S.weighted_sum_is_homomorphism,
    eventually_all.2 fun v => (update_preserves_relation_shear_update_and_product_bounds_2 hE kernel_nonzero (N v)).1, (hE.upper_unipotent_3x3 kernel_nonzero (χ := s₁) h₂ unit).1] with p realized_L_lipschitz zeta node point
  refine realized_L_lipschitz.2.trans_eq ?_
  rw [Finset.sum_congr rfl fun v _ => eval_eq_of_equiv zeta (node v) point w, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]

theorem product_inner_product_lower_bound (hn : 0 < R.n) (hE : R.zmod_equidistribution_main Z E) (kernel_nonzero : α ≠ γ) (hN : Function.Injective N)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (unit : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in R.density_zero_filter_primes,
    k * normed_smul_metric_space.norm_from_origin (update_linear_combination S E α γ w s₁ s₂ p) ^ 2 -
        (top_val R.n (S.derivation_value_valuation_bound p.1) (fun j => w (α, j)) - top_val R.n (S.derivation_value_valuation_bound p.1) fun j => w (γ, j)) - ε * (S.lam p.1 : ℝ) ^ 2 ≤
      normed_smul_metric_space.inner_product_form (optimality_variance_bound N (fun v => update_single_index_shear_update_and_product_bounds S E α γ w (N v)) s₁ s₂ p) (update_linear_combination S E α γ w s₁ s₂ p) := by
  filter_upwards [S.root_height_bound_exists_root_height_bound_homogenization_3 α γ w k ε kernel_nonzero hw hε, S.weighted_sum_is_homomorphism, hE.1, (hE.upper_unipotent_3x3 kernel_nonzero (χ := s₁) h₂ unit).1,
    injective_N_mod_p_eventually R hN, nonzero_mod_p_eventually h₂ unit, R.nondivisibility_prime_subtype s₂ h₂ unit] with p c2 zeta pair_AD_satisfies point inj ne norm_monotone_divisibility
  have isUnit : IsUnit (s₂ p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 norm_monotone_divisibility).pow_left
  have bound := c2 (E p) (fun v => N v) (s₂ p.1) (s₁ p.1) (ratio_mod_p s₁ s₂ p) pair_AD_satisfies
    (by simpa only [zmod_reduction_compatible hn] using inj) isUnit
    (by rw [zmod_reduction_compatible hn, zmod_reduction_compatible hn, div_mul_cancel₀ _ ne])
  simp only [zmod_reduction_compatible hn] at bound
  rwa [eval_eq_of_equiv zeta point pair_AD_satisfies w]

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
