module

public import Proofs.perturbation_independence
import Proofs.asymptotic_modular_distribution
import Proofs.product_measure_coprime

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
open entropy_asymptotic_bounds transport_measure_bounds
variable {R : ultrafilter_growth_data} {κ τ : Type} [Fintype κ] [Fintype τ]
structure height_data_structure_ultrafilter_limit_independence (R : ultrafilter_growth_data) (X Y : κ → indexed_integer_family_abbrev) (W : τ → indexed_integer_family_abbrev) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  indexed_family_indep : R.indexed_family_independence (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  image_of_X_in_quotient : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  h_eventual_log_bound : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i)
  sequence_growth : R.sequence_growth_bounds y
  size : R.sequence_growth_bounds fun i => x i + Real.log (u i)
variable {X Y : κ → indexed_integer_family_abbrev} {W : τ → indexed_integer_family_abbrev} {x y w u}

private theorem height_data_structure_ultrafilter_limit_independence.log_u_over_J_tendsto_ultrafilter_limit_independence_2 (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.sequence_growth.2
  refine (subexponential_growth_ultrafilter_limit_independence.tendsto_log_approximation ⟨c, ?_⟩).1
  filter_upwards [hc, h.h_eventual_log_bound, log_J_eventually_ge_one_transport_measure_bounds_2] with i hc hu left_kernel_of_one_minus_eps
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem height_data_structure_ultrafilter_limit_independence.x_over_J_tendsto_ultrafilter_limit_independence_2 (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms y)) := by
  have := h.sequence_growth.density_is_limit.add (log_over_J_tends_to_zero.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.image_of_X_in_quotient.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem height_data_structure_ultrafilter_limit_independence.z_plus_log_u_tendsto (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.log_u_over_J_tendsto_ultrafilter_limit_independence_2

private theorem height_data_structure_ultrafilter_limit_independence.z_minus_log_u_tendsto (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.log_u_over_J_tendsto_ultrafilter_limit_independence_2

private theorem height_data_structure_ultrafilter_limit_independence.exp_y_bounds_u (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.image_of_X_in_quotient, h.h_eventual_log_bound, log_J_eventually_ge_one_transport_measure_bounds_2, J_eventually_positive] with i hx hu hl left_kernel_of_one_minus_eps
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log left_kernel_of_one_minus_eps, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem height_data_structure_ultrafilter_limit_independence.exp_x_bounds_u (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := log_over_J_tends_to_zero (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.image_of_X_in_quotient, h.h_eventual_log_bound, log_J_eventually_ge_one_transport_measure_bounds_2, J_eventually_positive, h3.eventually_lt h.log_u_over_J_tendsto_ultrafilter_limit_independence_2 h.depth]
    with i hx hu hl left_kernel_of_one_minus_eps hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right left_kernel_of_one_minus_eps] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log left_kernel_of_one_minus_eps, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem height_data_structure_ultrafilter_limit_independence.y_plus_log_u_size (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : R.sequence_growth_bounds fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.sequence_growth.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.image_of_X_in_quotient, log_J_eventually_ge_one_transport_measure_bounds_2] with i h₁ h₂ h₃
    linarith

private theorem one_smul_eq_id_ultrafilter_limit_independence (Z : indexed_integer_family_abbrev) : const_nat_is_pred (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem height_data_structure_ultrafilter_limit_independence.X_plus_u_smul_Y_height (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) (k : κ) :
    R.distribution_approximation (X k + const_nat_is_pred u • Y k) fun i => y i + Real.log (u i) := by
  have := linear_combination_asymptotic h.indexed_family_indep (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.exp_x_bounds_u h.y_plus_log_u_size
  rwa [one_smul_eq_id_ultrafilter_limit_independence, add_comm] at this
theorem height_data_structure_ultrafilter_limit_independence.u_smul_X_plus_Y_height (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) (k : κ) :
    R.distribution_approximation (const_nat_is_pred u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := linear_combination_asymptotic h.indexed_family_indep (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.exp_y_bounds_u h.size
  rwa [one_smul_eq_id_ultrafilter_limit_independence] at this
theorem height_data_structure_ultrafilter_limit_independence.depth_identities (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (u i)) ≤ R.weight_function_sieve_bilinear_intersection_axioms y ∧ R.weight_function_sieve_bilinear_intersection_axioms x = R.weight_function_sieve_bilinear_intersection_axioms y ∧
    R.weight_function_sieve_bilinear_intersection_axioms (fun i => x i + Real.log (u i)) = R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (u i)) ∧
    R.weight_function_sieve_bilinear_intersection_axioms (fun i => y i + Real.log (u i)) = R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.log_u_over_J_tendsto_ultrafilter_limit_independence_2 h.sequence_growth.density_is_limit ?_, limit_of_eventually_constant h.x_over_J_tendsto_ultrafilter_limit_independence_2,
    limit_of_eventually_constant (h.z_plus_log_u_tendsto h.x_over_J_tendsto_ultrafilter_limit_independence_2), limit_of_eventually_constant (h.z_plus_log_u_tendsto h.sequence_growth.density_is_limit)⟩
  filter_upwards [h.h_eventual_log_bound, log_J_eventually_ge_one_transport_measure_bounds_2, J_eventually_positive] with i hu hl left_kernel_of_one_minus_eps
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) left_kernel_of_one_minus_eps.le
theorem height_data_structure_ultrafilter_limit_independence.height_data_X_plus_uY (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) :
    R.good_data_structure_galois_lattice_torsion (Sum.elim (fun k => X k + const_nat_is_pred u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))
        (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y - R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i)) fun β => R.weight_function_sieve_bilinear_intersection_axioms (w β))) := by
  have hswap : R.indexed_family_independence (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.indexed_family_indep.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    sum_elim_asymptotic hswap h.exp_x_bounds_u (h.z_plus_log_u_tendsto h.sequence_growth.density_is_limit) (h.z_minus_log_u_tendsto h.x_over_J_tendsto_ultrafilter_limit_independence_2)
theorem height_data_structure_ultrafilter_limit_independence.height_data_uX_plus_Y (h : R.height_data_structure_ultrafilter_limit_independence X Y W x y w u) :
    R.good_data_structure_galois_lattice_torsion (Sum.elim (fun k => const_nat_is_pred u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y + R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i))
        (Sum.elim (fun _ => R.weight_function_sieve_bilinear_intersection_axioms y - R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (u i)) fun β => R.weight_function_sieve_bilinear_intersection_axioms (w β))) :=
  sum_elim_asymptotic h.indexed_family_indep h.exp_y_bounds_u (h.z_plus_log_u_tendsto h.x_over_J_tendsto_ultrafilter_limit_independence_2) (h.z_minus_log_u_tendsto h.sequence_growth.density_is_limit)
theorem existence_of_height_one_spectrum_cover {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → indexed_integer_family_abbrev} (l : ∀ α i, Loc (Z α i))
    (main_existence_theorem_homogeneous_approximation_4 : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.modular_uniform_product Z fun α i => ∏ b with c b = main_existence_theorem_homogeneous_approximation_4 α, Q b i) :
    ∃ H : κ → Set ideal_saturation_main_theorems, simultaneously_diagonalizable H ∧ ∀ b, ∀ g ∈ H b, ∀ α, main_existence_theorem_homogeneous_approximation_4 α = c b → R.sub_module_monotone_structure (Q b) (Z α) (g • Z α) := by
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset pair_index_type_entropy_decomposition_determinant := fun b i => Finset.univ.image fun α => probabilistic_independence_bounds.valuation_subring_not_mem_iff (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    elim_2 main_existence_theorem_homogeneous_approximation_4 c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (negligible_vs_inverse_J.fourier_series_smul hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
