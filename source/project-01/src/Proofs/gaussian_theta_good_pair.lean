module
public import Proofs.gaussian_theta_bounds_5
public import Proofs.gaussian_sum_bounds
public import Proofs.automorphism_uniform_density

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

def good_pair_condition_gaussian_theta_transformations_3 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, uniform_density_condition g' M c) ∧ combined_approximation_property_gaussian_theta_transformations g c M ∧ combined_approximation_property_gaussian_theta_transformations g c (M / 2)

theorem good_pair_condition_gaussian_theta_transformations_3.good_pair_c_positive {g M : ℕ} {c : ℝ} (h : good_pair_condition_gaussian_theta_transformations_3 g c M) : 0 < c := h.1

theorem good_pair_condition_gaussian_theta_transformations_3.to_nat_primrec {g M : ℕ} {c : ℝ} (h : good_pair_condition_gaussian_theta_transformations_3 g c M) : 0 < M := h.2.1

theorem good_pair_condition_gaussian_theta_transformations_3.four_divides_M {g M : ℕ} {c : ℝ} (h : good_pair_condition_gaussian_theta_transformations_3 g c M) : 4 ∣ M := h.2.2.1

theorem good_pair_condition_gaussian_theta_transformations_3.good_pair_subproperty {g M : ℕ} {c : ℝ} (h : good_pair_condition_gaussian_theta_transformations_3 g c M) {g' : ℕ} (hg : g' ≤ g) :
    uniform_density_condition g' M c := h.2.2.2.1 g' hg

theorem good_pair_condition_gaussian_theta_transformations_3.prop_gives_prop_M {g M : ℕ} {c : ℝ} (h : good_pair_condition_gaussian_theta_transformations_3 g c M) : combined_approximation_property_gaussian_theta_transformations g c M := h.2.2.2.2.1

theorem good_pair_condition_gaussian_theta_transformations_3.prop_gives_prop_half_M {g M : ℕ} {c : ℝ} (h : good_pair_condition_gaussian_theta_transformations_3 g c M) : combined_approximation_property_gaussian_theta_transformations g c (M / 2) :=
  h.2.2.2.2.2

theorem uniform_density_condition.P_monotone_decreasing {g M : ℕ} {c c' : ℝ} (h : uniform_density_condition g M c) (hc : c' ≤ c) : uniform_density_condition g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => positive_definite_imaginary_bound.P_monotone_decreasing hc hΓ

theorem good_pair_condition_gaussian_theta_transformations_3.mono {g g' M : ℕ} {c : ℝ} (h : good_pair_condition_gaussian_theta_transformations_3 g c M) (hg : g' ≤ g) : good_pair_condition_gaussian_theta_transformations_3 g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, main_implication_one_holds_number_theoretic_transfer⟩ := h
  exact ⟨hc, hM, h4, fun g'' h_in_radical => hr g'' (h_in_radical.trans hg), ha.mono hg le_rfl, main_implication_one_holds_number_theoretic_transfer.mono hg le_rfl⟩

theorem density_bound_gives_prop {g D M : ℕ} (hD : 0 < D) (hM : discriminant_bound_gaussian_theta_transformations_3 g D ≤ M) : combined_approximation_property_gaussian_theta_transformations g (1 / D) M := by
  intro g' hg'
  have house_pow_le_pow_house : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : discriminant_bound_gaussian_theta_transformations_3 g' D ≤ M := le_trans (by unfold discriminant_bound_gaussian_theta_transformations_3; gcongr; exact opaque_count_monotone_in_g hg') hM
  have he : 0 < factorial_bound_gaussian_theta_transformations g' := lt_of_lt_of_le (by norm_num) (factorial_bound_at_least_two g')
  refine ⟨rational_lattice_sum_bound (g := g') hD he hle, rational_simplified_lattice_bound (g := g') hD (le_trans ?_ hle)⟩
  unfold discriminant_bound_gaussian_theta_transformations_3
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * factorial_bound_gaussian_theta_transformations g' :=
    Nat.le_mul_of_pos_right _ he
  omega

theorem prop_eventually_holds (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → combined_approximation_property_gaussian_theta_transformations g c M := by
  have hD : 0 < ⌈1 / c⌉₊ + 1 := Nat.succ_pos _
  have hlt : 1 / c < ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hdc_2 : 1 / ((⌈1 / c⌉₊ + 1 : ℕ) : ℝ) ≤ c := ((one_div_lt hc (by positivity)).mp hlt).le
  exact ⟨discriminant_bound_gaussian_theta_transformations_3 g (⌈1 / c⌉₊ + 1), fun M hM => (density_bound_gives_prop hD hM).mono le_rfl hdc_2⟩

theorem prop_holds_for_divisible_M (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) :
    ∃ (c : ℝ) (M₀ : ℕ), ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → good_pair_condition_gaussian_theta_transformations_3 g c M := by
  choose c hc h_main_bound_3 using h
  have kernel_nonzero : (Finset.range (g + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos g)⟩
  have hpos : 0 < (Finset.range (g + 1)).inf' kernel_nonzero c :=
    (Finset.lt_inf'_iff kernel_nonzero).mpr fun b _ => hc b
  have hle : ∀ g' ≤ g, (Finset.range (g + 1)).inf' kernel_nonzero c ≤ c g' := fun g' hg' =>
    Finset.inf'_le c (Finset.mem_range.mpr (Nat.lt_succ_of_le hg'))
  obtain ⟨M₀, h_continuous_bound⟩ := prop_eventually_holds g hpos
  exact ⟨_, 2 * M₀, fun M hM omega1_relation h4 =>
    ⟨hpos, omega1_relation, h4, fun g' hg' => (h_main_bound_3 g' M omega1_relation h4).P_monotone_decreasing (hle g' hg'), h_continuous_bound M (by omega),
      h_continuous_bound (M / 2) (by omega)⟩⟩

end bounded_height_framework_2.gaussian_theta_transformations
