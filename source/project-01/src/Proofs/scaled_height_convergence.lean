module

public import Proofs.convolution_decomposition
import Proofs.lagrange_interpolation_basis

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : valuation_class_entropy_decomposition_determinant_2 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (h_min_spec : 0 < G)
include h_min_spec

set_option linter.unusedSectionVars false

private theorem lower_bound_padic_val {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ sinf_log_sum_expression F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (strict_bound_implies_convergence h_min_spec (Function.ne_iff.2 ⟨x, hx⟩) hr).neg_padic_val_le_radius h_min_spec hx

private theorem scaled_lower_bound_padic_val {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ sinf_log_sum_expression F ℓ G (power_sum_product_bound n S) y / n := by
  have hp : (power_sum_product_bound n S fun v _ => x v) = S x ^ n := by simp [power_sum_product_bound]
  have := lower_bound_padic_val (F := F) (ℓ := ℓ) (y := y) h_min_spec (hp ▸ pow_ne_zero n hx : (power_sum_product_bound n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem subadditive_scaled_height (h0 : S ≠ 0) : Subadditive fun n => sinf_log_sum_expression F ℓ G (power_sum_product_bound n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := strict_bound_implies_convergence (F := F) (ℓ := ℓ) (y := y) h_min_spec (tensor_power_nonzero_in_good_family h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := strict_bound_implies_convergence (F := F) (ℓ := ℓ) (y := y) h_min_spec (tensor_power_nonzero_in_good_family h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.kronecker_2 h_min_spec hn).conv_dominate h_min_spec (sum_le_exp_ge_two S m n).1).le_radius h_min_spec (tensor_power_nonzero_in_good_family h0 _)]

private theorem scaled_height_converges_indexed_norm_entropy_fiber (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => sinf_log_sum_expression F ℓ G (power_sum_product_bound n S) y / n) atTop (𝓝 (epsilon_closure F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => sinf_log_sum_expression F ℓ G (power_sum_product_bound n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (scaled_lower_bound_padic_val h_min_spec hx hn)
  convert (subadditive_scaled_height h_min_spec h0).tendsto_lim hb
  rw [epsilon_closure, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem eventually_height_below_threshold (h0 : S ≠ 0) (h : epsilon_closure F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n S) (n * a) := by
  filter_upwards [(scaled_height_converges_indexed_norm_entropy_fiber h_min_spec h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn quadratic_form_real_part_nonnegativity
  exact strict_bound_implies_convergence h_min_spec (tensor_power_nonzero_in_good_family h0 n) ((div_lt_iff₀' (by exact_mod_cast quadratic_form_real_part_nonnegativity)).1 hn)

theorem exists_height_below_threshold (h0 : S ≠ 0) (h : epsilon_closure F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n S) (n * a) :=
  ((eventually_gt_atTop 0).and (eventually_height_below_threshold h_min_spec h0 h)).exists

theorem decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_threshold {n : ℕ} (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n S) r) (h0 : S ≠ 0) : n * epsilon_closure F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [power_sum_product_bound] using h.neg_padic_val_le_radius h_min_spec (x := fun _ => Fin.elim0) (by simp [power_sum_product_bound])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact scaled_lower_bound_padic_val h_min_spec hx hk
  · exact div_le_div_of_nonneg_right (h.le_radius h_min_spec (tensor_power_nonzero_in_good_family h0 n)) n.cast_nonneg

theorem decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_a {n : ℕ} (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    epsilon_closure F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.limit_height_le_threshold h_min_spec h0) (by exact_mod_cast hn)

private theorem main_bound_with_constant_c (h : ∀ᶠ n : ℕ in atTop, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => decomposition_existence_indexed_norm_entropy_fiber.conv_exists_bound (F := F) (ℓ := ℓ) (G := G) (y := y) (power_sum_product_bound n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono h_min_spec (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono h_min_spec (by linarith [le_max_right K 0])

private theorem finite_sum_bound_preservation {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (indexed_mul fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := decomposition_existence_indexed_norm_entropy_fiber.indexed_mul h_min_spec fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.conv_dominate h_min_spec (integer_representable.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [indexed_mul, indexed_mul, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [power_sum_product_bound, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem sum_bound_log_card {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → epsilon_closure F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : epsilon_closure F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have aeval_homogeneous_scaling_independence_valuation (i : ι) : ∀ᶠ n : ℕ in atTop, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_sum_product_bound n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show power_sum_product_bound n (T i) = 0 from funext fun _ => by simp [power_sum_product_bound, hi, hn.ne']]
      exact decomposition_existence_indexed_norm_entropy_fiber.zero_2 _
    · exact eventually_height_below_threshold h_min_spec hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => main_bound_with_constant_c h_min_spec (aeval_homogeneous_scaling_independence_valuation i)
  refine lagrange_interp_polynomials.le_of_mul_le_mul_add_const (c := ∑ i, K i) fun n => decomposition_existence_indexed_norm_entropy_fiber.limit_height_le_threshold h_min_spec ?_ h0
  rw [show power_sum_product_bound n (∑ i, T i) = ∑ u : Fin n → ι, indexed_mul fun k => T (u k) from
    funext fun z => by simp only [power_sum_product_bound, indexed_mul, Finset.sum_apply, Fintype.prod_sum]]
  refine decomposition_existence_indexed_norm_entropy_fiber.G_sum (fun u => finite_sum_bound_preservation h_min_spec hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
