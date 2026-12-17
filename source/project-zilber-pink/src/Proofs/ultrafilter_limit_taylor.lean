import Proofs.orbit_quadratic_forms
import Proofs.diophantine_approximation_data
import Proofs.theta_series_fiber
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type}

abbrev bounded_by_power_of_scheme (g M : ℕ) := MvPolynomial (Option (Fin 4 × separating_model_data g M)) ℚ
def valuation_order_structure (τ : triplet_structure g) (c₀ : separating_model_data g M) (𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M) (W : separating_model_data g M → bounded_by_power_of_scheme g M) : Prop :=
  ∀ c₁ z v, poly_size_bound M τ c₁ z ≠ 0 → (∀ c, coercion_difference M τ c₁ z v c =
    ∑ b, aeval (option_eval_selector (epsilon_M M) (growth_factor_growth_sequence_moments M c₀ τ) 0 fun e => poly_size_bound M τ e z / poly_size_bound M τ c₁ z) (𝒟 c₁ c b) * coercion_difference M τ c₀ 0 v b) ∧
    two_pow_d_le_D M τ c₁ z v - two_pow_d_le_D M τ c₀ 0 v = aeval (option_eval_selector (epsilon_M M) (growth_factor_growth_sequence_moments M c₀ τ) (coercion_difference M τ c₀ 0 v) fun e => poly_size_bound M τ e z / poly_size_bound M τ c₁ z) (W c₁)
theorem prod_div_pow_eq_prod_pow_when_exponents_sum_zero {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
theorem weighted_sum_shift_by_constant_when_exponents_sum_zero {ι A : Type} [Fintype ι] [CommRing A] (e : ι → ℤ) (h : ∑ o, e o = 0) (a : ι → A) (b : A) :
    ∑ o, (e o : A) * (a o - b) = ∑ o, (e o : A) * a o := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Int.cast_sum, h, Int.cast_zero, zero_mul, sub_zero]
theorem ultrafilter_limit_commutes_with_inverse {𝒰 : Ultrafilter ℕ} (a : ℕ → ℂ) : degree_sequence 𝒰 a⁻¹ = (degree_sequence 𝒰 a)⁻¹ := rfl
theorem ultrafilter_limit_commutes_with_integer_power {𝒰 : Ultrafilter ℕ} (x : ℕ → ℂ) (n : ℤ) : degree_sequence 𝒰 (x ^ n) = degree_sequence 𝒰 x ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, ultrafilter_limit_commutes_with_inverse, map_pow]
theorem ultrafilter_limit_nonzero_if_all_terms_nonzero {𝒰 : Ultrafilter ℕ} {a : ℕ → ℂ} (h : ∀ m, a m ≠ 0) : degree_sequence 𝒰 a ≠ 0 := fun e =>
  let ⟨m, hm⟩ := (Germ.coe_eq.1 e).exists
  h m hm
theorem ultrafilter_limit_of_finite_sum_of_products {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (a b : ι → ℕ → ℂ) :
    degree_sequence 𝒰 (fun m => ∑ i, a i m * b i m) = ∑ i, degree_sequence 𝒰 (a i) * degree_sequence 𝒰 (b i) := by
  simp only [← map_mul, ← map_sum]
  exact congrArg _ (funext fun m => (Finset.sum_apply m _ fun i => a i * b i).symm)
theorem ultrafilter_limit_of_integer_weighted_finite_sum {𝒰 : Ultrafilter ℕ} {ι : Type} [Fintype ι] (e : ι → ℤ) (b : ι → ℕ → ℂ) :
    degree_sequence 𝒰 (fun m => ∑ i, e i * b i m) = ∑ i, e i * degree_sequence 𝒰 (b i) :=
  (ultrafilter_limit_of_finite_sum_of_products (fun i => (e i : ℕ → ℂ)) b).trans (by simp only [map_intCast])
theorem ultrafilter_limit_commutes_with_multivariate_polynomial_evaluation {𝒰 : Ultrafilter ℕ} {C : Type} (ζ : ℕ → ℂ) (u p q : ℕ → C → ℂ) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    degree_sequence 𝒰 (fun m => aeval (option_eval_selector (ζ m) (u m) (p m) (q m)) P) =
      aeval (option_eval_selector (degree_sequence 𝒰 ζ) (fun c => degree_sequence 𝒰 (u · c)) (fun c => degree_sequence 𝒰 (p · c)) fun c => degree_sequence 𝒰 (q · c)) P := by
  rw [← option_eval_selector_naturality (degree_sequence 𝒰) ultrafilter_limit_commutes_with_inverse, ← germ_commutes_aeval]
  exact congrArg _ (funext fun m => congrArg (aeval · P) (option_eval_selector_naturality (fun a : ℕ → ℂ => a m) (fun _ => rfl) ζ
    (fun c m => u m c) (fun c m => p m c) fun c m => q m c).symm)
theorem derivation_membership_preserved_under_limit {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    {δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)} {C : Type} {ζ : ℂ} {u p : ℕ → C → ℂ}
    {q : ℂ → ℕ → C → ℂ} (a : δ (degree_sequence 𝒰 fun _ => ζ) = 0) (b : ∀ c, δ (degree_sequence 𝒰 (u · c)) = 0 ∧ δ (degree_sequence 𝒰 (u · c))⁻¹ = 0)
    (c : ∀ c, δ (degree_sequence 𝒰 (p · c)) = 0) (d : ∀ c, (fun s m => q s m c) ∈ structure_morphism_data δ) (i) :
    (fun s m => option_eval_selector ζ (u m) (p m) (q s m) i) ∈ structure_morphism_data δ := by
  rcases i with _ | ⟨i, e⟩
  · exact (constant_sequence_in_subring a :)
  · fin_cases i
    exacts [(constant_sequence_in_subring (b e).1 :), (constant_sequence_in_subring (a := (u · e)⁻¹) (b e).2 :), (constant_sequence_in_subring (c e) :), d e]

variable {S : number_field_growth_data} [Fintype X]
structure germ_data_structure (D : quaternion_structure S (optional_ordered_pair r) (separating_model_data g M) X) (T : ℕ → triplet_structure (g + r)) (𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M) : Prop where
  mem : ∀ m, T m ∈ extended_siegel_domain g r
  ne : ∀ m o, theta_series_lie_algebra.co M (T m) (o, D.c₀ o) ≠ 0
  x : ∀ o c m, (D.x o c m : ℂ) = combined_gauge_map D.c₀ D.e (T m) (.inl (o, c))
  l : ∀ χ m, (D.l χ m : ℂ) = combined_gauge_map D.c₀ D.e (T m) (.inr χ)
  sum : ∀ χ, ∑ o, D.e χ o = 0
  ζ : ∀ m, (D.ζ m : ℂ) = epsilon_M M
  u : ∀ c m, (D.u c m : ℂ) = growth_factor_growth_sequence_moments M (D.c₀ none) (delta_i (T m)) c
  A : ∀ m o w b, coercion_difference M (delta_i (T m)) (D.c₀ none) 0 w b = ∑ c, D.A o b c m * coercion_difference M (delta_i (T m)) (D.c₀ o) (cross_block_apply (T m) o) w c
  cons_vector_def : ∀ m, valuation_order_structure (delta_i (T m)) (D.c₀ none) 𝒟 D.W
  ring_hom_agreement_on_vanishing_elements : germ_eval_ring_hom S D.ζ ∈ D.k₀ ∧ ∀ c, germ_eval_ring_hom S (D.u c) ∈ D.k₀
def structure_main_conditions {D : quaternion_structure S (optional_ordered_pair r) (separating_model_data g M) X} (T : ℕ → triplet_structure (g + r)) (δ : D.is_derivation_subring_filter_adjoin) (Δ : ℕ → triplet_structure (g + r)) : Prop :=
  (∀ m, (Δ m).IsSymm ∧ delta_i (Δ m) = 0) ∧ ∀ j j' : coefficient_sum_type g r M, (∀ m, theta_series_lie_algebra.co M (T m) j' ≠ 0) →
    (fun s m => theta_series_lie_algebra.co M (perturbed_matrix (T m) (Δ m) 0 s) j / theta_series_lie_algebra.co M (perturbed_matrix (T m) (Δ m) 0 s) j') ∈ structure_morphism_data δ
def coefficient_differentiability_property (g M : ℕ) : Prop := ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → triplet_structure (g + r)) (pairing_eq_f_zero : ℕ → coefficient_sum_type g r M × coefficient_sum_type g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ extended_siegel_domain g r) →
  (∀ j, δ (fun m => scaling_factor_existence (theta_series_lie_algebra.co M (T m)) j : ℕ → ℂ) = (fun m => pairing_eq_f_zero m j : ℕ → ℂ)) →
  (∀ c c' m, pairing_eq_f_zero m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : triplet_structure (g + r), Δ.IsSymm ∧ delta_i Δ = 0 ∧
    ∀ j, theta_series_lie_algebra.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => scaling_factor_existence (theta_series_lie_algebra.co M (T m + s • Δ)) j) (pairing_eq_f_zero m j) 0
theorem E_g_eq_algebraMap {z : is_real_vector S} {f : ℕ → ℂ} (h : ∀ m, (z m : ℂ) = f m) : germ_eval_ring_hom S z = degree_sequence S.𝒰 f := congrArg (degree_sequence S.𝒰) (funext h)
def bracket_scaled (M : ℕ) (T Δ : triplet_structure (g + r)) (c : separating_model_data g M) (o : optional_ordered_pair r) (a s : ℂ) : ℂ :=
  cone_pullback_descent M (delta_i T) c (cross_block_apply T o) (cross_block_apply Δ o) s + 2 * Real.pi * I * (quadratic_form_bottom_block Δ o + 2 * s * a)
theorem coefficient_has_derivative_under_symmetric_perturbation {T Δ : triplet_structure (g + r)} {S : triplet_structure r} (hT : T ∈ extended_siegel_domain g r) (hΔ : Δ.IsSymm ∧ delta_i Δ = 0) (hS : S.IsSymm) {s : ℂ}
    {o : optional_ordered_pair r} {c : separating_model_data g M} (h : poly_size_bound M (delta_i T) c (cross_block_apply T o + s • cross_block_apply Δ o) ≠ 0) :
    HasDerivAt (fun s => theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) (o, c)) (theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) (o, c) * bracket_scaled M T Δ c o (imag_det_def S o) s) s := by
  simp only [fun s => (perturbed_co_factorization (M := M) hT hΔ.1 hΔ.2 hS s).2]
  exact hasDerivAt_product_exp_quadratic hT.2 _ _ h _ _ _
theorem coefficient_ratio_equals_theta_quotient_ratio {T Δ : triplet_structure (g + r)} {S : triplet_structure r} (hT : T ∈ extended_siegel_domain g r) (hΔ : Δ.IsSymm ∧ delta_i Δ = 0) (hS : S.IsSymm) (s : ℂ)
    (o : optional_ordered_pair r) (c c' : separating_model_data g M) : theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) (o, c) / theta_series_lie_algebra.co M (perturbed_matrix T Δ S s) (o, c') =
      poly_size_bound M (delta_i T) c (cross_block_apply T o + s • cross_block_apply Δ o) / poly_size_bound M (delta_i T) c' (cross_block_apply T o + s • cross_block_apply Δ o) := by
  rw [(perturbed_co_factorization hT hΔ.1 hΔ.2 hS s).2, (perturbed_co_factorization hT hΔ.1 hΔ.2 hS s).2, mul_div_mul_right _ _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)]

namespace germ_data_structure
variable {D : quaternion_structure S (optional_ordered_pair r) (separating_model_data g M) X} {T : ℕ → triplet_structure (g + r)} {𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M} (L : germ_data_structure D T 𝒟)
include L
theorem nonzero_iff_co_nonzero {m o} {c : separating_model_data g M} : poly_size_bound M (delta_i (T m)) c (cross_block_apply (T m) o) ≠ 0 ↔ theta_series_lie_algebra.co M (T m) (o, c) ≠ 0 := by
  rw [co_gaussian_formula (L.mem m).1, mul_ne_zero_iff_right (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)]
theorem dx_nonzero_iff_co_nonzero {m o} {c : separating_model_data g M} : D.x o c m ≠ 0 ↔ theta_series_lie_algebra.co M (T m) (o, c) ≠ 0 := by
  rw [← div_ne_zero_iff.trans (and_iff_left (L.ne m o)), ← show _ = _ / _ from L.x o c m]
  exact ZeroMemClass.coe_eq_zero.not.symm
theorem dx_ratio_eq_co_ratio (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) = theta_series_lie_algebra.co M (T m) (o, c') / theta_series_lie_algebra.co M (T m) (o, c) :=
  (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
    ((congrArg₂ (· / ·) (L.x o c' m) (L.x o c m)).trans (div_div_div_cancel_right₀ (L.ne m o) _ _))
theorem dx_ratio_eq_ratio (o c c' m) : ((D.x o c' m / D.x o c m : S.k m) : ℂ) =
    poly_size_bound M (delta_i (T m)) c' (cross_block_apply (T m) o) / poly_size_bound M (delta_i (T m)) c (cross_block_apply (T m) o) := by
  rw [L.dx_ratio_eq_co_ratio, co_gaussian_formula (L.mem m).1, co_gaussian_formula (L.mem m).1, mul_div_mul_right _ _ (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _)]
theorem one_2 (o) : D.x o (D.c₀ o) = 1 := funext fun m => Subtype.ext ((L.x o _ m).trans (div_self (L.ne m o)))
theorem dx_div_c0_eq_dx (o c) : D.x o c / D.x o (D.c₀ o) = D.x o c := by rw [L.one_2, div_one]
theorem perm_from_sum_elim (tan : coefficient_differentiability_property g M) (δ : D.is_derivation_subring_filter_adjoin) : ∃ Δ, structure_main_conditions T δ Δ := by
  have h1 : ∀ j : coefficient_sum_type g r M × coefficient_sum_type g r M, ∃ d : ℕ → ℂ, δ (degree_sequence S.𝒰 fun m => scaling_factor_existence (theta_series_lie_algebra.co M (T m)) j) = degree_sequence S.𝒰 d ∧
      (j.1.1 = none → j.2.1 = none → d = 0) := fun j => by
    by_cases h : j.1.1 = none ∧ j.2.1 = none
    · obtain ⟨⟨o, c⟩, o', c'⟩ := j
      obtain ⟨rfl, rfl⟩ : o = none ∧ o' = none := h
      refine ⟨0, (quaternion_structure.derivation_vanishes_on_k0 δ ?_).trans (map_zero _).symm, fun _ _ => rfl⟩
      rw [← E_g_eq_algebraMap (z := D.u c / D.u c') fun m => ?_, germ_div]
      · exact div_mem (L.ring_hom_agreement_on_vanishing_elements.2 c) (L.ring_hom_agreement_on_vanishing_elements.2 c')
      · have := L.ne m none
        rw [scaling_factor_existence, co_none_eq (L.mem m).1, co_none_eq (L.mem m).1]
        rw [co_none_eq (L.mem m).1] at this
        exact (map_div₀ (algebraMap (S.k m) ℂ) _ _).trans
          ((congrArg₂ (· / ·) (L.u c m) (L.u c' m)).trans (div_div_div_cancel_right₀ this _ _))
    · obtain ⟨d, hd⟩ := Quot.exists_rep (δ (degree_sequence S.𝒰 fun m => scaling_factor_existence (theta_series_lie_algebra.co M (T m)) j))
      exact ⟨d, hd.symm, fun a b => absurd ⟨a, b⟩ h⟩
  choose d h1 h2 using h1
  obtain ⟨Δ, a, b⟩ := ultrafilter_choice (P := fun Δ : triplet_structure (g + r) => Δ.IsSymm ∧ delta_i Δ = 0)
    ((tan r S.𝒰 T (fun m j => d j m) (δ.restrictScalars ℤ) L.mem h1 fun c c' m => congrFun (h2 _ rfl rfl) m).mono
      fun m ⟨Δ, p, q, t⟩ => ⟨Δ, ⟨p, q⟩, t⟩)
  refine ⟨Δ, a, fun j j' hj => ⟨d (j, j'), ?_, b.mono fun m hm => ?_⟩⟩
  · simp only [perturbed_at_zero_s]
    exact h1 (j, j')
  · simp only [perturbed_at_zero]
    exact hm (j, j') (hj m)
variable {δ : D.is_derivation_subring_filter_adjoin} {Δ : ℕ → triplet_structure (g + r)} (G : structure_main_conditions T δ Δ)
include G
theorem ratio_function_in (o) {c₁ : separating_model_data g M} (h : ∀ m, theta_series_lie_algebra.co M (T m) (o, c₁) ≠ 0) (c) : (fun s m =>
    poly_size_bound M (delta_i (T m)) c (cross_block_apply (T m) o + s • cross_block_apply (Δ m) o) / poly_size_bound M (delta_i (T m)) c₁ (cross_block_apply (T m) o + s • cross_block_apply (Δ m) o)) ∈ structure_morphism_data δ := by
  simpa only [fun m => coefficient_ratio_equals_theta_quotient_ratio (M := M) (L.mem m) (G.1 m) isSymm_zero] using G.2 (o, c) (o, c₁) h
theorem col_diag_commute (o) {c₁ : separating_model_data g M} (h : ∀ m, theta_series_lie_algebra.co M (T m) (o, c₁) ≠ 0) (c) : δ (germ_eval_ring_hom S (D.x o c / D.x o c₁)) =
    degree_sequence S.𝒰 fun m => coercion_difference M (delta_i (T m)) c₁ (cross_block_apply (T m) o) (cross_block_apply (Δ m) o) c := by
  have := subring_membership_gives_germ_deriv (L.ratio_function_in G o h c) (.of_forall fun m => theta_quotient_has_deriv_at_point (L.mem m).2 _ _ (s := 0)
    (by rw [zero_smul, add_zero]; exact L.nonzero_iff_co_nonzero.2 (h m)) c)
  simp only [zero_smul, add_zero] at this
  exact (congrArg δ (E_g_eq_algebraMap (L.dx_ratio_eq_ratio o c₁ c))).trans this
theorem delta_of_x_eq (o c) : δ (germ_eval_ring_hom S (D.x o c)) = degree_sequence S.𝒰 fun m => coercion_difference M (delta_i (T m)) (D.c₀ o) (cross_block_apply (T m) o) (cross_block_apply (Δ m) o) c := by
  rw [← L.col_diag_commute G o (L.ne · o), L.dx_div_c0_eq_dx]
theorem alternating_bilinear_form_siegel_parabolic_covering (o b) : D.saturation_set δ o b = degree_sequence S.𝒰 fun m => coercion_difference M (delta_i (T m)) (D.c₀ none) 0 (cross_block_apply (Δ m) o) b := by
  simp only [quaternion_structure.saturation_set, L.delta_of_x_eq G, fun m => L.A m o]
  exact (ultrafilter_limit_of_finite_sum_of_products (fun c m => (D.A o b c m : ℂ)) _).symm
theorem main_result_lp (o) {c : separating_model_data g M} (h : ∀ m, theta_series_lie_algebra.co M (T m) (o, c) ≠ 0) : D.block_submodule_construction δ o c = degree_sequence S.𝒰 fun m =>
    two_pow_d_le_D M (delta_i (T m)) c (cross_block_apply (T m) o) (cross_block_apply (Δ m) o) - two_pow_d_le_D M (delta_i (T m)) (D.c₀ none) 0 (cross_block_apply (Δ m) o) := by
  rw [funext fun m => (L.cons_vector_def m c _ (cross_block_apply (Δ m) o) (L.nonzero_iff_co_nonzero.2 (h m))).2, ultrafilter_limit_commutes_with_multivariate_polynomial_evaluation, quaternion_structure.block_submodule_construction, E_g_eq_algebraMap L.ζ, funext (L.alternating_bilinear_form_siegel_parabolic_covering G o),
    funext fun e => E_g_eq_algebraMap (L.u e), funext fun e => E_g_eq_algebraMap (z := D.x o e / D.x o c) (L.dx_ratio_eq_ratio o c e)]
theorem delta_x_expansion_sum (o c) : δ (germ_eval_ring_hom S (D.x o c)) = ∑ b, aeval (option_eval_selector (germ_eval_ring_hom S D.ζ) (fun e => germ_eval_ring_hom S (D.u e)) (fun _ => 0)
    fun e => germ_eval_ring_hom S (D.x o e)) (𝒟 (D.c₀ o) c b) * D.saturation_set δ o b := by
  rw [L.delta_of_x_eq G, funext fun m => (L.cons_vector_def m _ _ (cross_block_apply (Δ m) o) (L.nonzero_iff_co_nonzero.2 (L.ne m o))).1 c, ultrafilter_limit_of_finite_sum_of_products]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ultrafilter_limit_commutes_with_multivariate_polynomial_evaluation, L.alternating_bilinear_form_siegel_parabolic_covering G, E_g_eq_algebraMap L.ζ, funext fun e => E_g_eq_algebraMap (L.u e),
    funext fun e => (congrArg (germ_eval_ring_hom S) (L.dx_div_c0_eq_dx o e)).symm.trans (E_g_eq_algebraMap (L.dx_ratio_eq_ratio o _ e))]
  rfl
theorem ratio_function_in_under_vanishing (o) (p : ℕ → separating_model_data g M → ℂ) (hp : ∀ c, δ (degree_sequence S.𝒰 (p · c)) = 0) (i) : (fun s m =>
    option_eval_selector (epsilon_M M) (growth_factor_growth_sequence_moments M (D.c₀ none) (delta_i (T m))) (p m) (fun e => poly_size_bound M (delta_i (T m)) e (cross_block_apply (T m) o + s • cross_block_apply (Δ m) o) /
      poly_size_bound M (delta_i (T m)) (D.c₀ o) (cross_block_apply (T m) o + s • cross_block_apply (Δ m) o)) i) ∈ structure_morphism_data δ := by
  have a : degree_sequence S.𝒰 (fun _ => epsilon_M M) ∈ D.k₀ := by rw [← E_g_eq_algebraMap L.ζ]; exact L.ring_hom_agreement_on_vanishing_elements.1
  have b : ∀ e, degree_sequence S.𝒰 (fun m => growth_factor_growth_sequence_moments M (D.c₀ none) (delta_i (T m)) e) ∈ D.k₀ := fun e => by
    rw [← E_g_eq_algebraMap (L.u e)]; exact L.ring_hom_agreement_on_vanishing_elements.2 e
  exact derivation_membership_preserved_under_limit (quaternion_structure.derivation_vanishes_on_k0 δ a) (fun e => ⟨quaternion_structure.derivation_vanishes_on_k0 δ (b e), quaternion_structure.derivation_vanishes_on_k0 δ (inv_mem (b e))⟩) hp (L.ratio_function_in G o (L.ne · o)) i
theorem delta_eq_difference (h0 : ∀ o b, δ (D.saturation_set δ o b) = 0) (o) {c : separating_model_data g M} (h : ∀ m, theta_series_lie_algebra.co M (T m) (o, c) ≠ 0) :
    δ (D.evaluate_group_homomorphism_at_point δ (D.x o c)) = D.block_submodule_construction δ o c - D.block_submodule_construction δ o (D.c₀ o) := by
  have t := mul_mem (L.ratio_function_in G o h (D.c₀ o)) (sum_mem (t := Finset.univ) fun b _ => mul_mem
    (mv_poly_eval_in_subring (L.ratio_function_in_under_vanishing G o 0 fun _ => map_zero δ) (𝒟 (D.c₀ o) c b)) (constant_sequence_in_subring (L.alternating_bilinear_form_siegel_parabolic_covering G o b ▸ h0 o b)))
  have z : ∀ m {c : separating_model_data g M}, theta_series_lie_algebra.co M (T m) (o, c) ≠ 0 → poly_size_bound M (delta_i (T m)) c (cross_block_apply (T m) o + (0 : ℂ) • cross_block_apply (Δ m) o) ≠ 0 :=
    fun m c h => by rw [zero_smul, add_zero]; exact L.nonzero_iff_co_nonzero.2 h
  have := subring_membership_gives_germ_deriv t (.of_forall fun m => ((log_derivative_has_derivative_at_shift (L.mem m).2 _ _ (z m (h m))).sub
    (log_derivative_has_derivative_at_shift (L.mem m).2 _ _ (z m (L.ne m o)))).congr_of_eventuallyEq (by
      filter_upwards [unit_eigenvalue_nonzero (L.mem m).2 _ (cross_block_apply (Δ m) o) (L.nonzero_iff_co_nonzero.2 (h m)),
        unit_eigenvalue_nonzero (L.mem m).2 _ (cross_block_apply (Δ m) o) (L.nonzero_iff_co_nonzero.2 (L.ne m o))] with s a b
      refine Eq.trans ?_ (difference_of_log_derivatives (L.mem m).2 _ _ b a)
      simp only [Pi.mul_apply, Finset.sum_apply, inv_div]
      exact congrArg (_ * ·) ((L.cons_vector_def m _ _ _ b).1 c).symm))
  rw [L.main_result_lp G o h, L.main_result_lp G o (L.ne · o), ← map_sub, quaternion_structure.evaluate_group_homomorphism_at_point, L.delta_of_x_eq G, ← L.dx_div_c0_eq_dx o c,
    E_g_eq_algebraMap (z := D.x o c / D.x o (D.c₀ o)) (L.dx_ratio_eq_ratio o _ c), ← ultrafilter_limit_commutes_with_inverse, ← map_mul]
  refine (congrArg δ (congrArg _ (funext fun m => ?_))).trans (this.trans (congrArg _ (funext fun m => ?_)))
  · simp only [Pi.mul_apply, Finset.sum_apply, Pi.inv_apply, inv_div, zero_smul, add_zero]
    exact congrArg (_ * ·) ((L.cons_vector_def m _ _ _ (L.nonzero_iff_co_nonzero.2 (L.ne m o))).1 c)
  · simp only [Pi.sub_apply, zero_smul, add_zero]
    exact (sub_sub_sub_cancel_right _ _ _).symm
theorem evaluate_group_homomorphism_at_point (χ) : D.evaluate_group_homomorphism_at_point δ (D.l χ) = ∑ o, D.e χ o * degree_sequence S.𝒰 fun m =>
    bracket_scaled M (T m) (Δ m) (D.c₀ o) o 0 0 - bracket_scaled M (T m) (Δ m) (D.c₀ none) none 0 0 := by
  have e : germ_eval_ring_hom S (D.l χ) = 1 * ∏ o, degree_sequence S.𝒰
      (fun m => theta_series_lie_algebra.co M (T m) (o, D.c₀ o) / theta_series_lie_algebra.co M (T m) (none, D.c₀ none)) ^ D.e χ o := by
    simp only [one_mul, ← ultrafilter_limit_commutes_with_integer_power, ← map_prod]
    exact E_g_eq_algebraMap fun m => (L.l χ m).trans ((prod_div_pow_eq_prod_pow_when_exponents_sum_zero _ _ (L.sum χ) (L.ne m none)).symm.trans (by rw [Finset.prod_apply]; rfl))
  have n : ∀ o, degree_sequence S.𝒰 (fun m => theta_series_lie_algebra.co M (T m) (o, D.c₀ o) / theta_series_lie_algebra.co M (T m) (none, D.c₀ none)) ≠ 0 := fun o =>
    ultrafilter_limit_nonzero_if_all_terms_nonzero fun m => div_ne_zero (L.ne m o) (L.ne m none)
  rw [quaternion_structure.evaluate_group_homomorphism_at_point, e, log_derivatives δ _ _ _ n one_ne_zero, δ.map_one_eq_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_
  have a : ∀ m o, HasDerivAt (fun s => theta_series_lie_algebra.co M (perturbed_matrix (T m) (Δ m) 0 s) (o, D.c₀ o)) _ 0 := fun m o =>
    coefficient_has_derivative_under_symmetric_perturbation (L.mem m) (G.1 m) isSymm_zero (by rw [zero_smul, add_zero]; exact L.nonzero_iff_co_nonzero.2 (L.ne m o))
  have := subring_membership_gives_germ_deriv (G.2 (o, D.c₀ o) (none, D.c₀ none) (L.ne · none))
    (.of_forall fun m => (a m o).div (a m none) (by rw [perturbed_at_zero_s]; exact L.ne m none))
  simp only [perturbed_at_zero_s] at this
  rw [this, inv_mul_eq_iff_eq_mul₀ (n o), ← map_mul]
  refine congrArg _ (funext fun m => ?_)
  have := L.ne m none
  simp only [Pi.mul_apply, bracket_scaled, mul_zero, zero_mul]
  field_simp
end germ_data_structure

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
