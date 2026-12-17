import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open Set Metric Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

variable {X : Type} {n : ℕ}

private lemma cone_add_scaled_power (T : local_data_structure_discriminant_height_main X n) {φ φ' : X → ℝ} {l l' : lifting_data_valuation_ring_axioms n → ℂ} (e : ℤ) (h : T.filtration_isomorphic φ l)
    (h' : T.filtration_isomorphic φ' l') : T.filtration_isomorphic (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + |(e : ℝ)| * C', fun ζ hζ => ?_⟩
  obtain ⟨hl, hb⟩ := hC ζ hζ
  obtain ⟨hl', hb'⟩ := hC' ζ hζ
  refine ⟨mul_ne_zero hl (zpow_ne_zero e hl'), ?_⟩
  have hn : ‖l ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl)
  have hn' : ‖l' ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl')
  have house_pow_le_pow_house : (‖l' ζ‖ ^ e) ^ 2 = (‖l' ζ‖ ^ 2) ^ e := by
    rw [← zpow_natCast, ← zpow_natCast (‖l' ζ‖) 2, ← zpow_mul, ← zpow_mul, mul_comm]
  have nonvanishing_log_representation : Real.log (‖l ζ * l' ζ ^ e‖ ^ 2) = Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2) := by
    rw [norm_mul, norm_zpow, mul_pow, house_pow_le_pow_house, Real.log_mul hn (zpow_ne_zero e hn'), Real.log_zpow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nonvanishing_log_representation]
  calc |φ (T.ι ζ) + e * φ' (T.ι ζ) - (Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2))|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + e * (φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2))| := by ring_nf
    _ ≤ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| + |(e : ℝ)| * |φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C + |(e : ℝ)| * C' := by gcongr

private lemma cone_contains_zero (T : local_data_structure_discriminant_height_main X n) : T.has_log_norm_bound 0 :=
  ⟨fun _ => 1, differentiableOn_const 1, 0, fun _ _ => ⟨one_ne_zero, by simp⟩⟩

private lemma cone_add_scaled (T : local_data_structure_discriminant_height_main X n) {φ φ' : X → ℝ} (e : ℤ) (h : T.has_log_norm_bound φ)
    (h' : T.has_log_norm_bound φ') : T.has_log_norm_bound (φ + (e : ℝ) • φ') := by
  obtain ⟨l, hd, hl⟩ := h
  obtain ⟨l', hd', hl'⟩ := h'
  refine ⟨fun ζ => l ζ * l' ζ ^ e, hd.mul (hd'.zpow (Or.inl fun ζ hζ => ?_)), cone_add_scaled_power T e hl hl'⟩
  obtain ⟨C, hC⟩ := hl'
  exact (hC ζ hζ).1

private lemma identity_is_covering_map [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := fun x _ => by
  have : Unique ((id : X → X) ⁻¹' {x}) := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext y.2⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.prodUnique _ _).symm, fun _ => rfl⟩

private lemma le_preserved_under_scalar_mult {U : structure_with_polynomial_data X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (k : ℕ) :
    U.Le ((k : ℝ) • φ) ((k : ℝ) • φ') := by
  obtain ⟨D, hD⟩ := h
  refine ⟨k * D, fun x hx => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hD x hx, (k.cast_nonneg : (0 : ℝ) ≤ k)]

variable [TopologicalSpace X]

private lemma le_implies_domain_subset {U : structure_with_polynomial_data X n} {φ φ' : X → ℝ} (h : U.Le φ φ') : U.bounded_function_subalgebra φ ⊆ U.bounded_function_subalgebra φ' := by
  obtain ⟨D, hD⟩ := h
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, C * Real.exp D, fun x hx => ?_⟩
  have valuation_compat_4 : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((by positivity : (0 : ℝ) ≤ ‖f x‖ ^ 2).trans (hC x hx))
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ C * Real.exp (φ' x + D) := by gcongr; exact hD x hx
    _ = C * Real.exp D * Real.exp (φ' x) := by rw [Real.exp_add]; ring

private lemma bound_monotone_increasing_hahn_series_coefficients_and_embeddings {U : structure_with_polynomial_data X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (hφ : U.algebraic_independence_bounding φ) : U.algebraic_independence_bounding φ' := by
  obtain ⟨k, hk, f, hf, rational_in_zmultiples_implies_zero⟩ := hφ
  exact ⟨k, hk, f, le_implies_domain_subset (le_preserved_under_scalar_mult h k) hf, rational_in_zmultiples_implies_zero⟩

private lemma le_antisymmetry_preserves_growth {U : structure_with_polynomial_data X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {σ : ℂ → X}
    {a : ℝ} (hσ : U.power_series_interpolation_condition σ) (ho : log_growth_condition_height_bound_conjectures_3 σ φ' a) : log_growth_condition_height_bound_conjectures_3 σ φ a := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  obtain ⟨c, hc⟩ := ho
  refine ⟨c + |D| + |D'|, ?_⟩
  filter_upwards [hc, hσ.1] with s hs hs'
  have h1 := hD _ hs'.2
  have h2 := hD' _ hs'.2
  rw [abs_le] at hs ⊢
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := hs
  constructor <;> linarith [le_abs_self D, le_abs_self D', abs_nonneg D, abs_nonneg D']

private lemma le_antisymmetry_preserves_integral_bound {U : structure_with_polynomial_data X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {A : dynamical_system_data X}
    (hA : A.meromorphic_order_bound U φ) : A.meromorphic_order_bound U φ' :=
  fun σ a hσ ho => hA σ a hσ (le_antisymmetry_preserves_growth h h' hσ ho)

private lemma le_from_chartwise_comparison (common : pullback_covering_property) {U : structure_with_polynomial_data X n} {φ φ' : X → ℝ} {N : ℕ} {T : Fin N → local_data_structure_discriminant_height_main X n}
    (hU : U.connected_branch_chart) (hT : ratio_set_condition U T) (hφ : ContinuousOn φ U.Ω) (hφ' : ContinuousOn φ' U.Ω)
    (h : ∀ γ, ∃ l, (T γ).filtration_isomorphic φ l ∧ (T γ).filtration_isomorphic φ' l) : U.Le φ φ' := by
  choose l hl hl' using h
  choose C hC using hl
  choose C' hC' using hl'
  set D := ∑ γ, (|C γ| + |C' γ|) with hd_def
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → φ x - φ' x ≤ D := by
    intro x hx hxV
    obtain ⟨γ, hball, hι⟩ := hT.2 x hx hxV
    have h_main_implication_4 := hT.1 γ
    have hdom : (T γ).V.p x ∈ (T γ).image_subring :=
      ⟨ball_subset_ball (by linarith [h_main_implication_4.2.1]) hball, h_main_implication_4.1.1.2.1 x (hxV γ)⟩
    have h1 := (hC γ _ hdom).2
    have h2 := (hC' γ _ hdom).2
    rw [hι] at h1 h2
    have hγ : |C γ| + |C' γ| ≤ D :=
      Finset.single_le_sum (f := fun γ => |C γ| + |C' γ|) (fun _ _ => by positivity) (Finset.mem_univ γ)
    rw [abs_le] at h1 h2
    linarith [le_abs_self (C γ), le_abs_self (C' γ)]
  have hcov : U.degree_d_covering (id : X → X) 1 := ⟨identity_is_covering_map _, fun x _ => by simp⟩
  have h_forall_i_5 := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hT.1 γ).1).2.2 X id 1 hcov
  refine ⟨D, fun x hx => ?_⟩
  have hx' : x ∈ closure {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} := h_forall_i_5 hx
  have hcont : ContinuousWithinAt (fun y => φ y - φ' y) {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} x :=
    ((hφ.sub hφ') x hx).mono fun y hy => hy.1
  have hsub : (fun y => φ y - φ' y) '' {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} ⊆ Iic D := by
    rintro _ ⟨y, hy, rfl⟩
    exact valuation_bound_estimate_discriminant_solution_decomposition y hy.1 hy.2
  have hle : φ x - φ' x ∈ Iic D := closure_minimal hsub isClosed_Iic (hcont.mem_closure_image hx')
  simp only [mem_Iic] at hle
  linarith

theorem cone_main_result_cone_fundamental_theory_4 : cone_le_relation_axioms_from_independence_data := fun h _ _ _ _ _ _ =>
  ⟨fun T _ _ e hl hl' => cone_add_scaled_power T e hl hl',
    fun T e => ⟨cone_contains_zero T, cone_add_scaled T e⟩,
    fun _ _ hU hT hφ hφ' hl => le_from_chartwise_comparison h.common hU hT hφ hφ' hl,
    fun hle => ⟨le_implies_domain_subset hle, bound_monotone_increasing_hahn_series_coefficients_and_embeddings hle, fun hle' _ hA => le_antisymmetry_preserves_integral_bound hle hle' hA⟩⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
