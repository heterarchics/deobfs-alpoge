module
public import Proofs.height_inequality_finite
public import Proofs.coefficient_growth_bound
public import Proofs.entropy_valuation_bound
import Proofs.reduction_map_monotonicity
import Proofs.reduction_map_commutes

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)


theorem sum_bound_with_ratio {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {lo hi : ℝ≥0} (hlo : 0 < lo) {V : Type} [Fintype V]
    (u : V → O) (hu : Function.Injective fun v => ι (u v)) {T₀ union_finset F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.field_map T₀ ⊞₂ Z.field_map union_finset = 0) (hF : ∀ v, Z.field_map F₁ ⊞₂ Z.field_map (F₂ v) = Z.field_map T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : is_step_function_matrix_step_filtration_foundations y n) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) n) {δ : ℝ}
    (h_directed : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.prime_power_vanishing.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - D.prime_power_vanishing.digit_weighted_with_piecewise_gamma)
    (h₂ : ∀ v, α₂ ≤ D.prime_power_vanishing.local_energy_density (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, fin_sum_inclusion (D.z w) union_finset)
    (hr : p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ r) (v' : V) :
    ∑ v, Z.integrated D.prime_power_vanishing (ι (u v) : OnePoint (algebraic_closure_zmod P)) q ≤
      (hi / lo : ℝ) * Z.integrated D.prime_power_vanishing (ι (u v') : OnePoint (algebraic_closure_zmod P)) q +
        ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with kappa_def_2
  have h_log_ratio : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_nonneg_expression : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_log_ratio.le
  have h_kappa_mul_lo : κ * lo = hi := by rw [kappa_def_2]; field_simp
  have hr0 : 0 ≤ r := le_trans (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hr
  set a2_2 : OnePoint (algebraic_closure_zmod P) := (ι (u v') : OnePoint (algebraic_closure_zmod P)) with hxv
  set p : algebraic_closure_zmod P × algebraic_closure_zmod P := matrix_to_pair (one_point_matrix_matrix_step_filtration_foundations a2_2) with min_fac_def
  have hp : p ≠ 0 := by
    intro h0
    have h2 : p.2 = 1 := rfl
    rw [h0] at h2
    exact zero_ne_one h2
  set H := Z.filtration_from_basis D.prime_power_vanishing p with hH
  have hp' : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have term_cwfroh : p_adic_norm_formula H ≤ r := by
    have analyticity_hyp_2 := Z.z_function_equality D.prime_power_vanishing hp hp'
    have h1 : p_adic_norm_formula H ^ 2 = p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 := by
      rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, hH, analyticity_hyp_2]
    have ha := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 H
    have hb' := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 (D.prime_power_vanishing.box_sum_over_finite_set (0, 1))
    nlinarith
  have hV : OnePoint.infty ∉ Finset.univ.image fun v => (ι (u v) : OnePoint (algebraic_closure_zmod P)) := by
    simp [Finset.mem_image]
  have hI := Z.height_inequality_variant D.prime_power_vanishing hy (Finset.univ.image fun v => (ι (u v) : OnePoint (algebraic_closure_zmod P))) hV q hp
  rw [Finset.sum_image (fun a _ b _ hab => hu (OnePoint.coe_injective hab)), normed_smul_metric_space.hermitian_trace_form_symmetric] at hI
  have hg : (!![(1 : O), -u v'; 0, 1]).det = 1 := by simp [Matrix.det_fin_two]
  have hgx : (!![(1 : O), -u v'; 0, 1]).map ι = one_point_matrix_matrix_step_filtration_foundations a2_2 := by
    rw [show one_point_matrix_matrix_step_filtration_foundations a2_2 = !![1, -ι (u v'); 0, 1] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have complex_structure_sq := Z.coefficient_growth_bound_scaled_section_coefficient_bounds D.prime_power_vanishing hg hgx (hx v') hq
  rw [normed_smul_metric_space.hermitian_trace_form_symmetric, ← min_fac_def, ← hH] at complex_structure_sq
  have hpos := Z.entropy_sum_bound_additive_combinatorics_sieve D hp union_finset
  rw [← hH] at hI hpos
  have h_tensor_in_box := normed_smul_metric_space.additive_pairing H (Z.field_map T₀) (Z.field_map union_finset)
  rw [hT, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3] at h_tensor_in_box
  have h_inner_add_le := normed_smul_metric_space.additive_pairing H (Z.field_map F₁) (Z.field_map (F₂ v'))
  rw [hF v'] at h_inner_add_le
  have hy1 : |fin_sum_inclusion H (Z.field_map y) - fin_sum_inclusion H (Z.field_map (hi • F₁))| ≤ p_adic_norm_formula H * dist (Z.field_map y) (Z.field_map (hi • F₁)) :=
    normed_smul_metric_space.cross_inner_product_approx _ _ _
  have hx1 : |fin_sum_inclusion H (Z.field_map (x v')) - fin_sum_inclusion H (Z.field_map (lo • F₂ v'))| ≤
      p_adic_norm_formula H * dist (Z.field_map (x v')) (Z.field_map (lo • F₂ v')) := normed_smul_metric_space.cross_inner_product_approx _ _ _
  have hdy : dist (Z.field_map y) (Z.field_map (hi • F₁)) ≤ δ := le_trans (Z.dist_nonexpanding_under _ _) h_directed
  have hdx : dist (Z.field_map (x v')) (Z.field_map (lo • F₂ v')) ≤ δ := le_trans (Z.dist_nonexpanding_under _ _) (hxd v')
  rw [Z.proj_smul_x, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at hy1
  rw [Z.proj_smul_x] at hdy
  rw [Z.proj_smul_x, normed_smul_metric_space.inner_smul_right_normed_cone_structure] at hx1
  rw [Z.proj_smul_x] at hdx
  have hny : p_adic_norm_formula H * dist (Z.field_map y) (hi • Z.field_map F₁) ≤ r * δ :=
    mul_le_mul term_cwfroh hdy dist_nonneg hr0
  have hnx : p_adic_norm_formula H * dist (Z.field_map (x v')) (lo • Z.field_map (F₂ v')) ≤ r * δ :=
    mul_le_mul term_cwfroh hdx dist_nonneg hr0
  have hy2 := (abs_le.1 hy1).2
  have hx2 := (abs_le.1 hx1).2
  have hc : (lo : ℝ) * fin_sum_inclusion H (Z.field_map (F₂ v')) ≥ α₂ - Z.integrated D.prime_power_vanishing a2_2 q - r * δ := by
    have := h₂ v'; linarith
  have hc' : (hi : ℝ) * fin_sum_inclusion H (Z.field_map (F₂ v')) ≥ κ * (α₂ - Z.integrated D.prime_power_vanishing a2_2 q - r * δ) := by
    have := mul_le_mul_of_nonneg_left hc h_nonneg_expression
    rw [← h_kappa_mul_lo]; nlinarith [this]
  have hbt : fin_sum_inclusion H (Z.field_map T₀) ≤ b := by linarith
  have ha : (hi : ℝ) * fin_sum_inclusion H (Z.field_map F₁) ≤ (hi : ℝ) * (b - fin_sum_inclusion H (Z.field_map (F₂ v'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
  nlinarith [h₁, hI, complex_structure_sq, hy2, hny, hc', ha]

theorem sum_bound_via_theta {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    {κ o θ : ℝ} (hθ : 0 < θ) (h_theta_le_bound : θ ≤ 1) (hκ : κ ≤ (Fintype.card V : ℝ) * (1 - θ))
    (v_le_bound_expr : ∀ v', ∑ v, f v ≤ κ * f v' + o) : ∑ v, f v ≤ (1 / θ) * max o 0 := by
  classical
  obtain ⟨eval_theta, -, exists_orthogonal_nilpotent_element⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  set m := f eval_theta with hm
  have hm0 : 0 ≤ m := hf eval_theta
  have hsum : (Fintype.card V : ℝ) * m ≤ ∑ w, f w := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => exists_orthogonal_nilpotent_element w hw
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  have hk := v_le_bound_expr eval_theta
  have h_card_le_m_2 : κ * m ≤ (Fintype.card V : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right hκ hm0
  set M := max o 0 with hM
  have valuation_int_part_max_zero : o ≤ M := le_max_left _ _
  have omega1_relation : 0 ≤ M := le_max_right _ _
  have h_eval_zero : (Fintype.card V : ℝ) * m * θ ≤ M := by nlinarith
  have p_eq_maximal_ideal : (Fintype.card V : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have h1 : (1 / θ) * M = M / θ := by ring
  rw [h1]
  have h4 : (Fintype.card V : ℝ) * m * (1 - θ) ≤ M / θ * (1 - θ) :=
    mul_le_mul_of_nonneg_right p_eq_maximal_ideal (by linarith)
  have h5 : M / θ * (1 - θ) + M = M / θ := by field_simp; ring
  have reduction_coordinate_height_dichotomy : (Fintype.card V : ℝ) * (1 - θ) * m = (Fintype.card V : ℝ) * m * (1 - θ) := by ring
  rw [← hm] at hk
  linarith

theorem sum_bound_final {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_theta_le_bound : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O) (hu : Function.Injective fun v => ι (u v))
    (h_ratio_in_oval : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ)) {T₀ union_finset F₁ : M.F} (F₂ : V → M.F)
    (hT : Z.field_map T₀ ⊞₂ Z.field_map union_finset = 0) (hF : ∀ v, Z.field_map F₁ ⊞₂ Z.field_map (F₂ v) = Z.field_map T₀) {n q : ℕ}
    (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F) (hy : is_step_function_matrix_step_filtration_foundations y n) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) n) {δ : ℝ}
    (h_directed : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.prime_power_vanishing.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - D.prime_power_vanishing.digit_weighted_with_piecewise_gamma)
    (h₂ : ∀ v, α₂ ≤ D.prime_power_vanishing.local_energy_density (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, fin_sum_inclusion (D.z w) union_finset)
    (hr : p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ r) (v : V) :
    Z.integrated D.prime_power_vanishing (ι (u v) : OnePoint (algebraic_closure_zmod P)) q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  have hS := sum_bound_via_theta (fun w => Z.integrated D.prime_power_vanishing (ι (u w) : OnePoint (algebraic_closure_zmod P)) q)
    (fun w => Z.z_function_nonneg D.prime_power_vanishing _ q) hθ h_theta_le_bound h_ratio_in_oval
    (Z.sum_bound_with_ratio D hlo u hu F₂ hT hF hq x hy hx h_directed hxd h₁ h₂ hb hr)
  have boolean_component_weight : Z.integrated D.prime_power_vanishing (ι (u v) : OnePoint (algebraic_closure_zmod P)) q ≤ ∑ w, Z.integrated D.prime_power_vanishing (ι (u w) : OnePoint (algebraic_closure_zmod P)) q :=
    Finset.single_le_sum (f := fun w => Z.integrated D.prime_power_vanishing (ι (u w) : OnePoint (algebraic_closure_zmod P)) q)
      (fun w _ => Z.z_function_nonneg D.prime_power_vanishing _ q) (Finset.mem_univ v)
  have omega1_relation := le_max_right ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0
  nlinarith

theorem lattice_point_counting_bound_scaled_section_coefficient_bounds {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ}
    (hθ : 0 < θ) (h_theta_le_bound : θ ≤ 1) {V : Type} [Fintype V] [Nonempty V] (u : V → O)
    (hu : Function.Injective fun v => ι (u v)) (h_ratio_in_oval : (hi / lo : ℝ) ≤ (Fintype.card V : ℝ) * (1 - θ))
    {T₀ union_finset F₁ : M.F} (F₂ : V → M.F) (hT : Z.field_map T₀ ⊞₂ Z.field_map union_finset = 0)
    (hF : ∀ v, Z.field_map F₁ ⊞₂ Z.field_map (F₂ v) = Z.field_map T₀) {n q : ℕ} (hq : 2 * n ≤ q) {y : M.F} (x : V → M.F)
    (hy : is_step_function_matrix_step_filtration_foundations y n) (hx : ∀ v, is_step_function_matrix_step_filtration_foundations (x v) n) {δ : ℝ} (h_directed : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.prime_power_vanishing.local_energy_density (one_point_matrix_matrix_step_filtration_foundations OnePoint.infty) y n - D.prime_power_vanishing.digit_weighted_with_piecewise_gamma)
    (h₂ : ∀ v, α₂ ≤ D.prime_power_vanishing.local_energy_density (toF !![(1 : O), -u v; 0, 1]) (x v) n) (hb : -b ≤ ∑ w, fin_sum_inclusion (D.z w) union_finset)
    (hr : p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ≤ r) :
    ∑ v, Z.integrated D.prime_power_vanishing (ι (u v) : OnePoint (algebraic_closure_zmod P)) q ≤
      (1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  exact sum_bound_via_theta (fun w => Z.integrated D.prime_power_vanishing (ι (u w) : OnePoint (algebraic_closure_zmod P)) q)
    (fun w => Z.z_function_nonneg D.prime_power_vanishing _ q) hθ h_theta_le_bound h_ratio_in_oval
    (Z.sum_bound_with_ratio D hlo u hu F₂ hT hF hq x hy hx h_directed hxd h₁ h₂ hb hr)

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
