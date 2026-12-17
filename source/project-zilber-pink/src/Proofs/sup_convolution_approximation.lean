module

public import Proofs.complete_metric_smul_module
import Proofs.inner_product_integral_identities
import Proofs.clamp_quantization_l1
import Proofs.dense_step_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
open normed_smul_metric_space

theorem sup_convolution_step_formula_orthogonal_pair_lattice_steps_3 (x y : step_function_structure_entropy_decomposition_determinant L) : x ⊞₂ y = height_sum_le_bounded_arithmetic_instances_3 x y := by
  have hx : dist (scaling (1 / 2) (height_sum_le_bounded_arithmetic_instances_3 x y)) x = 1 / 2 * dist x y := by
    rw [dist_comm]; exact inner_product_integral_identities.midpoint_dist_half x y
  have hy : dist (scaling (1 / 2) (height_sum_le_bounded_arithmetic_instances_3 x y)) y = 1 / 2 * dist x y := by
    rw [lattice_op_symmetric, dist_comm, dist_comm x y]; exact inner_product_integral_identities.midpoint_dist_half y x
  have h := katet_metric_space.midpoint_distance_upper_bound_convex_geometry_busemann x y (scaling (1 / 2) (height_sum_le_bounded_arithmetic_instances_3 x y))
  rw [hx, hy] at h
  have hm : katet_metric_space.mid x y = scaling (1 / 2) (height_sum_le_bounded_arithmetic_instances_3 x y) :=
    (dist_eq_zero.1 (by
      nlinarith [dist_nonneg (x := scaling (1 / 2) (height_sum_le_bounded_arithmetic_instances_3 x y)) (y := katet_metric_space.mid x y)])).symm
  change (2 : ℝ≥0) • katet_metric_space.mid x y = height_sum_le_bounded_arithmetic_instances_3 x y
  rw [hm, smul_eq_smul_def, ← smul_mul_smul_2]
  norm_num [scale_one]

theorem add_step_in_D (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3, sum_decomposition_sum_elim]

theorem invariant_2 (x y : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion x y = ∫ p, p.1 * p.2 ∂joint_step_measure x y := by
  show (dist x (const 0) ^ 2 + dist y (const 0) ^ 2 - dist x y ^ 2) / 2 = cross_integral x y
  rw [inner_product_integral_identities.dist_to_zero_sq_equals_inner_product, inner_product_integral_identities.dist_to_zero_sq_equals_inner_product, inner_product_integral_identities.dist_sq_expansion_inner_product_integral_identities_3]
  ring

theorem sup_convolution_marginal_sum (x y : step_function_structure_entropy_decomposition_determinant L) : (x ⊞₂ y).measure_m_equals_opaque_constant = (joint_step_measure x y).map fun p => p.1 + p.2 := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3]; exact eq_map_sum x y

theorem sup_convolution_degree_subadditivity (deg : L → ℝ) (h0 : deg ⊥ = 0)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (x ⊞₂ y) := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3]
  exact deg_sublattice_subadditivity deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) (fun _ => trivial)

theorem clamp_operator_lipschitz (A : ℝ≥0) : LipschitzWith 1 (is_rat_trunc A : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := inner_product_integral_identities.clamp_operator_lipschitz A

theorem soft_threshold_distance_squared (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist x (x.is_rat_trunc A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.measure_m_equals_opaque_constant :=
  inner_product_integral_identities.soft_threshold_distance_squared A x

theorem approx_point_within_delta {δ θ : ℝ} (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : dist x (x.quantize_step δ θ hδ) ≤ δ * √(lift_sum_formula L) :=
  inner_product_integral_identities.approx_point_within_delta hδ x

theorem sublattice_degree_subadditivity (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : step_function_structure_entropy_decomposition_determinant L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    degree_integral_orthogonal_pair_lattice_steps deg x + degree_integral_orthogonal_pair_lattice_steps deg y ≤ degree_integral_orthogonal_pair_lattice_steps deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3]
  exact ⟨deg_sublattice_subadditivity deg P h0 sup hx hy hx' hy', sum_in_sublattice hx hx' hy'⟩

theorem sup_convolution_monotone {x x' y y' : step_function_structure_entropy_decomposition_determinant L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3, sup_convolution_step_formula_orthogonal_pair_lattice_steps_3]
  intro c
  rw [sum_decomposition_sum_elim, sum_decomposition_sum_elim]
  exact iInf₂_mono fun c' _ => iSup_mono fun a => inf_le_inf (h a) (h' _)

theorem coupling_with_convolution (x y : step_function_structure_entropy_decomposition_determinant L) : joint_step_measure x (x ⊞₂ y) = (joint_step_measure x y).map fun p => (p.1, p.1 + p.2) := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3]; exact measure_map_sum_coordinates x y

theorem shift_convolution_commute (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : x.translate_step c ⊞₂ y = (x ⊞₂ y).translate_step c := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3, sup_convolution_step_formula_orthogonal_pair_lattice_steps_3]
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun d => ?_)
  simp only [shift_step_eq_translate, sum_decomposition_sum_elim]
  apply le_antisymm
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e + c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a - c) (le_of_eq (by congr 2; ring))
  · refine le_iInf₂ fun e he => iInf₂_le_of_le (e - c) (by simp at he ⊢; linarith) ?_
    exact iSup_le fun a => le_iSup_of_le (a + c) (le_of_eq (by congr 2 <;> ring))

theorem convolution_with_constant (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : x ⊞₂ const c = x.translate_step c := by
  have hc : (const c : step_function_structure_entropy_decomposition_determinant L) = (const 0 : step_function_structure_entropy_decomposition_determinant L).translate_step c :=
    step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp only [shift_step_eq_translate, const_step_eq_ite, sub_nonpos])
  rw [hc, op_commutativity, shift_convolution_commute, ← zero_eq_const_zero, midpoint_zero_left]

theorem comp_identity (h : chain_threshold_structure id) (x : step_function_structure_entropy_decomposition_determinant L) : comp id h x = x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [comp_step_formula]
  exact le_antisymm (iSup₂_le fun b hb => x.anti hb) (le_iSup₂_of_le a (le_refl a) le_rfl)

theorem scalar_mult_as_composition (t : ℝ≥0) (h : chain_threshold_structure fun a => t * a) (x : step_function_structure_entropy_decomposition_determinant L) : t • x = comp _ h x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [smul_eq_smul_def, scale_step_eq_div, comp_step_formula]
  split_ifs with ht
  · subst ht
    rw [const_step_eq_ite]
    split_ifs with ha <;> simp [ha, x.top]
  · have htp : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    apply le_antisymm
    · exact le_iSup₂_of_le (a / t) (show a ≤ t * (a / t) by rw [mul_div_cancel₀ _ htp.ne'])
        le_rfl
    · refine iSup₂_le fun b hb => x.anti ?_
      have hb : a ≤ t * b := hb
      exact (div_le_iff₀ htp).2 (by linarith)

theorem comp_clamp_eq (A : ℝ≥0) (h : chain_threshold_structure fun a => max (-A) (min A a)) (x : step_function_structure_entropy_decomposition_determinant L) :
    is_rat_trunc A x = comp _ h x := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [restrict_step_eq_ite, comp_step_formula]
  split_ifs with h1 h2
  · refine (eq_top_iff.2 ?_).symm
    rw [← x.top]
    exact iSup_le fun b => le_iSup₂_of_le b (show a ≤ max _ _ from le_max_of_le_left h1) le_rfl
  · refine le_antisymm (le_iSup₂_of_le a (show a ≤ max _ _ from le_max_of_le_right
      (le_min h2 le_rfl)) le_rfl) (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)
    exact x.anti (((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _))
  · refine (eq_bot_iff.2 (iSup₂_le fun b (hb : a ≤ max (-(A : ℝ)) (min A b)) => ?_)).symm
    exact absurd hb (not_le.2 (max_lt (not_le.1 h1) ((min_le_left _ _).trans_lt (not_le.1 h2))))

theorem dist_squared_as_integral_inner_product_integral_identities (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.measure_m_equals_opaque_constant :=
  inner_product_integral_identities.dist_squared_as_integral_inner_product_integral_identities φ ψ hφ hψ x

theorem lipschitz_composition_preserves_lipschitz {φ : ℝ → ℝ} (h : chain_threshold_structure φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := inner_product_integral_identities.lipschitz_composition_preserves_lipschitz h hK

theorem scale_tendsto_identity (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun A : ℝ≥0 => is_rat_trunc A x) atTop (𝓝 x) :=
  inner_product_integral_identities.scale_tendsto_identity x

theorem mutual_approx_bound {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translate_step δ)
    (h₂ : y ≤ x.translate_step δ) :
    dist x y ≤ δ * √(lift_sum_formula L) := inner_product_integral_identities.mutual_approx_bound hδ h₁ h₂

theorem le_relation_closed : IsClosed {p : step_function_structure_entropy_decomposition_determinant L × step_function_structure_entropy_decomposition_determinant L | p.1 ≤ p.2} := inner_product_integral_identities.le_relation_closed

theorem step_membership_closed_set {S : Set L} (hS : valued_lattice.definable_x S ⊆ S) :
    IsClosed {x : step_function_structure_entropy_decomposition_determinant L | ∀ a, x.step a ∈ S} :=
  inner_product_integral_identities.step_membership_closed_set hS

private theorem lp_to_step_additive {φ ψ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) : chain_threshold_structure (φ + ψ) := by
  obtain ⟨C, hC⟩ := hφ.function_growth_bounds
  obtain ⟨D, hD⟩ := hψ.function_growth_bounds
  exact ⟨hφ.mono.add hψ.mono, C + D, fun a => by
    simp only [Pi.add_apply]; nlinarith [abs_add_le (φ a) (ψ a), hC a, hD a]⟩

private theorem growth_bound_constant_nonneg {φ : ℝ → ℝ} {C : ℝ} (hC : ∀ a, |φ a| ≤ C * (1 + |a|)) :
    0 ≤ C := (abs_nonneg _).trans (by simpa using hC 0)

private theorem growth_bounded_composition_closed {φ k : ℝ → ℝ} (hφ : chain_threshold_structure φ) (hk : chain_threshold_structure k) : chain_threshold_structure (φ ∘ k) := by
  obtain ⟨C, hC⟩ := hφ.function_growth_bounds
  obtain ⟨D, hD⟩ := hk.function_growth_bounds
  have valuation_compat_2 := growth_bound_constant_nonneg hC
  refine ⟨hφ.mono.comp hk.mono, C * (1 + D), fun a => (hC (k a)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hD a) valuation_compat_2, mul_nonneg valuation_compat_2 (abs_nonneg a)]

private theorem tail_sum_scalar_mul {e : ℝ} (he : 0 ≤ e) : chain_threshold_structure fun t : ℝ => e * t :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h he, e, fun a => by
    rw [abs_mul, abs_of_nonneg he]; nlinarith [abs_nonneg a]⟩

private theorem growth_bounded_has_growth_bounded_inverse {F : ℝ → ℝ} (hF : chain_threshold_structure F) {e : ℝ} (he : 0 < e) :
    ∃ k : ℝ → ℝ, chain_threshold_structure k ∧ ∀ t, k (F t + e * t) = t := by
  have hs : StrictMono fun t => F t + e * t :=
    hF.mono.add_strictMono (strictMono_mul_left_of_pos he)
  let S : ℝ → Set ℝ := fun s => {t | F t + e * t ≤ s}
  have hlo : ∀ s, min 0 ((s - F 0) / e) ∈ S s := fun s => by
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 0 ((s - F 0) / e)) he.le
    rw [mul_div_cancel₀ _ he.ne'] at h2
    exact show F _ + e * _ ≤ s by linarith [hF.mono (min_le_left 0 ((s - F 0) / e))]
  have bound_monotone_exponent : ∀ s, ∀ t ∈ S s, t ≤ max 0 ((s - F 0) / e) := fun s t (ht : F t + e * t ≤ s) => by
    rcases le_or_gt t 0 with h0 | h0
    · exact h0.trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [le_div_iff₀ he]; linarith [hF.mono h0.le])
  have hbdd : ∀ s, BddAbove (S s) := fun s => ⟨_, bound_monotone_exponent s⟩
  refine ⟨fun s => sSup (S s), ⟨fun s s' hss => csSup_le_csSup (hbdd s') ⟨_, hlo s⟩
    fun t ht => le_trans (show F t + e * t ≤ s from ht) hss, (1 + |F 0|) / e, fun s => ?_⟩,
    fun t => ?_⟩
  · show |sSup (S s)| ≤ _
    have h1 := le_csSup (hbdd s) (hlo s)
    have h2 := csSup_le ⟨_, hlo s⟩ (bound_monotone_exponent s)
    have hq : |(s - F 0) / e| ≤ (1 + |F 0|) / e * (1 + |s|) := by
      rw [abs_div, abs_of_pos he, div_mul_eq_mul_div, div_le_div_iff_of_pos_right he]
      have := abs_sub s (F 0)
      nlinarith [abs_nonneg s, abs_nonneg (F 0)]
    have hK : 0 ≤ (1 + |F 0|) / e * (1 + |s|) := by positivity
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := abs_le.1 hq
    exact abs_le.2 ⟨le_trans (le_min (by linarith) integral_valued_implies_bounded_denominator) h1, h2.trans (max_le hK norm_inv_two_rat_le_one)⟩
  · show sSup (S (F t + e * t)) = t
    rw [show S (F t + e * t) = Set.Iic t from Set.ext fun _ => hs.le_iff_le, csSup_Iic]

private theorem comp_respects_function_equality {φ φ' : ℝ → ℝ} {h : chain_threshold_structure φ} {h' : chain_threshold_structure φ'} (e : φ = φ') (V : step_function_structure_entropy_decomposition_determinant L) :
    comp φ h V = comp φ' h' V := by
  subst e; rfl

private theorem comp_composition_law {f g : ℝ → ℝ} (hf : chain_threshold_structure f) (hg : chain_threshold_structure g) (hgf : chain_threshold_structure (g ∘ f)) (V : step_function_structure_entropy_decomposition_determinant L) :
    comp g hg (comp f hf V) = comp (g ∘ f) hgf V := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  simp only [comp_step_formula]
  apply le_antisymm
  · refine iSup₂_le fun b hb => iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
    exact (show a ≤ g (f c) from (show a ≤ g b from hb).trans (hg.mono (show b ≤ f c from hc)))
  · exact iSup₂_le fun c hc => le_iSup₂_of_le (f c) (show a ≤ g (f c) from hc)
      (le_iSup₂_of_le c (show f c ≤ f c from le_rfl) le_rfl)

private theorem pairing_integral_representation_orthogonal_pair_lattice_steps (V z : step_function_structure_entropy_decomposition_determinant L) {f : ℝ → ℝ} (hf : chain_threshold_structure f) :
    Integrable (fun p : ℝ × ℝ => f p.1 * p.2) (joint_step_measure V z) ∧
      fin_sum_inclusion (comp f hf V) z = ∫ p, f p.1 * p.2 ∂joint_step_measure V z := by
  have hl : joint_step_measure (comp f hf V) z = (joint_step_measure V z).map fun p => (f p.1, p.2) := by
    conv_lhs => rw [← comp_identity inner_product_integral_identities.identity_satisfies_ultrafilter_limit_structure_3 z]
    rw [joint_measure_map_under_composition]; rfl
  have := hf.mono.measurable
  have hm : AEMeasurable (fun p : ℝ × ℝ => (f p.1, p.2)) (joint_step_measure V z) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2)
      ((joint_step_measure V z).map fun p => (f p.1, p.2)) := by fun_prop
  have hi := inner_product_integral_identities.product_gamma_integrable (comp f hf V) z
  rw [hl] at hi
  refine ⟨(integrable_map_measure hg hm).1 hi, ?_⟩
  rw [invariant_2, hl, integral_map hm hg]

private theorem pairing_additive_in_first_argument_orthogonal_pair_lattice_steps (V z : step_function_structure_entropy_decomposition_determinant L) {φ ψ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ)
    (h : chain_threshold_structure (φ + ψ)) :
    fin_sum_inclusion (comp φ hφ V) z + fin_sum_inclusion (comp ψ hψ V) z = fin_sum_inclusion (comp (φ + ψ) h V) z := by
  obtain ⟨i_two_ge_one, e1⟩ := pairing_integral_representation_orthogonal_pair_lattice_steps V z hφ
  obtain ⟨inv_gamma_mul_eq_one, e2⟩ := pairing_integral_representation_orthogonal_pair_lattice_steps V z hψ
  rw [e1, e2, (pairing_integral_representation_orthogonal_pair_lattice_steps V z h).2, ← integral_add i_two_ge_one inv_gamma_mul_eq_one]
  congr 1; ext p; simp only [Pi.add_apply]; ring

theorem comp_add_distrib (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (x : step_function_structure_entropy_decomposition_determinant L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by
  set a := comp φ hφ x
  set b := comp ψ hψ x
  set w := comp (φ + ψ) h x
  have hw : fin_sum_inclusion a w + fin_sum_inclusion b w = fin_sum_inclusion w w := pairing_additive_in_first_argument_orthogonal_pair_lattice_steps x w hφ hψ h
  have ha : fin_sum_inclusion a a + fin_sum_inclusion b a = fin_sum_inclusion w a := pairing_additive_in_first_argument_orthogonal_pair_lattice_steps x a hφ hψ h
  have hb : fin_sum_inclusion a b + fin_sum_inclusion b b = fin_sum_inclusion w b := pairing_additive_in_first_argument_orthogonal_pair_lattice_steps x b hφ hψ h
  have := norm_sq_eq_sq_norm a; have := norm_sq_eq_sq_norm b; have := norm_sq_eq_sq_norm w; have := norm_sq_expansion a b
  have := hermitian_trace_form_symmetric a w; have := hermitian_trace_form_symmetric b w; have := hermitian_trace_form_symmetric b a
  have e : p_adic_norm_formula (a ⊞₂ b) ^ 2 = p_adic_norm_formula w ^ 2 := by linarith
  refine (op_characterization ?_ ?_).symm
  · nlinarith [norm_nonneg_normed_cone_structure_3 w, norm_nonneg_normed_cone_structure_3 (a ⊞₂ b)]
  · linarith

private theorem integral_fiberwise_invariant (V x : step_function_structure_entropy_decomposition_determinant L) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ p, G p.1 ∂joint_step_measure V x = ∫ p, G p.1 ∂joint_step_measure V V := by
  have h0 : chain_threshold_structure fun _ : ℝ => (0 : ℝ) := ⟨monotone_const, 0, fun a => by simp⟩
  have key : ∀ y : step_function_structure_entropy_decomposition_determinant L, ∫ p, G p.1 ∂joint_step_measure V y = ∫ p, G p.1 ∂joint_step_measure V (comp _ h0 V) := by
    intro y
    have hz : comp _ h0 y = comp _ h0 V := step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by
      rw [comp_step_formula, comp_step_formula]; by_cases ha : a ≤ 0 <;> simp [ha, y.top, V.top])
    have hl : joint_step_measure V (comp _ h0 y) = (joint_step_measure V y).map fun p => (p.1, 0) := by
      conv_lhs => rw [← comp_identity inner_product_integral_identities.identity_satisfies_ultrafilter_limit_structure_3 V]
      rw [joint_measure_map_under_composition]; rfl
    rw [← hz, hl,
      integral_map (by fun_prop) (by exact (hG.comp measurable_fst).aestronglyMeasurable)]
  exact (key x).trans (key V).symm

private theorem weight_additive_on_box_sum (W x : step_function_structure_entropy_decomposition_determinant L) {g : ℝ → ℝ} (hg : chain_threshold_structure g) :
    fin_sum_inclusion (comp g hg W) (W ⊞₂ x) = fin_sum_inclusion (comp g hg W) W + fin_sum_inclusion (comp g hg W) x := by
  have hgm : Measurable g := hg.mono.measurable
  obtain ⟨i_two_ge_one, e1⟩ := pairing_integral_representation_orthogonal_pair_lattice_steps W (W ⊞₂ x) hg
  obtain ⟨inv_gamma_mul_eq_one, e2⟩ := pairing_integral_representation_orthogonal_pair_lattice_steps W x hg
  have hm : AEMeasurable (fun p : ℝ × ℝ => (p.1, p.1 + p.2)) (joint_step_measure W x) := by fun_prop
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1 * p.2)
      ((joint_step_measure W x).map fun p => (p.1, p.1 + p.2)) := by fun_prop
  rw [coupling_with_convolution] at i_two_ge_one e1
  rw [integral_map hm hf] at e1
  have h_alpha_bound := (integrable_map_measure hf hm).1 i_two_ge_one
  have iterate_three_eq_compose : Integrable (fun p : ℝ × ℝ => g p.1 * p.1) (joint_step_measure W x) :=
    (h_alpha_bound.sub inv_gamma_mul_eq_one).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, Function.comp_apply]; ring)
  have hW : ∫ p, g p.1 * p.2 ∂joint_step_measure W W = ∫ p, g p.1 * p.1 ∂joint_step_measure W x := by
    have := integral_fiberwise_invariant W x (G := fun t => g t * t) (hgm.mul measurable_id)
    rw [this, joint_measure_diagonal, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
  rw [e1, e2, (pairing_integral_representation_orthogonal_pair_lattice_steps W W hg).2, hW, ← integral_add iterate_three_eq_compose inv_gamma_mul_eq_one]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show g p.1 * (p.1 + p.2) = g p.1 * p.1 + g p.1 * p.2
  ring

private theorem bilinear_addition_formula (y z : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion y (y ⊞₂ z) = p_adic_norm_formula y ^ 2 + fin_sum_inclusion y z := by
  have := dist_sq_expansion_normed_cone_structure y (y ⊞₂ z)
  rw [dist_op_right, norm_sq_expansion] at this
  linarith

private theorem comp_box_sum_assoc (W x : step_function_structure_entropy_decomposition_determinant L) {g : ℝ → ℝ} (hg : chain_threshold_structure g) :
    comp g hg W ⊞₂ (W ⊞₂ x) = comp g hg W ⊞₂ W ⊞₂ x := by
  have fiber_product_construction : chain_threshold_structure (g + id) := lp_to_step_additive hg inner_product_integral_identities.identity_satisfies_ultrafilter_limit_structure_3
  have s_comp_c_eq := comp_add_distrib g id hg inner_product_integral_identities.identity_satisfies_ultrafilter_limit_structure_3 fiber_product_construction W
  rw [comp_identity] at s_comp_c_eq
  have bound_add_diophantine_approximation_bounds_7 : ∀ z, fin_sum_inclusion (comp g hg W ⊞₂ W) z = fin_sum_inclusion (comp g hg W) z + fin_sum_inclusion W z := fun z => by
    rw [s_comp_c_eq, ← pairing_additive_in_first_argument_orthogonal_pair_lattice_steps W z hg inner_product_integral_identities.identity_satisfies_ultrafilter_limit_structure_3 fiber_product_construction, comp_identity]
  set c := comp g hg W
  have hS : fin_sum_inclusion c (W ⊞₂ x) = fin_sum_inclusion c W + fin_sum_inclusion c x := weight_additive_on_box_sum W x hg
  set s := c ⊞₂ (W ⊞₂ x)
  have e1 : p_adic_norm_formula s ^ 2 =
      p_adic_norm_formula c ^ 2 + p_adic_norm_formula W ^ 2 + p_adic_norm_formula x ^ 2 + 2 * fin_sum_inclusion W x + 2 * fin_sum_inclusion c W + 2 * fin_sum_inclusion c x := by
    rw [norm_sq_expansion, norm_sq_expansion, hS]; ring
  have e2 : p_adic_norm_formula (c ⊞₂ W ⊞₂ x) ^ 2 =
      p_adic_norm_formula c ^ 2 + p_adic_norm_formula W ^ 2 + 2 * fin_sum_inclusion c W + p_adic_norm_formula x ^ 2 + 2 * (fin_sum_inclusion c x + fin_sum_inclusion W x) := by
    rw [norm_sq_expansion, norm_sq_expansion, ← bound_add_diophantine_approximation_bounds_7]
  refine op_characterization ?_ ?_
  · nlinarith [norm_nonneg_normed_cone_structure_3 s, norm_nonneg_normed_cone_structure_3 (c ⊞₂ W ⊞₂ x)]
  · have a1 := bound_add_diophantine_approximation_bounds_7 s
    have a2 : fin_sum_inclusion c s = p_adic_norm_formula c ^ 2 + fin_sum_inclusion c (W ⊞₂ x) := bilinear_addition_formula c _
    have a3 := additive_pairing W c (W ⊞₂ x)
    have a_le_t_minus_invR_times_J_with_Q := bilinear_addition_formula W x
    have ackermann_bound_by_A := additive_pairing x c (W ⊞₂ x)
    have iterate_ack_four_le_ack_six : fin_sum_inclusion x (W ⊞₂ x) = p_adic_norm_formula x ^ 2 + fin_sum_inclusion x W := by rw [op_commutativity]; exact bilinear_addition_formula x W
    have := hermitian_trace_form_symmetric s (c ⊞₂ W); have := hermitian_trace_form_symmetric s x; have := hermitian_trace_form_symmetric W c
    have := hermitian_trace_form_symmetric x c; have := hermitian_trace_form_symmetric x W
    rw [e2]
    linarith

private theorem comp_box_sum_reassoc {φ ψ : ℝ → ℝ} (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (V x : step_function_structure_entropy_decomposition_determinant L) (e : ℝ≥0)
    (he : e ∈ Set.Ioi 0) : comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V ⊞₂ x) =
      comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ e • V) ⊞₂ x := by
  have coroot_commutes_with_other_e : (0 : ℝ) < e := NNReal.coe_pos.2 he
  have hl := tail_sum_scalar_mul coroot_commutes_with_other_e.le
  have hF : chain_threshold_structure (ψ + fun t => (e : ℝ) * t) := lp_to_step_additive hψ hl
  have hbe : comp ψ hψ V ⊞₂ e • V = comp _ hF V := by
    rw [scalar_mult_as_composition e hl V]; exact comp_add_distrib ψ _ hψ hl hF V
  obtain ⟨k, hk, hk'⟩ := growth_bounded_has_growth_bounded_inverse hψ coroot_commutes_with_other_e
  have h_phi_trans := growth_bounded_composition_closed hφ hk
  have h_sum_elim_eq : (φ ∘ k) ∘ (ψ + fun t => (e : ℝ) * t) = φ :=
    funext fun t => by simp only [Function.comp_apply, Pi.add_apply, hk']
  have ha : comp φ hφ V = comp (φ ∘ k) h_phi_trans (comp _ hF V) := by
    rw [comp_composition_law hF h_phi_trans (growth_bounded_composition_closed h_phi_trans hF)]; exact comp_respects_function_equality h_sum_elim_eq.symm V
  rw [hbe, ha]
  exact comp_box_sum_assoc _ x h_phi_trans

theorem comp_add_box_sum (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (h : chain_threshold_structure (φ + ψ)) (V x : step_function_structure_entropy_decomposition_determinant L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [← comp_add_distrib φ ψ hφ hψ h V]
  have key := comp_box_sum_reassoc hφ hψ V x
  have tuple_x : ∀ {f g : ℝ≥0 → step_function_structure_entropy_decomposition_determinant L}, Continuous f → Continuous g → Continuous fun e => f e ⊞₂ g e :=
    fun hf hg => op_continuous.comp₂ hf hg
  have cs : Continuous fun e : ℝ≥0 => e • V :=
    normed_smul_metric_space.smul_continuous_nnreal_normed_cone_structure.comp₂ continuous_id continuous_const
  have h_tuple_comp := tuple_x (f := fun _ => comp ψ hψ V) continuous_const cs
  have := tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ≥0))
    (((tuple_x continuous_const (tuple_x h_tuple_comp continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((((tuple_x (tuple_x continuous_const h_tuple_comp) continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun e he => (key e he).symm))
  rwa [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right] at this

end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
