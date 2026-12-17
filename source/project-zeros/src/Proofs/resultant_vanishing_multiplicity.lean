module
public import Proofs.weighted_local_contributions

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {k : Type} [Field k]

namespace one_point_vanishing_resultant

private def one_point_coefficient_map (d : ℕ) (v : OnePoint k) (j : ℕ) : k[X] × k[X] →ₗ[k] k :=
  v.elim (lcoeff k (d - j) ∘ₗ LinearMap.fst k k[X] k[X])
    fun a => lcoeff k j ∘ₗ taylor a ∘ₗ (LinearMap.snd k k[X] k[X] - a • LinearMap.fst k k[X] k[X])

private theorem one_point_map_at_infinity (d j : ℕ) (F G : k[X]) : one_point_coefficient_map d OnePoint.infty j (F, G) = F.coeff (d - j) := rfl

private theorem one_point_map_at_finite_point (d j : ℕ) (a : k) (F G : k[X]) :
    one_point_coefficient_map d (a : OnePoint k) j (F, G) = (taylor a (G - C a * F)).coeff j := by
  simp [one_point_coefficient_map, smul_eq_C_mul]

private theorem pair_sum_bound (N : Finset (OnePoint k)) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) :
    ∃ F G : k[X], ¬(F = 0 ∧ G = 0) ∧ F.natDegree ≤ d ∧ G.natDegree ≤ d ∧
      ∀ v ∈ N, ∀ j < e v, one_point_coefficient_map d v j (F, G) = 0 := by
  classical
  have : FiniteDimensional k (degreeLT k (d + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv k (d + 1)).symm
  let Φ : (degreeLT k (d + 1) × degreeLT k (d + 1)) →ₗ[k] ((Σ v : N, Fin (e v)) → k) :=
    LinearMap.pi fun p => one_point_coefficient_map d p.1.1 p.2 ∘ₗ
      ((degreeLT k (d + 1)).subtype.prodMap (degreeLT k (d + 1)).subtype)
  have hW : Module.finrank k (degreeLT k (d + 1)) = d + 1 := by
    rw [(degreeLTEquiv k (d + 1)).finrank_eq, Module.finrank_fin_fun]
  have hdim : Module.finrank k ((Σ v : N, Fin (e v)) → k) <
      Module.finrank k (degreeLT k (d + 1) × degreeLT k (d + 1)) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Module.finrank_prod, hW]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort N e, hsum]
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (Φ.ker_ne_bot_of_finrank_lt hdim)
  have total_coeff_degree : ∀ y : degreeLT k (d + 1), (y : k[X]).natDegree ≤ d := fun y =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_degreeLT.1 y.2) (by exact_mod_cast hi))
  refine ⟨x.1, x.2, ?_, total_coeff_degree _, total_coeff_degree _, ?_⟩
  · rintro ⟨h1, h2⟩
    exact hx0 (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · intro v boolean_component_weight j hj
    have := congrFun (LinearMap.mem_ker.1 hx) ⟨⟨v, boolean_component_weight⟩, ⟨j, hj⟩⟩
    simpa [Φ] using this

private theorem main_lemma_large {F G h f g : k[X]} {d e : ℕ} {v : OnePoint k} (hh : h ≠ 0) (hF : F = h * f)
    (hG : G = h * g) (h_exists_f_2 : F.natDegree ≤ d) (hL : h.natDegree + max_nat_degree f g ≤ d)
    (hc : ∀ j < e, one_point_coefficient_map d v j (F, G) = 0) (boolean_component_weight : linear_combination_at_point v f g ≠ 0) :
    e - boundary_weight_probabilistic_independence_bounds v (d - max_nat_degree f g) h ≤ boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) := by
  induction v with
  | infty =>
    simp only [linear_combination_at_point, boundary_weight_probabilistic_independence_bounds, OnePoint.elim_infty] at boolean_component_weight ⊢
    have hF0 : F ≠ 0 := by rw [hF]; exact mul_ne_zero hh boolean_component_weight
    have nat_degree_bound : F.natDegree = h.natDegree + f.natDegree := by rw [hF, natDegree_mul hh boolean_component_weight]
    have h_diff_det_2 : f.natDegree ≤ max_nat_degree f g := le_max_left _ _
    have hlead : ¬ (d < F.natDegree + e) := by
      intro hlt
      have := hc (d - F.natDegree) (by omega)
      rw [one_point_map_at_infinity, Nat.sub_sub_self h_exists_f_2] at this
      exact hF0 (leadingCoeff_eq_zero.1 this)
    omega
  | coe a =>
    simp only [linear_combination_at_point, boundary_weight_probabilistic_independence_bounds, OnePoint.elim_some] at boolean_component_weight ⊢
    have H_product_rule : G - C a * F = h * (g - C a * f) := by rw [hF, hG]; ring
    have kernel_nonzero_2 : h * (g - C a * f) ≠ 0 := mul_ne_zero hh boolean_component_weight
    have hle : e ≤ rootMultiplicity a (G - C a * F) := by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      refine le_natTrailingDegree ?_ fun j hj => ?_
      · rw [Ne, taylor_eq_zero, H_product_rule]; exact kernel_nonzero_2
      · have := hc j hj
        rwa [one_point_map_at_finite_point] at this
    rw [H_product_rule, rootMultiplicity_mul kernel_nonzero_2] at hle
    omega

private theorem sum_root_multiplicity_le_degree_frobenius_polynomial_weights (S : Finset k) (h : k[X]) :
    ∑ a ∈ S, rootMultiplicity a h ≤ h.natDegree := by
  classical
  calc ∑ a ∈ S, rootMultiplicity a h = ∑ a ∈ S, h.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ S ∪ h.roots.toFinset, h.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ h.roots.toFinset, h.roots.count a := by
        symm
        refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
        exact Multiset.count_eq_zero.2 fun hm => ha (Multiset.mem_toFinset.2 hm)
    _ = Multiset.card h.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h

private theorem sum_le_degree (N : Finset (OnePoint k)) {h : k[X]} {D : ℕ} (hD : h.natDegree ≤ D) :
    ∑ v ∈ N, boundary_weight_probabilistic_independence_bounds v D h ≤ D := by
  classical
  have hsplit : ∀ v : OnePoint k, boundary_weight_probabilistic_independence_bounds v D h ≤
      (if v = OnePoint.infty then D - h.natDegree else 0) + v.elim 0 (fun a => rootMultiplicity a h) := by
    intro v
    induction v with
    | infty => simp [boundary_weight_probabilistic_independence_bounds]
    | coe a => simp [boundary_weight_probabilistic_independence_bounds]
  have hinj : Set.InjOn ((↑) : k → OnePoint k) (((↑) : k → OnePoint k) ⁻¹' ↑N) :=
    fun _ _ _ _ hab => OnePoint.coe_injective hab
  have h1 : ∑ v ∈ N, v.elim 0 (fun a => rootMultiplicity a h) ≤ h.natDegree := by
    rw [← Finset.sum_preimage ((↑) : k → OnePoint k) N hinj
      (fun v : OnePoint k => v.elim 0 (fun a => rootMultiplicity a h)) ?_]
    · simpa using sum_root_multiplicity_le_degree_frobenius_polynomial_weights (N.preimage ((↑) : k → OnePoint k) hinj) h
    · intro v _ boolean_component_weight
      induction v with
      | infty => rfl
      | coe a => exact absurd ⟨a, rfl⟩ boolean_component_weight
  have h2 : ∑ v ∈ N, (if v = OnePoint.infty then D - h.natDegree else 0) ≤ D - h.natDegree := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> omega
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ N) => hsplit v
  rw [Finset.sum_add_distrib] at h3
  omega

private theorem val_decomposition_gl2_transform_polynomials {f g : k[X]} {v : OnePoint k} (hfg : IsCoprime f g) (boolean_component_weight : linear_combination_at_point v f g ≠ 0)
    (hpos : 0 < boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g)) : reduce_modulo_place f g v = v := by
  induction v with
  | infty =>
    simp only [linear_combination_at_point, boundary_weight_probabilistic_independence_bounds, reduce_modulo_place, OnePoint.elim_infty] at boolean_component_weight hpos ⊢
    have hc : f.coeff (max_nat_degree f g) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [slope_to_one_point, if_pos hc]
  | coe a =>
    simp only [linear_combination_at_point, boundary_weight_probabilistic_independence_bounds, reduce_modulo_place, OnePoint.elim_some] at boolean_component_weight hpos ⊢
    have bounded_integral_power_and_root : (g - C a * f).IsRoot a := (rootMultiplicity_pos boolean_component_weight).1 hpos
    have hga : g.eval a = a * f.eval a := by
      have := bounded_integral_power_and_root.eq_zero
      simp only [eval_sub, eval_mul, eval_C] at this
      exact sub_eq_zero.1 this
    have bilinear_form_add_left_pointwise_product_bilinear_shift : f.eval a ≠ 0 := by
      intro h0
      have h1 : X - C a ∣ f := dvd_iff_isRoot.2 h0
      have h2 : X - C a ∣ g := dvd_iff_isRoot.2 (by rw [IsRoot, hga, h0, mul_zero])
      exact not_isUnit_X_sub_C a (hfg.isUnit_of_dvd' h1 h2)
    rw [slope_to_one_point, if_neg bilinear_form_add_left_pointwise_product_bilinear_shift, hga, mul_div_cancel_right₀ _ bilinear_form_add_left_pointwise_product_bilinear_shift]

private theorem nonzero_for_coprime {f g : k[X]} (hfg : IsCoprime f g) (hL : 1 ≤ max_nat_degree f g) (v : OnePoint k) :
    linear_combination_at_point v f g ≠ 0 := by
  induction v with
  | infty =>
    simp only [linear_combination_at_point, OnePoint.elim_infty]
    rintro rfl
    have hg : g.natDegree = 0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hfg)
    simp [max_nat_degree, hg] at hL
  | coe a =>
    simp only [linear_combination_at_point, OnePoint.elim_some]
    intro h0
    have hg : g = C a * f := sub_eq_zero.1 h0
    rw [hg] at hfg hL
    have hf : f.natDegree = 0 :=
      natDegree_eq_zero_of_isUnit (hfg.isUnit_of_dvd' dvd_rfl (dvd_mul_left f (C a)))
    have hCf : (C a * f).natDegree ≤ f.natDegree := natDegree_C_mul_le a f
    unfold max_nat_degree at hL
    omega

private theorem coprime_vanishing_point_unique {f g : k[X]} (hfg : IsCoprime f g) {v w : OnePoint k}
    (boolean_component_weight : linear_combination_at_point v f g = 0) (hw : linear_combination_at_point w f g = 0) : v = w := by
  have hnz : ¬(f = 0 ∧ g = 0) := by
    rintro ⟨rfl, rfl⟩
    exact not_isCoprime_zero_zero hfg
  induction v with
  | infty =>
    induction w with
    | infty => rfl
    | coe b =>
      simp only [linear_combination_at_point, OnePoint.elim_infty, OnePoint.elim_some] at boolean_component_weight hw
      rw [boolean_component_weight, mul_zero, sub_zero] at hw
      exact absurd ⟨boolean_component_weight, hw⟩ hnz
  | coe a =>
    induction w with
    | infty =>
      simp only [linear_combination_at_point, OnePoint.elim_infty, OnePoint.elim_some] at boolean_component_weight hw
      rw [hw, mul_zero, sub_zero] at boolean_component_weight
      exact absurd ⟨hw, boolean_component_weight⟩ hnz
    | coe b =>
      simp only [linear_combination_at_point, OnePoint.elim_some] at boolean_component_weight hw
      by_contra hab
      have hab' : a - b ≠ 0 := sub_ne_zero.2 fun h => hab (by rw [h])
      have h1 : C (a - b) * f = 0 := by rw [C_sub]; linear_combination hw - boolean_component_weight
      have hf : f = 0 := (mul_eq_zero.1 h1).resolve_left (by rwa [C_eq_zero])
      rw [hf, mul_zero, sub_zero] at boolean_component_weight
      exact hnz ⟨hf, boolean_component_weight⟩

private theorem zero_resultant_multiplicity_vanishes {f g : k[X]} (hL : max_nat_degree f g = 0) (v : OnePoint k) :
    boundary_weight_probabilistic_independence_bounds v 0 (linear_combination_at_point v f g) = 0 := by
  induction v with
  | infty => simp [boundary_weight_probabilistic_independence_bounds, linear_combination_at_point]
  | coe a =>
    simp only [boundary_weight_probabilistic_independence_bounds, linear_combination_at_point, OnePoint.elim_some]
    have hf : f.natDegree = 0 := by unfold max_nat_degree at hL; omega
    have hg : g.natDegree = 0 := by unfold max_nat_degree at hL; omega
    rw [eq_C_of_natDegree_eq_zero hf, eq_C_of_natDegree_eq_zero hg, ← C_mul, ← C_sub]
    exact rootMultiplicity_C _ _

end one_point_vanishing_resultant

theorem exists_coprime_reduction (N : Finset (OnePoint k)) (hN : N.card = 3) (e : OnePoint k → ℕ) (d : ℕ)
    (hsum : ∑ v ∈ N, e v = 2 * d + 1) (h_lift_preserves_pair : ∀ v ∈ N, ∀ w ∈ N, v ≠ w → d < e v + e w) :
    ∃ f g : k[X], IsCoprime f g ∧ 1 ≤ max_nat_degree f g ∧ max_nat_degree f g ≤ d ∧ ∃ c : OnePoint k → ℕ,
      ∑ v ∈ N, c v ≤ d - max_nat_degree f g ∧ ∀ v ∈ N, linear_combination_at_point v f g ≠ 0 ∧
        (c v < e v → reduce_modulo_place f g v = v ∧ e v - c v ≤ boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g)) := by
  classical
  obtain ⟨F, G, hFG, h_exists_f_2, h_log_height_bound_8, hc⟩ := one_point_vanishing_resultant.pair_sum_bound N e d hsum
  have hgcd : gcd F G ≠ 0 := fun h0 => hFG ((gcd_eq_zero_iff F G).1 h0)
  obtain ⟨h, f, g, hh, hF, hG, hfg⟩ :
      ∃ h f g : k[X], h ≠ 0 ∧ F = h * f ∧ G = h * g ∧ IsCoprime f g :=
    ⟨gcd F G, F / gcd F G, G / gcd F G, hgcd,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_left F G)).symm,
      (EuclideanDomain.mul_div_cancel' hgcd (gcd_dvd_right F G)).symm,
      isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd⟩
  have total_coeff_degree : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → p ≠ 0 →
      h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_divides_2 hp
    rw [hP, natDegree_mul hh hp] at h_divides_2
    exact h_divides_2
  have h_div_case : h.natDegree ≤ d := by
    by_cases rational_in_zmultiples_implies_zero : f = 0
    · have hg0 : g ≠ 0 := fun hg0 => hFG ⟨by rw [hF, rational_in_zmultiples_implies_zero, mul_zero], by rw [hG, hg0, mul_zero]⟩
      have := total_coeff_degree hG h_log_height_bound_8 hg0
      omega
    · have := total_coeff_degree hF h_exists_f_2 rational_in_zmultiples_implies_zero
      omega
  have h_deriv_degree_le : ∀ {P p : k[X]}, P = h * p → P.natDegree ≤ d → h.natDegree + p.natDegree ≤ d := by
    intro P p hP h_divides_2
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]
      omega
    · exact total_coeff_degree hP h_divides_2 hp
  have tower_degree_lower_bound : h.natDegree + max_nat_degree f g ≤ d := by
    have := h_deriv_degree_le hF h_exists_f_2
    have := h_deriv_degree_le hG h_log_height_bound_8
    unfold max_nat_degree
    omega
  have extended_node_to_base : ∀ v ∈ N, linear_combination_at_point v f g ≠ 0 →
      e v - boundary_weight_probabilistic_independence_bounds v (d - max_nat_degree f g) h ≤ boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) :=
    fun v boolean_component_weight kernel_nonzero_2 => one_point_vanishing_resultant.main_lemma_large hh hF hG h_exists_f_2 tower_degree_lower_bound (hc v boolean_component_weight) kernel_nonzero_2
  have height_sum_bound_6 : ∑ v ∈ N, boundary_weight_probabilistic_independence_bounds v (d - max_nat_degree f g) h ≤ d - max_nat_degree f g :=
    one_point_vanishing_resultant.sum_le_degree N (by omega)
  have complexification_tensor_lift : 1 ≤ max_nat_degree f g := by
    by_contra l_pos
    have l_pos : max_nat_degree f g = 0 := by omega
    have one_point_weighted_sum_probabilistic_independence_bounds : (N.filter fun v => linear_combination_at_point v f g = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun v boolean_component_weight w hw =>
        one_point_vanishing_resultant.coprime_vanishing_point_unique hfg (Finset.mem_filter.1 boolean_component_weight).2 (Finset.mem_filter.1 hw).2
    have hcard := Finset.card_filter_add_card_filter_not (s := N)
      (fun v => linear_combination_at_point v f g = 0)
    obtain ⟨v, boolean_component_weight, w, hw, hvw⟩ := Finset.one_lt_card.1
      (show 1 < (N.filter fun v => ¬linear_combination_at_point v f g = 0).card by omega)
    rw [Finset.mem_filter] at boolean_component_weight hw
    have homogeneous_form_eval_diophantine_approximation_main_2 := extended_node_to_base v boolean_component_weight.1 boolean_component_weight.2
    have e_x_times_x_minus_one := extended_node_to_base w hw.1 hw.2
    rw [l_pos, one_point_vanishing_resultant.zero_resultant_multiplicity_vanishes l_pos] at homogeneous_form_eval_diophantine_approximation_main_2 e_x_times_x_minus_one
    have hsub : ({v, w} : Finset (OnePoint k)) ⊆ N :=
      Finset.insert_subset boolean_component_weight.1 (Finset.singleton_subset_iff.2 hw.1)
    have hvw' := Finset.sum_le_sum_of_subset (f := fun u => boundary_weight_probabilistic_independence_bounds u (d - 0) h) hsub
    beta_reduce at hvw'
    rw [Finset.sum_pair hvw] at hvw'
    rw [l_pos] at height_sum_bound_6
    have := h_lift_preserves_pair v boolean_component_weight.1 w hw.1 hvw
    omega
  refine ⟨f, g, hfg, complexification_tensor_lift, by omega, fun v => boundary_weight_probabilistic_independence_bounds v (d - max_nat_degree f g) h, height_sum_bound_6, fun v boolean_component_weight => ?_⟩
  have kernel_nonzero_2 := one_point_vanishing_resultant.nonzero_for_coprime hfg complexification_tensor_lift v
  refine ⟨kernel_nonzero_2, fun hlt => ?_⟩
  have hlt' : boundary_weight_probabilistic_independence_bounds v (d - max_nat_degree f g) h < e v := hlt
  have hle := extended_node_to_base v boolean_component_weight kernel_nonzero_2
  exact ⟨one_point_vanishing_resultant.val_decomposition_gl2_transform_polynomials hfg kernel_nonzero_2 (by omega), hle⟩

end spectral_character_approximation.coprime_polynomial_existence
