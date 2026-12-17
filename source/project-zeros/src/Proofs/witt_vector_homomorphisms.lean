module

public import Proofs.det_congruence_specialization
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.normed_cone_structure
public import Proofs.conditional_lift_independence
public import Proofs.modular_form_convolution
public import Proofs.convex_cone_partial_sums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def witte_vector_constant_coeff (v : witt_vector_finsupp p) : ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p := v.mapRange WittVector.constantCoeff (map_zero _)

private def zmod_to_witt_cast_hom (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)

private def witt_frobenius_linear_map (g : transfer_structure_congruence p m) : (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p] (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :=
  Finsupp.linearCombination (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) fun l => (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_cast_hom p m) (map_zero _)

private theorem zmod_cast_eq_val (x : ZMod (p ^ (m + 1))) : zmod_to_witt_cast_hom p m x = (x.val : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by
  rw [zmod_to_witt_cast_hom, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem witt_linear_map_compat (g : transfer_structure_congruence p m) (a : finsupp_zmod_p_pow p m) :
    witt_frobenius_linear_map g (a.mapRange (zmod_to_witt_cast_hom p m) (map_zero _)) = (g.1 a).mapRange (zmod_to_witt_cast_hom p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.mapRange_add (map_add _), map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add _)]
  | single l c =>
    rw [Finsupp.mapRange_single, witt_frobenius_linear_map, Finsupp.linearCombination_single]
    have : (Finsupp.single l c : finsupp_zmod_p_pow p m) = c • single_finsupp_probabilistic_independence_bounds l := by simp
    rw [this, map_smul]
    ext k
    simp [map_mul]

private theorem witt_linear_map_inverse (g : transfer_structure_congruence p m) (x : ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : witt_frobenius_linear_map g⁻¹ (witt_frobenius_linear_map g x) = x := by
  have : (witt_frobenius_linear_map g⁻¹).comp (witt_frobenius_linear_map g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l c => ?_
    have e : witt_frobenius_linear_map g (Finsupp.single l c) = c • (g.1 (single_finsupp_probabilistic_independence_bounds l)).mapRange (zmod_to_witt_cast_hom p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, LinearMap.id_apply, e, map_smul, witt_linear_map_compat]
    have : (g⁻¹).1 (g.1 (single_finsupp_probabilistic_independence_bounds l)) = single_finsupp_probabilistic_independence_bounds l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    rw [this]
    ext k
    simp [Finsupp.single_apply]
  exact congrArg (fun f : (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) →ₗ[algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p] (ℕ →₀ algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) => f x) this

private theorem ghost_map_commutes_with_reduce (g : transfer_structure_congruence p m) (v : witt_vector_finsupp p) : witte_vector_constant_coeff (witt_vector_group_action g v) = witt_frobenius_linear_map g (witte_vector_constant_coeff v) := by
  unfold witte_vector_constant_coeff
  rw [witt_frobenius_linear_map, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intros; simp),
    witt_vector_group_action]
  ext k
  simp only [Finsupp.mapRange_apply, Finsupp.sum_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, finsupp_zmod_to_witt_vector_map, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, map_mul, map_natCast, zmod_cast_eq_val]

private theorem witt_vector_nonzero_iff_coeff_nonzero (v : witt_vector_finsupp p) : v.witt_vector_is_unit_coeff ↔ witte_vector_constant_coeff v ≠ 0 := by
  constructor
  · rintro ⟨l, hl⟩ h
    have := (hl.map (WittVector.constantCoeff : witt_vector_over_Zp p →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).ne_zero
    exact this (by simpa [witte_vector_constant_coeff] using DFunLike.congr_fun h l)
  · intro h
    obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 h
    exact ⟨l, WittVector.isUnit_of_coeff_zero_ne_zero _ (by simpa [witte_vector_constant_coeff] using hl)⟩

private theorem reduce_preserves_property (g : transfer_structure_congruence p m) {v : witt_vector_finsupp p} (boolean_component_weight : v.witt_vector_is_unit_coeff) : (witt_vector_group_action g v).witt_vector_is_unit_coeff := by
  rw [witt_vector_nonzero_iff_coeff_nonzero] at boolean_component_weight ⊢
  intro h
  rw [ghost_map_commutes_with_reduce] at h
  exact boolean_component_weight (by rw [← witt_linear_map_inverse g (witte_vector_constant_coeff v), h, map_zero])

private theorem index_ne_zero_2 {A : Type} [Fintype A] (k : A) : decode_node A k ≠ 0 := Nat.succ_ne_zero _

private theorem finfun_eval_at_index {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) (k : A) : witt_vector_finsupp_sum r (decode_node A k) = r k := by
  classical
  simp [witt_vector_finsupp_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, (decode_node A).injective.eq_iff]

private theorem finfun_eval_outside_range {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) {l : ℕ} (hl : ∀ k, decode_node A k ≠ l) :
    witt_vector_finsupp_sum r l = 0 := by
  classical
  simp [witt_vector_finsupp_sum, Finsupp.finsetSum_apply, hl]

private theorem matrix_row_finsum_property {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_linear_independent w) (α : σ) :
    (witt_vector_finsupp_sum (w α)).witt_vector_is_unit_coeff := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (hw.ne_zero α)
  exact ⟨decode_node A k, by rw [finfun_eval_at_index]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hk⟩

private theorem zmod_val_congruence_witt_vector_fundamentals (n : ℤ) :
    (p : witt_vector_over_Zp p) ^ (m + 1) ∣ (((n : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) - (n : witt_vector_over_Zp p) := by
  have e : (((n : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_over_Zp p) = (((n : ZMod (p ^ (m + 1))).val : ℤ) : witt_vector_over_Zp p) := by
    norm_cast
  refine ⟨-((n / ((p ^ (m + 1) : ℕ) : ℤ) : ℤ) : witt_vector_over_Zp p), ?_⟩
  rw [e, ZMod.val_intCast, Int.emod_def]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem linear_combination_eval_at_index {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (β : A) :
    (∑ γ, c γ • (single_finsupp_probabilistic_independence_bounds (decode_node A γ) : finsupp_zmod_p_pow p m)) (decode_node A β) = c β := by
  classical
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (decode_node A).injective.eq_iff]

omit [Fact p.Prime] in
private theorem linear_combination_eval_outside_range {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) {l : ℕ} (hl : ∀ β, decode_node A β ≠ l) :
    (∑ γ, c γ • (single_finsupp_probabilistic_independence_bounds (decode_node A γ) : finsupp_zmod_p_pow p m)) l = 0 := by
  classical
  simp [Finsupp.finsetSum_apply, hl]

private theorem group_action_on_finfun_expansion (g : transfer_structure_congruence p m) {A : Type} [Fintype A] (r : A → witt_vector_over_Zp p) :
    witt_vector_group_action g (witt_vector_finsupp_sum r) = ∑ k, r k • finsupp_zmod_to_witt_vector_map (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k))) := by
  rw [witt_vector_group_action, witt_vector_finsupp_sum, ← Finsupp.sum_finsetSum_index (h := fun l x => x • finsupp_zmod_to_witt_vector_map (g.1 (single_finsupp_probabilistic_independence_bounds l))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index (zero_smul _ _)

section sum_elimination_family_construction
variable {A A' σ : Type} [Fintype A] [Fintype A'] (g : transfer_structure_congruence p m) (L : Matrix A A' ℤ)
  (hg : ∀ k, g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (single_finsupp_probabilistic_independence_bounds (decode_node A' β) : finsupp_zmod_p_pow p m))
include hg

private theorem group_action_finfun_vanishes_outside_range (r : A → witt_vector_over_Zp p) {l : ℕ} (hl : ∀ β, decode_node A' β ≠ l) : witt_vector_group_action g (witt_vector_finsupp_sum r) l = 0 := by
  rw [group_action_on_finfun_expansion, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finsupp.smul_apply, finsupp_zmod_to_witt_vector_map, Finsupp.mapRange_apply, hg, linear_combination_eval_outside_range _ hl]
  simp

private theorem matrix_group_action_coefficient_bound (w : Matrix σ A (witt_vector_over_Zp p)) (α : σ) :
    (witt_vector_group_action g (witt_vector_finsupp_sum (w α))).SubmoduleRelation (m + 1) (witt_vector_finsupp_sum ((w * L.map (Int.cast : ℤ → witt_vector_over_Zp p)) α)) := by
  intro l
  by_cases hl : ∃ β, decode_node A' β = l
  · obtain ⟨β, rfl⟩ := hl
    rw [finfun_eval_at_index, Matrix.mul_apply, group_action_on_finfun_expansion, Finsupp.finsetSum_apply, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul, finsupp_zmod_to_witt_vector_map, Finsupp.mapRange_apply, hg, linear_combination_eval_at_index, Matrix.map_apply, ← mul_sub]
    exact Dvd.dvd.mul_left (zmod_val_congruence_witt_vector_fundamentals _) _
  · simp only [not_exists] at hl
    rw [group_action_finfun_vanishes_outside_range g L hg _ hl, finfun_eval_outside_range _ hl, sub_zero]
    exact dvd_zero _
end sum_elimination_family_construction

theorem det_matrix_product_rule_holds : det_matrix_product_rule := by
  intro spec move names p _ _ W _ D S U lam m hU hI ok R A A' σ _ _ _ _ _ Z L w a one_point_weighted_sum_probabilistic_independence_bounds h_intro_11 hw
  obtain ⟨g, g_at_base, transformed_cubic, hg⟩ := names p m Z L one_point_weighted_sum_probabilistic_independence_bounds h_intro_11
  have image : ∀ k, loc_action (equivariant_homomorphism_construction m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds (decode_node A k)))) =
      fun ω => ∑ β, (L k β : ZMod (p ^ (m + 1))) * Z β ω := by
    intro k
    rw [hg k, teichmuller_rep_eval, probabilistic_independence_bounds.conditional_lift_independence.binary_form_sum]
    funext ω
    simp only [loc_action, Function.comp_apply, probabilistic_independence_bounds.integral_step_def]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← spec p m Z one_point_weighted_sum_probabilistic_independence_bounds β]
    rfl
  unfold build_multilinear_map_from_structure
  rw [probabilistic_independence_bounds.smul_finite_sum, probabilistic_independence_bounds.smul_finite_sum]
  refine congrArg _ (funext fun α => ?_)
  rw [probabilistic_independence_bounds.smul_finite_sum, probabilistic_independence_bounds.smul_finite_sum]
  refine congrArg _ (funext fun j => ?_)
  rw [smul_comm _ (a (α, j)), smul_comm _ (a (α, j))]
  congr 1
  have cons_le_sum_pairs : witt_vector_finsupp_sum (w α) 0 = 0 := finfun_eval_outside_range _ index_ne_zero_2
  have hvU := matrix_row_finsum_property hw α
  have hj : (j : ℕ) + 1 ≤ m + 1 := by omega
  have compat : ∀ l, witt_vector_finsupp_sum (w α) l ≠ 0 →
      loc_action (equivariant_homomorphism_construction m fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω)
                 (teichmuller_rep_eval (Function.Embedding.refl ℕ) (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) =
        loc_action (equivariant_homomorphism_construction m Z) (teichmuller_rep_eval (Function.Embedding.refl ℕ) (g.1 (single_finsupp_probabilistic_independence_bounds l))) := by
    intro l hl
    obtain ⟨k, rfl⟩ : ∃ k, decode_node A k = l := by
      by_contra hn
      exact hl (finfun_eval_outside_range _ fun k hk => hn ⟨k, hk⟩)
    rw [spec p m _ h_intro_11 k, image k]
  rw [move p W D S U lam m hU hI ok R (equivariant_homomorphism_construction m Z) _ g (witt_vector_finsupp_sum (w α)) _ cons_le_sum_pairs hvU hj g_at_base transformed_cubic compat,
    R.Λ.congr _ _ _ (group_action_finfun_vanishes_outside_range g L hg _ index_ne_zero_2) (finfun_eval_outside_range _ index_ne_zero_2)
      (reduce_preserves_property g hvU) hj (matrix_group_action_coefficient_bound g L hg w α)]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
