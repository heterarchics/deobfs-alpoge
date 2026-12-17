module

public import Proofs.quantum_group_graded_data

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_2 Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def sieve_equidistribution (M : finite_strict_complete_distance.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ (sieve_equidistribution M) where
  smul g w i := (w i).map_algEndo g.1
  one_smul w := funext fun i => Sub.map_algEndo_one (w i)
  mul_smul g g' w := funext fun i => Sub.map_algEndo_mul g.1 g'.1 (w i)

theorem sieve_equidistribution.smul_eval_eq_mul (g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ) (w : sieve_equidistribution M) (i : ℤ) : (g • w) i = (w i).map_algEndo g.1 := rfl

theorem sieve_equidistribution.submodule_smul_eq_map {g : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} {w : sieve_equidistribution M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => (h i).stab_mul_eq_self

namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M)

def w₀ : sieve_equidistribution M := G.upper_tail_sup
def neg_indexed_submodule_family : sieve_equidistribution M := fun i => G.B_lt_C (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ where
  val := G.fin_succ_is_type_fn fun i => (t : K) ^ c i
  inv := G.fin_succ_is_type_fn fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.lift_multiplicative_filtration_shift_and_stabilization, ← G.lift_one_x]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.lift_multiplicative_filtration_shift_and_stabilization, ← G.lift_one_x]
    congr 1
    funext i
    simp [zpow_ne_zero]

theorem tor_coe (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.fin_succ_is_type_fn fun i => (t : K) ^ c i := rfl

theorem tor_multiplicative_in_scalar (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_coe, tor_coe, tor_coe, ← G.lift_multiplicative_filtration_shift_and_stabilization]
  congr 1
  funext i
  simp [mul_zpow]

theorem tor_additive_in_exponent (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, tor_coe, tor_coe, tor_coe, ← G.lift_multiplicative_filtration_shift_and_stabilization]
  congr 1
  funext i
  simp [zpow_add₀]

theorem tor_fixes_w0_filtration_shift_and_stabilization_2 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ := sieve_equidistribution.submodule_smul_eq_map fun _ => G.stab_of _ _

theorem tor_fixes_filtration_shift_and_stabilization_2 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.neg_indexed_submodule_family = G.neg_indexed_submodule_family := sieve_equidistribution.submodule_smul_eq_map fun _ => G.stab_of _ _

variable {G} {n : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ}

theorem pi_commute_relation (h₀ : n • G.w₀ = G.neg_indexed_submodule_family) (h₁ : n • G.neg_indexed_submodule_family = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.shift_pi_relation (σ := fun b => -b - 1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.le_stab_sup_two_sets_iff (s := Set.Iio (-(-b - 1))) (t := Set.Ici (-b - 1))).1
      (congrFun h₁ (-b - 1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.le_stab_sup_two_sets_iff (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega

theorem tor_commute_relation (h₀ : n • G.w₀ = G.neg_indexed_submodule_family) (h₁ : n • G.neg_indexed_submodule_family = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.right_cancellation_2 fun b => ?_)
  simp only [Units.val_mul, tor_coe, mul_assoc, G.lift_right_action, mul_smul_comm, pi_commute_relation h₀ h₁]
  rw [← mul_assoc, G.lift_right_action, smul_mul_assoc]
  simp
end orthogonal_decomposition_probabilistic_independence_bounds

namespace graded_ring_structure_probabilistic_independence_bounds
variable (S : graded_ring_structure_probabilistic_independence_bounds M)

def psi_alpha (α : K) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ := S.positive_sign_instance.mem_and_inv_mem_implies_reduction_nonzero α
def second_projection_is_family (β : K) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ := S.negative_sign_instance.mem_and_inv_mem_implies_reduction_nonzero β

theorem psi_alpha_additive_to_multiplicative (α β : K) : S.psi_alpha (α + β) = S.psi_alpha α * S.psi_alpha β := S.positive_sign_instance.unit_of_embedding_mul α β
theorem psi_beta_additive_to_multiplicative (α β : K) : S.second_projection_is_family (α + β) = S.second_projection_is_family α * S.second_projection_is_family β := S.negative_sign_instance.unit_of_embedding_mul α β

theorem psi_alpha_torus_conjugation (α : K) (t : Kˣ) : S.psi_alpha (α * t) = (S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t)⁻¹ * S.psi_alpha α * S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.positive_sign_instance.commute_twist (fun i l => by simp [zpow_add₀]) α)

theorem psi_beta_torus_conjugation (β : K) (t : Kˣ) : S.second_projection_is_family (β * (t : K)⁻¹) = (S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t)⁻¹ * S.second_projection_is_family β * S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.negative_sign_instance.commute_twist (fun i l => by simp [zpow_add₀]) β)

theorem v_beta_in (β : K) : S.toorthogonal_decomposition_probabilistic_independence_bounds.is_orthonormal_triangular (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.negative_sign_instance.const_map_witt_vector_valuation_filtration_2, S.idem]
  · rw [S.h_cross_term_zero β a b hlt, S.greedy_orthogonal_outside a b hlt.ne]

theorem psi_alpha_fixes_neg_indexed_submodule (α : K) : S.psi_alpha α • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family :=
  sieve_equidistribution.submodule_smul_eq_map fun _ => S.toorthogonal_decomposition_probabilistic_independence_bounds.le_iff_pi_product_zero.2 fun a ha b hb => S.update_preserves_domain α a b (hb.trans_le ha)

theorem shifted_sum_fixes_base_element (β : K) : S.second_projection_is_family β • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ := sieve_equidistribution.submodule_smul_eq_map (S.v_beta_in β).stab_u

theorem psi_alpha_maps_w0_to {s : K} (hs : s ≠ 0) : S.psi_alpha s • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.second_projection_is_family s⁻¹ • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
  have join : S.psi_alpha 1 • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.second_projection_is_family 1 • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := funext S.join
  have hu := S.psi_alpha_torus_conjugation 1 (Units.mk0 s hs)
  have ratio_le_sum_cross := S.psi_beta_torus_conjugation 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu ratio_le_sum_cross
  rw [hu, ratio_le_sum_cross, mul_smul, mul_smul, mul_smul, mul_smul, orthogonal_decomposition_probabilistic_independence_bounds.tor_fixes_w0_filtration_shift_and_stabilization_2, orthogonal_decomposition_probabilistic_independence_bounds.tor_fixes_filtration_shift_and_stabilization_2, join]

theorem psi_beta_maps_to_w0 {s : K} (hs : s ≠ 0) : S.second_projection_is_family s • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.psi_alpha s⁻¹ • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ := by
  rw [S.psi_alpha_maps_w0_to (inv_ne_zero hs), inv_inv]

theorem psi_alpha_additive_action (α β : K) (w : sieve_equidistribution M) : S.psi_alpha α • S.psi_alpha β • w = S.psi_alpha (α + β) • w := by rw [psi_alpha_additive_to_multiplicative, mul_smul]

theorem additive_action_add (α β : K) (w : sieve_equidistribution M) : S.second_projection_is_family α • S.second_projection_is_family β • w = S.second_projection_is_family (α + β) • w := by rw [psi_beta_additive_to_multiplicative, mul_smul]

theorem torus_action_zero_smul (w : sieve_equidistribution M) : S.psi_alpha 0 • w = w := by rw [psi_alpha, S.positive_sign_instance.unit_zero_equals_one, one_smul]

theorem additive_action_zero_smul (w : sieve_equidistribution M) : S.second_projection_is_family 0 • w = w := by rw [second_projection_is_family, S.negative_sign_instance.unit_zero_equals_one, one_smul]

theorem torus_conjugation_formula (t : K) (w : sieve_equidistribution M) : weyl_element S.psi_alpha S.second_projection_is_family t • w = S.psi_alpha t • S.second_projection_is_family (-t⁻¹) • S.psi_alpha t • w := by
  rw [weyl_element, mul_smul, mul_smul]

theorem torus_swaps_w0_to_w1 {t : K} (ht : t ≠ 0) : weyl_element S.psi_alpha S.second_projection_is_family t • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
  rw [torus_conjugation_formula, S.psi_alpha_maps_w0_to ht, additive_action_add, neg_add_cancel, additive_action_zero_smul, psi_alpha_fixes_neg_indexed_submodule]

theorem torus_swaps_w1_to_w0 {t : K} (ht : t ≠ 0) : weyl_element S.psi_alpha S.second_projection_is_family t • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ := by
  rw [torus_conjugation_formula, psi_alpha_fixes_neg_indexed_submodule, S.psi_beta_maps_to_w0 (neg_ne_zero.2 (inv_ne_zero ht)), psi_alpha_additive_action, inv_neg, inv_inv,
    add_neg_cancel, torus_action_zero_smul]

theorem torus_conjugation_on_unipotent_w0 {t : K} (ht : t ≠ 0) (a : K) :
    weyl_element S.psi_alpha S.second_projection_is_family t • S.psi_alpha a • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.second_projection_is_family (-a / t ^ 2) • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [torus_action_zero_smul, S.torus_swaps_w0_to_w1 ht, neg_zero, zero_div, additive_action_zero_smul]
  rw [torus_conjugation_formula, psi_alpha_additive_action]
  rcases eq_or_ne (t + a) 0 with h₀ | h₀
  · rw [h₀, torus_action_zero_smul, shifted_sum_fixes_base_element, S.psi_alpha_maps_w0_to ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
    rw [S.psi_alpha_maps_w0_to h₀, additive_action_add, e, S.psi_beta_maps_to_w0 (by           simp [*]), psi_alpha_additive_action, S.psi_beta_maps_to_w0 (by simp [*])]
    congr 2
    field_simp
    ring

theorem torus_ratio_formula (t : Kˣ) :
    weyl_element S.psi_alpha S.second_projection_is_family t * (weyl_element S.psi_alpha S.second_projection_is_family 1)⁻¹ = S.toorthogonal_decomposition_probabilistic_independence_bounds.tor (fun i => -2 * i - 1) t := by
  have conj : weyl_element S.psi_alpha S.second_projection_is_family t = (S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t)⁻¹ * weyl_element S.psi_alpha S.second_projection_is_family 1 * S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t := by
    have hu := S.psi_alpha_torus_conjugation 1 t
    have ratio_le_sum_cross := S.psi_beta_torus_conjugation (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at ratio_le_sum_cross
    rw [weyl_element, weyl_element, hu, ratio_le_sum_cross, inv_one]
    group
  rw [conj, mul_assoc _ (weyl_element _ _ _), orthogonal_decomposition_probabilistic_independence_bounds.tor_commute_relation (S.torus_swaps_w0_to_w1 one_ne_zero) (S.torus_swaps_w1_to_w0 one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← orthogonal_decomposition_probabilistic_independence_bounds.tor_additive_in_exponent]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring

theorem normalizer_preserves_property {n : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ} (h₀ : n • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family) (h₁ : n • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀)
    (a : K) : S.toorthogonal_decomposition_probabilistic_independence_bounds.is_orthonormal_triangular (n * S.psi_alpha a * n⁻¹).1 := by
  have conj : ∀ i, S.π i = n.1 * S.π (-i - 1) * (n⁻¹).1 := fun i => by
    rw [orthogonal_decomposition_probabilistic_independence_bounds.pi_commute_relation h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have main_existence_theorem_homogeneous_approximation_4 : S.π (-i - 1) * S.u a * S.π (-j - 1) = S.π (-i - 1) * S.π (-j - 1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.positive_sign_instance.const_map_witt_vector_valuation_filtration_2, S.idem]
    · rw [S.update_preserves_domain a _ _ (by omega), S.greedy_orthogonal_outside _ _ (by omega)]
  calc S.π i * (n * S.psi_alpha a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i * S.π j := by
        rw [main_existence_theorem_homogeneous_approximation_4, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]

theorem torus_additive_anticommutation_a {t : K} (ht : t ≠ 0) (a : K) :
    weyl_element S.psi_alpha S.second_projection_is_family t * S.psi_alpha a = S.second_projection_is_family (-a / t ^ 2) * weyl_element S.psi_alpha S.second_projection_is_family t := by
  set n := weyl_element S.psi_alpha S.second_projection_is_family t
  have h₀ : n • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := S.torus_swaps_w0_to_w1 ht
  have fix : ((S.second_projection_is_family (-a / t ^ 2))⁻¹ * (n * S.psi_alpha a * n⁻¹)) • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.torus_conjugation_on_unipotent_w0 ht, inv_smul_smul]
  have one : (S.second_projection_is_family (-a / t ^ 2))⁻¹ * (n * S.psi_alpha a * n⁻¹) = 1 := by
    refine Units.ext (orthogonal_decomposition_probabilistic_independence_bounds.is_orthonormal_triangular.c_eq_one_mod_n ((S.v_beta_in _).mul (S.normalizer_preserves_property h₀ (S.torus_swaps_w1_to_w0 ht) a)) fun i => ?_)
    simpa only [Stab, sieve_equidistribution.smul_eval_eq_mul, orthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]

theorem torus_additive_anticommutation_b {t : K} (ht : t ≠ 0) (b : K) :
    weyl_element S.psi_alpha S.second_projection_is_family t * S.second_projection_is_family b = S.psi_alpha (-(t ^ 2 * b)) * weyl_element S.psi_alpha S.second_projection_is_family t := by
  have inv : weyl_element S.psi_alpha S.second_projection_is_family (-t) = (weyl_element S.psi_alpha S.second_projection_is_family t)⁻¹ := by
    simp only [weyl_element, psi_alpha, second_projection_is_family, inv_neg, quantum_group_data.valuation_of_negation_is_inverse]
    group
  have h := S.torus_additive_anticommutation_a (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [inv, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]

theorem Lp_has_measurable_rep : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebraˣ, (∀ α, ρ (special_linear_group_lower_triangular α) = S.psi_alpha α) ∧
    (∀ β, ρ (upper_unipotent_probabilistic_independence_bounds β) = S.second_projection_is_family β) ∧ ∀ t : Kˣ, ρ (diagonal_unit t) = S.toorthogonal_decomposition_probabilistic_independence_bounds.tor (fun i => -2 * i - 1) t := by
  obtain ⟨ρ, hu, ratio_le_sum_cross⟩ := sl2_rep_extension_exists S.psi_alpha S.second_projection_is_family S.psi_alpha_additive_to_multiplicative S.psi_beta_additive_to_multiplicative (fun _ => S.torus_additive_anticommutation_a) (fun _ => S.torus_additive_anticommutation_b)
    fun s hs t ht => by
      have h := S.toorthogonal_decomposition_probabilistic_independence_bounds.tor_multiplicative_in_scalar (fun i => -2 * i - 1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.torus_ratio_formula, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, ratio_le_sum_cross, fun t => ?_⟩
  rw [← S.torus_ratio_formula, ← probabilistic_independence_bounds.torus_ratio_formula]
  simp only [weyl_element, map_mul, map_inv, hu, ratio_le_sum_cross]
end graded_ring_structure_probabilistic_independence_bounds
end entropy_decomposition_determinant.probabilistic_independence_bounds
