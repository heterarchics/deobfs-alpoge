module
public import Proofs.quantum_group_sign_data

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open matroid_structure_entropy_decomposition_determinant_4 Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def sieve_equidistribution (M : finite_strict_complete_distance.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ (sieve_equidistribution M) where
  smul g w i := (w i).sub_map_by_endomorphism g.1
  one_smul w := funext fun i => Sub.sub_map_by_endomorphism_one (w i)
  mul_smul g g' w := funext fun i => Sub.sub_map_by_endomorphism_mul g.1 g'.1 (w i)

theorem sieve_equidistribution.smul_pointwise (g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ) (w : sieve_equidistribution M) (i : ℤ) : (g • w) i = (w i).sub_map_by_endomorphism g.1 := rfl

theorem sieve_equidistribution.sub_smul_eq_map_diag {g : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} {w : sieve_equidistribution M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => Stab.stab_mul_eq_self (h i)

namespace orthogonal_decomposition_probabilistic_independence_bounds
variable (G : orthogonal_decomposition_probabilistic_independence_bounds M)

def w₀ : sieve_equidistribution M := G.upper_tail_sup
def neg_indexed_submodule_family : sieve_equidistribution M := fun i => G.lower_tail_sup (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ where
  val := G.of_Over_pair fun i => (t : K) ^ c i
  inv := G.of_Over_pair fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.operator_multiplicative, ← G.operator_preserves_one]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.operator_multiplicative, ← G.operator_preserves_one]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem tor_coe (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.of_Over_pair fun i => (t : K) ^ c i := rfl

theorem tor_mul_multiplicative (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [tor_coe, ← operator_multiplicative, mul_zpow, Pi.mul_def]

theorem tor_add_multiplicative (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [tor_coe, ← operator_multiplicative, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem tor_fixes_w0_filtration_shift_and_stabilization_3 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  sieve_equidistribution.sub_smul_eq_map_diag fun i => by
    show Stab (G.of_Over_pair _) (G.upper_tail_sup i)
    rw [G.eq_Ici_filter]
    exact G.stab _ _

theorem tor_fixes_filtration_shift_and_stabilization_3 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.neg_indexed_submodule_family = G.neg_indexed_submodule_family :=
  sieve_equidistribution.sub_smul_eq_map_diag fun i => by
    show Stab (G.of_Over_pair _) (G.lower_tail_sup (-i))
    rw [G.eq_Iio_filter]
    exact G.stab _ _

variable {G} {n : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ}

theorem pi_conjugation_relation (h₀ : n • G.w₀ = G.neg_indexed_submodule_family) (h₁ : n • G.neg_indexed_submodule_family = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.pi_shift_via_injection (σ := fun b => -b - 1) (fun a c hac => ?_) (fun x y h => by simp only at h; omega) b
  have e₀ : (G.div_nat_map (Set.Ici c)).sub_map_by_endomorphism n.1 ≤ G.div_nat_map (Set.Iio (-c)) := by
    rw [← G.eq_Ici_filter, ← G.eq_Iio_filter]; exact (congrFun h₀ c).le
  have e₁ : (G.div_nat_map (Set.Iio (c + 1))).sub_map_by_endomorphism n.1 ≤ G.div_nat_map (Set.Ici (-c - 1)) := by
    rw [← G.eq_Ici_filter, ← G.eq_Iio_filter, show c + 1 = -(-c - 1) by ring]; exact (congrFun h₁ (-c - 1)).le
  rcases lt_or_ge a (-c) with h | h
  · exact G.le_two_sets_iff.1 e₁ a (by simp only [Set.mem_Ici, not_le]; omega) c (by simp)
  · exact G.le_two_sets_iff.1 e₀ a (by simp only [Set.mem_Iio, not_lt]; omega) c (by simp)

theorem tor_conjugation_relation (h₀ : n • G.w₀ = G.neg_indexed_submodule_family) (h₁ : n • G.neg_indexed_submodule_family = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.right_cancellation_generators fun j => ?_)
  simp only [Units.val_mul, tor_coe, mul_assoc, right_mul_pi_as_smul, mul_smul_comm, pi_conjugation_relation h₀ h₁]
  rw [← mul_assoc, right_mul_pi_as_smul, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end orthogonal_decomposition_probabilistic_independence_bounds

namespace filtered_module_structure
variable (S : filtered_module_structure M)

def psi_alpha (α : K) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ := S.u_one_sign_condition.stdBasis_x α
def psi_beta (β : K) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ := S.v_minus_one_sign_condition.stdBasis_x β

theorem psi_alpha_additive_to_multiplicative (α β : K) : S.psi_alpha (α + β) = S.psi_alpha α * S.psi_alpha β := S.u_one_sign_condition.unit_of_embedding_mul α β
theorem psi_beta_additive_to_multiplicative (α β : K) : S.psi_beta (α + β) = S.psi_beta α * S.psi_beta β := S.v_minus_one_sign_condition.unit_of_embedding_mul α β

theorem conjugation_by_tor_torus_unit_group_action_2 (α : K) (t : Kˣ) : S.psi_alpha (α * t) = (S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t)⁻¹ * S.psi_alpha α * S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.u_one_sign_condition.commutation_with_twisted_tau (fun i l => by simp [zpow_add₀ t.ne_zero]) α)

theorem conjugation_by_tor_torus_unit_group_action_3 (β : K) (t : Kˣ) : S.psi_beta (β * (t : K)⁻¹) = (S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t)⁻¹ * S.psi_beta β * S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.v_minus_one_sign_condition.commutation_with_twisted_tau (fun i l => by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem v_beta_satisfies (β : K) : S.toorthogonal_decomposition_probabilistic_independence_bounds.centralizing_condition (S.v β) := fun a b hab => by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.h_cross_term_zero β a b h, S.main_inequality_decay a b h.ne]
  · rw [S.v_minus_one_sign_condition.pi_conjugates_u, S.idem]

theorem fixes_torus_unit_group_action (α : K) : S.psi_alpha α • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family :=
  sieve_equidistribution.sub_smul_eq_map_diag fun i => by
    show (S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-i)).sub_map_by_endomorphism (S.u α) ≤ S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-i)
    rw [S.toorthogonal_decomposition_probabilistic_independence_bounds.eq_Iio_filter, S.toorthogonal_decomposition_probabilistic_independence_bounds.le_two_sets_iff]
    exact fun a ha b hb => S.update_preserves_domain α a b (by simp only [Set.mem_Iio, not_lt] at ha hb; omega)

theorem upper_unipotent_fixes_base_vector (β : K) : S.psi_beta β • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ :=
  sieve_equidistribution.sub_smul_eq_map_diag fun i => by
    show (S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i).sub_map_by_endomorphism (S.v β) ≤ S.toorthogonal_decomposition_probabilistic_independence_bounds.upper_tail_sup i
    rw [S.toorthogonal_decomposition_probabilistic_independence_bounds.eq_Ici_filter, S.toorthogonal_decomposition_probabilistic_independence_bounds.le_two_sets_iff]
    exact fun a ha b hb => S.h_cross_term_zero β a b (by simp only [Set.mem_Ici, not_le] at ha hb; omega)

theorem upper_unipotent_maps_base_to_other {s : K} (hs : s ≠ 0) : S.psi_alpha s • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.psi_beta s⁻¹ • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
  have hu := S.conjugation_by_tor_torus_unit_group_action_2 1 (Units.mk0 s hs)
  have boolean_component_weight := S.conjugation_by_tor_torus_unit_group_action_3 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu boolean_component_weight
  simp only [hu, boolean_component_weight, mul_smul, orthogonal_decomposition_probabilistic_independence_bounds.tor_fixes_w0_filtration_shift_and_stabilization_3, orthogonal_decomposition_probabilistic_independence_bounds.tor_fixes_filtration_shift_and_stabilization_3]
  rw [show S.psi_alpha 1 • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.psi_beta 1 • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family from funext S.join]

theorem psi_beta_maps_to_w0 {s : K} (hs : s ≠ 0) : S.psi_beta s • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.psi_alpha s⁻¹ • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ := by
  rw [S.upper_unipotent_maps_base_to_other (inv_ne_zero hs), inv_inv]

theorem upper_unipotent_additive (α β : K) (w : sieve_equidistribution M) : S.psi_alpha α • S.psi_alpha β • w = S.psi_alpha (α + β) • w := by
  rw [← mul_smul, ← S.psi_alpha_additive_to_multiplicative]

theorem lower_unipotent_additive (α β : K) (w : sieve_equidistribution M) : S.psi_beta α • S.psi_beta β • w = S.psi_beta (α + β) • w := by
  rw [← mul_smul, ← S.psi_beta_additive_to_multiplicative]

theorem upper_unipotent_zero_is_identity (w : sieve_equidistribution M) : S.psi_alpha 0 • w = w := by
  rw [show S.psi_alpha 0 = 1 from S.u_one_sign_condition.unit_zero_equals_one, one_smul]

theorem lower_unipotent_zero_is_identity (w : sieve_equidistribution M) : S.psi_beta 0 • w = w := by
  rw [show S.psi_beta 0 = 1 from S.v_minus_one_sign_condition.unit_zero_equals_one, one_smul]

theorem torus_conjugation_formula (t : K) (w : sieve_equidistribution M) : weyl_element S.psi_alpha S.psi_beta t • w = S.psi_alpha t • S.psi_beta (-t⁻¹) • S.psi_alpha t • w := by
  rw [weyl_element, mul_smul, mul_smul]

theorem w_maps_w0_to_w1 {t : K} (ht : t ≠ 0) : weyl_element S.psi_alpha S.psi_beta t • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
  rw [S.torus_conjugation_formula, S.upper_unipotent_maps_base_to_other ht, S.lower_unipotent_additive, neg_add_cancel, S.lower_unipotent_zero_is_identity, S.fixes_torus_unit_group_action]

theorem w_maps_w1_to_w0 {t : K} (ht : t ≠ 0) : weyl_element S.psi_alpha S.psi_beta t • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ := by
  rw [S.torus_conjugation_formula, S.fixes_torus_unit_group_action, S.psi_beta_maps_to_w0 (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.upper_unipotent_additive, add_neg_cancel, S.upper_unipotent_zero_is_identity]

theorem w_conjugates_upper_unipotent {t : K} (ht : t ≠ 0) (a : K) :
    weyl_element S.psi_alpha S.psi_beta t • S.psi_alpha a • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.psi_beta (-a / t ^ 2) • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.upper_unipotent_zero_is_identity, S.w_maps_w0_to_w1 ht, neg_zero, zero_div, S.lower_unipotent_zero_is_identity]
  rw [S.torus_conjugation_formula, S.upper_unipotent_additive]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.upper_unipotent_zero_is_identity, S.upper_unipotent_fixes_base_vector, S.upper_unipotent_maps_base_to_other ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.upper_unipotent_maps_base_to_other h, S.lower_unipotent_additive, hc, S.psi_beta_maps_to_w0 (by simp [*]), S.upper_unipotent_additive, hx,
    S.upper_unipotent_maps_base_to_other (by simp [*]), inv_inv]

theorem w_torus_formula (t : Kˣ) :
    weyl_element S.psi_alpha S.psi_beta t * (weyl_element S.psi_alpha S.psi_beta 1)⁻¹ = S.toorthogonal_decomposition_probabilistic_independence_bounds.tor (fun i => -2 * i - 1) t := by
  have hu := S.conjugation_by_tor_torus_unit_group_action_2 1 t
  have boolean_component_weight := S.conjugation_by_tor_torus_unit_group_action_3 (-1) t
  simp only [one_mul, neg_one_mul] at hu boolean_component_weight
  have hs := orthogonal_decomposition_probabilistic_independence_bounds.tor_conjugation_relation (S.w_maps_w0_to_w1 one_ne_zero) (S.w_maps_w1_to_w0 one_ne_zero) id t
  calc _ = (S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t)⁻¹ * (weyl_element S.psi_alpha S.psi_beta 1 * S.toorthogonal_decomposition_probabilistic_independence_bounds.tor id t) * (weyl_element S.psi_alpha S.psi_beta 1)⁻¹ := by
        simp only [weyl_element, inv_one, hu, boolean_component_weight]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← orthogonal_decomposition_probabilistic_independence_bounds.tor_add_multiplicative]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

theorem conjugated_upper_unipotent_stabilizes_w0 {n : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ} (h₀ : n • S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀ = S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family) (h₁ : n • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family = S.toorthogonal_decomposition_probabilistic_independence_bounds.w₀)
    (a : K) : S.toorthogonal_decomposition_probabilistic_independence_bounds.centralizing_condition (n * S.psi_alpha a * n⁻¹).1 := fun i j hij => by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [orthogonal_decomposition_probabilistic_independence_bounds.pi_conjugation_relation h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := orthogonal_decomposition_probabilistic_independence_bounds.pi_conjugation_relation (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.psi_alpha a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.update_preserves_domain a _ _ (by omega), mul_zero, zero_mul, S.main_inequality_decay i j h.ne]
  · rw [e, S.u_one_sign_condition.pi_conjugates_u, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

theorem w_anticommutates_upper_unipotent {t : K} (ht : t ≠ 0) (a : K) :
    weyl_element S.psi_alpha S.psi_beta t * S.psi_alpha a = S.psi_beta (-a / t ^ 2) * weyl_element S.psi_alpha S.psi_beta t := by
  have h₀ := S.w_maps_w0_to_w1 ht
  have fix : ((S.psi_beta (-a / t ^ 2))⁻¹ * (weyl_element S.psi_alpha S.psi_beta t * S.psi_alpha a * (weyl_element S.psi_alpha S.psi_beta t)⁻¹)) • S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family =
      S.toorthogonal_decomposition_probabilistic_independence_bounds.neg_indexed_submodule_family := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.w_conjugates_upper_unipotent ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| orthogonal_decomposition_probabilistic_independence_bounds.centralizing_condition.stab_eq_one ((S.v_beta_satisfies (-(-a / t ^ 2))).mul (S.conjugated_upper_unipotent_stabilizes_w0 h₀ (S.w_maps_w1_to_w0 ht) a))
    fun k => ?_
  have e := congrFun fix (-k)
  change (S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-(-k))).sub_map_by_endomorphism _ = S.toorthogonal_decomposition_probabilistic_independence_bounds.lower_tail_sup (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

theorem w_anticommutates_lower_unipotent {t : K} (ht : t ≠ 0) (b : K) :
    weyl_element S.psi_alpha S.psi_beta t * S.psi_beta b = S.psi_alpha (-(t ^ 2 * b)) * weyl_element S.psi_alpha S.psi_beta t := by
  have hn : weyl_element S.psi_alpha S.psi_beta (-t) = (weyl_element S.psi_alpha S.psi_beta t)⁻¹ := by
    simp only [weyl_element, psi_alpha, psi_beta, inv_neg, neg_neg, S.u_one_sign_condition.h_neg_alpha_inverse, S.v_minus_one_sign_condition.h_neg_alpha_inverse]
    group
  have h := S.w_anticommutates_upper_unipotent (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

theorem tov_nonempty : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebraˣ, (∀ α, ρ (special_linear_group_lower_triangular α) = S.psi_alpha α) ∧
    (∀ β, ρ (upper_unipotent_probabilistic_independence_bounds β) = S.psi_beta β) ∧ ∀ t : Kˣ, ρ (diag_embed_units t) = S.toorthogonal_decomposition_probabilistic_independence_bounds.tor (fun i => -2 * i - 1) t := by
  have e := fun x (hx : x ≠ 0) => S.w_torus_formula (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := exists_homomorphism_extending_u_v S.psi_alpha S.psi_beta S.psi_alpha_additive_to_multiplicative S.psi_beta_additive_to_multiplicative (fun t ht a => S.w_anticommutates_upper_unipotent ht a)
    (fun t ht b => S.w_anticommutates_lower_unipotent ht b) fun s hs t ht => by
      rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← orthogonal_decomposition_probabilistic_independence_bounds.tor_mul_multiplicative]
      congr 1; ext; simp
  refine ⟨ρ, hl, hu, fun t => ?_⟩
  rw [← S.w_torus_formula t, ← _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.w_torus_formula t, map_mul, map_inv]
  simp only [weyl_element, map_mul, hl, hu]
end filtered_module_structure
end entropy_decomposition_determinant.probabilistic_independence_bounds
