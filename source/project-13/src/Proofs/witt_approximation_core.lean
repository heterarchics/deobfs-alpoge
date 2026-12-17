import Proofs.witt_vector_approximation_5
import Proofs.witt_vector_divisibility
import Proofs.witt_vector_matrix_action

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_vector_map_commute : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    tree_lift_data.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (witt_vector_pair_construction p K m θ e) =
      valuation_weight_filtration.base_tag_true (companion_matrix_2x2 θ)
        ![tree_lift_data.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 1 ^ e *
            tree_lift_data.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 2,
          tree_lift_data.map (φ : computable_with_exp_bound K (const_fin_fun 3 (m + 1)) →+* S) (teichm_ller_lift p (const_fin_fun 3 (m + 1)) K) 0]

def weight_bound_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : computable_with_exp_bound K (const_fin_fun 2 (m + 1))),
    valuation_weight_filtration.bounded_pole_structure (fun v => companion_matrix_2x2 (θ v)) m μ₁ μ₂ T (rename (fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : grid_index_type (const_fin_fun 2 (m + 1))) (a : grid_index_type (const_fin_fun 3 (m + 1))),
      a ∈ (ev K _ (witt_vector_pair_construction p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * matrix_witt_frobenius_action.wt p I ≤ a (canonical_index_one_zero m)

def weight_ratio_property : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : grid_index_type (const_fin_fun 2 (m + 1))),
    degree_2 p 1 a = (Finsupp.weight (valuation_weight_filtration.weight_value p) (a.mapDomain fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1) :
             ℝ) / (p : ℝ) ^ m

def inductive_step_witt_approximation_core : Prop := ∀ q c m l : ℕ, matrix_witt_vector_existence 2 q c m l → polynomial_nonvanishing_property_witt_approximation_core q (c + 2) m l

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def differential_shift_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (I : grid_index_type (const_fin_fun 2 (m + 1))),
    P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ r l T s → 2 * (m + 1) * degree_2 p 1 I ≤ T →
        D p K I P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ r l T (s + 1)

def ghost_component_weight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ)
      (l T s : ℝ)
    (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))), P ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ submodule_intersection_construction_height_bound_framework_4 p K m θ r l T s ∧
        P₁ ∈ weight_eq_submodule p _ K 1 γ

def real_quadratic_bound : Prop :=
  ∀ q s m l κ : ℕ, polynomial_nonvanishing_property_witt_approximation_core q s m l → homogeneous_poly_annihilation m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    existence_homogeneous_polynomial q (s + 1) l m κ

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

theorem main_result_witt_approximation_core (hA : inductive_step_witt_approximation_core) (hC : real_quadratic_bound)
    (h_intro_31 : ∀ q l : ℕ, matrix_witt_vector_existence 2 q (composite_expr_plus_2linear q) (power_of_4_minus_one q l) l)
    (h_e_three : ∀ m N : ℕ, 2 * m + 3 ≤ N → homogeneous_poly_annihilation m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    uniform_existence_property q (shifted_composite_expr q) (power_of_4_minus_one q) (exponent_bound_formula_witt_approximation_core q) := fun l =>
  hC q (composite_expr_plus_2linear q + 2) (power_of_4_minus_one q l) l (exponent_bound_formula_witt_approximation_core q l)
      (hA q (composite_expr_plus_2linear q) (power_of_4_minus_one q l) l (h_intro_31 q l))
    (h_e_three _ _ (by nlinarith [Nat.zero_le ((power_of_4_minus_one q l + 1) ^ 2 * (l + composite_expr_plus_2linear q))]))

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_vector_map_commute

theorem witt_vector_map_commutes_with_alg_hom {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : Type} {S : Type} [CommRing S]
    [Algebra K S]
    (φ : MvPolynomial σ K →ₐ[K] S) (θ : WittVector p K) :
    WittVector.map (φ : MvPolynomial σ K →+* S) (WittVector.map (C : K →+* MvPolynomial σ K) θ) =
      WittVector.map (algebraMap K S) θ := by
  ext n
  simp only [WittVector.map_coeff, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

end witt_vector_map_commute

theorem witt_vector_map_lemma_instance : witt_vector_map_commute := by
  intro p _ K _ m S _ _ φ θ e
  funext i
  fin_cases i
  · simp [witt_vector_pair_construction, companion_matrix_2x2, valuation_weight_filtration.base_tag_true, valuation_weight_filtration.card_le_pow_self, Matrix.mulVec, dotProduct, tree_lift_data.map,
        Fin.sum_univ_two]
  · simp [witt_vector_pair_construction, companion_matrix_2x2, valuation_weight_filtration.base_tag_true, valuation_weight_filtration.card_le_pow_self, Matrix.mulVec, dotProduct, tree_lift_data.map,
        Fin.sum_univ_two,
      witt_vector_map_commute.witt_vector_map_commutes_with_alg_hom]
    ring

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace weight_bound_condition

theorem matrix_theta_inverse {A : Type} [CommRing A] (θ : A) :
    companion_matrix_2x2 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion_matrix_2x2]

end weight_bound_condition

theorem from_hF (hF : witt_vector_map_commute) : weight_bound_condition := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (matrix_witt_frobenius_action.sieve_parameter_conditions K m) :=
    Infinite.of_injective _ (algebraMap K (matrix_witt_frobenius_action.sieve_parameter_conditions K m)).injective
  refine matrix_witt_frobenius_action.x_pow_divides_alg_hom_bound ?_ ha
  have kernel_nonzero : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1))) ≠ canonical_index_one_zero m :=
    fun l hl h => hl (congrArg (fun w : tree_node_tree_pullback_submodule (const_fin_fun 3 (m + 1)) => w.1.1) h)
  rw [ev_map_commute, hF p K m _ (matrix_witt_frobenius_action.alg_hom_to_frac_poly K m) (θ v) e]
  refine matrix_witt_frobenius_action.divisibility_of_D_operator hP v (weight_bound_condition.matrix_theta_inverse (θ v)) he ?_ ?_ ?_ I
  · rw [matrix_witt_frobenius_action.map_coeff_zero_eq_phi]; exact matrix_witt_frobenius_action.alg_hom_x_is_polynomial_x
  · rw [matrix_witt_frobenius_action.map_coeff_zero_eq_phi]; exact matrix_witt_frobenius_action.alg_hom_other_x_eval_nonzero (kernel_nonzero 2 (by decide))
  · rw [matrix_witt_frobenius_action.map_coeff_zero_eq_phi]; exact matrix_witt_frobenius_action.alg_hom_other_x_eval_nonzero (kernel_nonzero 0 (by decide))

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem auxiliary_condition_instance : weight_ratio_property := by
  intro p _ m a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [degree_2, monomial_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [valuation_weight_filtration.weight_value, smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow,
      pow_succ]
  field_simp

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem derive_hypothesis_A (hL : weight_bound_condition) (hD : weight_ratio_property) : inductive_step_witt_approximation_core := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => companion_matrix_2x2 (θ v))
  obtain ⟨Q, rfl⟩ := matrix_witt_frobenius_action.renaming_preserves hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [submodule_intersection_construction_height_bound_framework_4, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨mem_closed_sublevel_iff.2 fun a ha => ?_, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  · have hinj : Function.Injective fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact
                             Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (positive_definite_lattice_reduction_holds.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg valuation_subring_integral_2 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [matrix_witt_frobenius_action.unit_formula, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace differential_shift_bound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem derivative_shifts_exponential_bound {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    (h : P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e g) (I : grid_index_type (const_fin_fun 2 (m + 1))) :
    D p K I P ∈ evaluation_submodule_height_bound_framework_4 p K m θ e (g - (e + m + 1) * degree_2 p 1 I) := by
  simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, hasse_derivative_product_formula, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have total_coeff_degree : degree_2 p 1 L = degree_2 p 1 J + degree_2 p 1 I := by
    have h_const_apply : level_weight p L = level_weight p J + level_weight p I := by simpa using hL
    simp only [weight_one_eval_formula, h_const_apply, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [support_growth_submodule, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [total_coeff_degree]; ring

end differential_shift_bound

open differential_shift_bound in
theorem derivative_bound_lemma_instance : differential_shift_bound := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ degree_2 p 1 I := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [submodule_intersection_construction_height_bound_framework_4, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, boolean_component_weight⟩ := hP
  refine ⟨?_, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  · have h := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 I hd
    rw [mem_closed_sublevel_iff] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := derivative_shifts_exponential_bound (boolean_component_weight v e he positive_definite_lattice_reduction_holds) I
    simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have left_kernel_of_one_minus_eps := h J
    rw [support_growth_submodule, mem_restrictSupport_iff] at left_kernel_of_one_minus_eps ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ left_kernel_of_one_minus_eps ha)
    have coroot_commutes_with_other_e : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * degree_2 p 1 I ≤ 2 * (m + 1) * e * degree_2 p 1 I :=
        mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * degree_2 p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace real_quadratic_bound

theorem real_linear_quadratic_bound {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end real_quadratic_bound

theorem opaque_composition_statement : ∀ (_ : differential_shift_bound) (_ : ghost_component_weight), real_quadratic_bound := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_log_deriv_mem : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_closed_sublevel_iff.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_valuation_set_iff_val_eq.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, h_remaining⟩ := hκ p hp K P₁ γ h0 hγ h_log_deriv_mem
  refine ⟨h, δ, height_bound_with_discriminant_height_and_lattice_definitions, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (filtration_membership_span_decomposition hγ (algebra_map_homogeneous_degree_bound (fun _ => Nat.succ_pos m) hh) h_remaining)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_mem_ideal_3 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact real_quadratic_bound.real_linear_quadratic_bound hIc)
  simpa using h_mem_ideal_3

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

end

section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

def nat_succ_pow_bound : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ offset_q_plus_four q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((offset_q_plus_four q + 1) * 2) ≤
      2 ^ linear_expr_3q_plus_16 q

end bounded_height_framework.height_bound_framework.witt_approximation_core

end

section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

namespace nat_succ_pow_bound

theorem succ_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end nat_succ_pow_bound

theorem holds_witt_approximation_core_3 : nat_succ_pow_bound := by
  intro q
  have h := nat_succ_pow_bound.succ_le_two_pow q
  unfold offset_q_plus_four linear_expr_3q_plus_16
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end bounded_height_framework.height_bound_framework.witt_approximation_core

end
