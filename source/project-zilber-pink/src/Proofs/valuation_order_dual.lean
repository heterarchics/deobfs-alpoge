module

public import Proofs.integral_approximation
public import Proofs.flow_val_entropy_growth
import Proofs.tensor_coupling_relation

@[expose] public section


open Finset

namespace entropy_decomposition_determinant.OrderDual

open cone_color_count (Cone indexed_function mk_indexed_function subadditive_monotone_functional multiplicative_submultiplicative card_function_is_cone)

theorem cone_step_inequality_existence {M : Type*} [Mul M] [One M] {c : M → ℝ} {C : Set (M → ℝ)}
    (hC : Cone c C) (S T : M) {l : ℝ}
    (hl : 0 ≤ l) (p : ℕ → M → ℝ) (hp : ∀ m, p m ∈ C) (h1 : ∀ m, 1 ≤ p (m + 1) 1)
    (step : ∀ m W, l * p (m + 1) (T * W) ≤ p m (S * W)) :
    ∃ f ∈ C, f 1 = 1 ∧ ∀ W, l * f (T * W) ≤ f (S * W) := by
  obtain ⟨f, hf, f1, hR⟩ := hC.ultralimit (Set.range fun W => (l, T * W, 1, S * W))
    (fun r => r.1 * p 0 r.2.1) fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      have hpos : ∀ m U, 0 ≤ p m U := fun m U => (hC.extract_witness_from_existential_bounded_field_degree_framework _ (hp m) U).1
      have hf1 : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
        have := sum_le_sum fun i (_ : i ∈ range N) => h1 i
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
        rw [Finset.sum_apply, sum_range_succ']
        linarith [hpos 0 1]
      rw [div_lt_iff₀ hε] at hN
      have epsilon_minus_one_mem : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by nlinarith
      refine ⟨_, hC.height_sum_le_bounded_arithmetic_instances_3 p hp _, by nlinarith, ?_⟩
      rintro _ ⟨W, rfl⟩
      have hs := sum_le_sum fun m (_ : m ∈ range (N + 1)) => step m W
      rw [← mul_sum, sum_range_succ] at hs
      simp only [Finset.sum_apply, sum_range_succ' _ N] at *
      nlinarith [mul_le_mul_of_nonneg_left epsilon_minus_one_mem (mul_nonneg hl (hpos 0 (T * W))),
        mul_nonneg hl (hpos (N + 1) (T * W))]
  exact ⟨f, hf, f1, fun W => by simpa using hR _ ⟨W, rfl⟩⟩

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {O : growth_class_entropy_decomposition_determinant_3}

noncomputable def ν (O : growth_class_entropy_decomposition_determinant_3) (B : (∀ v, Y v) → ℚ) (U : indexed_function ℚ V) : ℝ :=
  (sInf {J : ℕ | sign_type_approximation_property O U.f (proj_second_component (of_finset_x (A := Fin J) univ) B)} : ℕ)

variable [Inhabited V] {B : (∀ v, Y v) → ℚ}

omit [Inhabited V] in
theorem nu_upper_from_bound {U : indexed_function ℚ V} {J : ℕ} (h : sign_type_approximation_property O U.f (proj_second_component (of_finset_x (A := Fin J) univ) B)) :
    ν O B U ≤ J :=
  Nat.cast_le.mpr (Nat.sInf_le h)

theorem nu_is_finite (hB : Integral B) (h0 : B ≠ 0) (U : indexed_function ℚ V) :
    ∃ J : ℕ, ν O B U = J ∧ sign_type_approximation_property O U.f (proj_second_component (of_finset_x (A := Fin J) univ) B) :=
  ⟨_, rfl, Nat.sInf_mem (s := {J : ℕ | sign_type_approximation_property O U.f (proj_second_component (of_finset_x (A := Fin J) univ) B)})
    ⟨_, sign_type_approximation_property.existence_from_fintype_bound ((basis_element_integral _).proj_second_component hB) (main_implication_framework.auxiliary_structure_for_height_bound.card U.f h0)⟩⟩

theorem order_dual_integral_bound (hB : Integral B) (h0 : B ≠ 0) : subadditive_monotone_functional (ν O B) where
  mono S T h := by
    obtain ⟨J, left_kernel_of_one_minus_eps, h'⟩ := nu_is_finite (O := O) hB h0 T
    rw [left_kernel_of_one_minus_eps]
    exact nu_upper_from_bound (sign_type_approximation_property.dominates_add_le ((basis_element_integral _).proj_second_component hB) h h')
  add X _ F G := by
    obtain ⟨J, left_kernel_of_one_minus_eps, h⟩ := nu_is_finite (O := O) hB h0 (mk_indexed_function F)
    obtain ⟨J', hJ', h'⟩ := nu_is_finite (O := O) hB h0 (mk_indexed_function G)
    have := nu_upper_from_bound (U := mk_indexed_function (F + G)) (exists_sum_bound hB h0 h h')
    push_cast at this
    linarith
  zero X _ := le_antisymm
    (by simpa using nu_upper_from_bound (U := mk_indexed_function 0) (J := 0)
          (sign_type_approximation_property.existence_from_fintype_bound ((basis_element_integral _).proj_second_component hB) (zero_dominates _).lift_zmod_equidistribution_approximation))
    (by unfold ν; positivity)

theorem order_dual_composition_transitivity {X' : V → Type} [∀ v, Fintype (X' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, X' v) → ℚ} {U : (∀ v, Z v) → ℚ} (hB : Integral B) (h : sign_type_approximation_property O S T)
    (h' : sign_type_approximation_property O (proj_second_component T U) B) : sign_type_approximation_property O (proj_second_component S U) B := by
  obtain ⟨q, hq, tail_in_u⟩ := exists_positive_scalar_integral U
  have hU := approximation_data_structure_inner_product_convergence.smul (q : ℚ)⁻¹ ((q : ℚ) • U)
  rw [inv_smul_smul₀ (Nat.cast_pos.mpr hq).ne'] at hU
  exact sign_type_approximation_property.dominates_add_le hB ((approximation_data_structure_inner_product_convergence.identity_2 S).proj_second_component hU)
    ((h.proj_second_component _ tail_in_u).trans hB (sign_type_approximation_property.dominates_add_le hB ((approximation_data_structure_inner_product_convergence.identity_2 T).proj_second_component (approximation_data_structure_inner_product_convergence.smul _ U)) h'))

def order_dual_pair_set (O : growth_class_entropy_decomposition_determinant_3) (V : Type) [Fintype V] [DecidableEq V] :
    Set (ℝ × indexed_function ℚ V × ℝ × indexed_function ℚ V) :=
  {r | ∃ S T : indexed_function ℚ V, sign_type_approximation_property O S.f T.f ∧ r = (1, S, 1, T)}

theorem order_dual_valuation_inequality (hB : Integral B) (h0 : B ≠ 0) :
    ∀ r ∈ order_dual_pair_set O V, ∀ U, r.1 * ν O B (r.2.1 * U) ≤ r.2.2.1 * ν O B (r.2.2.2 * U) := by
  rintro _ ⟨S, T, h, rfl⟩ U
  obtain ⟨J, left_kernel_of_one_minus_eps, h'⟩ := nu_is_finite (O := O) hB h0 (T * U)
  rw [one_mul, one_mul, left_kernel_of_one_minus_eps]
  exact nu_upper_from_bound (U := S * U) (order_dual_composition_transitivity ((basis_element_integral _).proj_second_component hB) h h')

theorem order_dual_iterated_valuation_bound {A A' : Type} [Fintype A] [Fintype A'] (S : (V → A) → ℚ) {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (m : ℕ) (W : indexed_function ℚ V) :
    ν O (nat_poly_bound_growth_bound_predicates (m + 1) T) (mk_indexed_function (nat_poly_bound_growth_bound_predicates (m + 1) S) * (mk_indexed_function T * W)) ≤
      ν O (nat_poly_bound_growth_bound_predicates m T) (mk_indexed_function (nat_poly_bound_growth_bound_predicates m S) * (mk_indexed_function S * W)) := by
  obtain ⟨J, left_kernel_of_one_minus_eps, h⟩ := nu_is_finite (O := O) (hT.nat_poly_bound_growth_bound_predicates m) (tensor_power_nonzero h0 m) (mk_indexed_function (nat_poly_bound_growth_bound_predicates m S) * (mk_indexed_function S * W))
  rw [left_kernel_of_one_minus_eps]
  refine nu_upper_from_bound (sign_type_approximation_property.dominates_add_le ((basis_element_integral _).proj_second_component (hT.nat_poly_bound_growth_bound_predicates _))
    (approximation_data_structure_inner_product_convergence.sub' (S := proj_second_component (nat_poly_bound_growth_bound_predicates (m + 1) S) (proj_second_component T W.f)) (T := proj_second_component (proj_second_component (nat_poly_bound_growth_bound_predicates m S) (proj_second_component S W.f)) T)
      (fun v x => ((Fin.tail x.1, x.1 0, x.2.2), x.2.1)) fun x => ?_)
    (sign_type_approximation_property.relation_via_integral_equivalence_reverse ((basis_element_integral _).proj_second_component (hT.nat_poly_bound_growth_bound_predicates _)) (h.proj_second_component T hT)
      (approximation_data_structure_inner_product_convergence.sub' (fun v x => (x.1.1, Fin.cons x.2 x.1.2)) fun x => ?_)))
  · simp only [proj_second_component, nat_poly_bound_growth_bound_predicates, Fin.prod_univ_succ, Fin.tail]
    ring
  · dsimp [proj_second_component, nat_poly_bound_growth_bound_predicates]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem order_dual_separating_function {A A' : Type} [Fintype A] [Fintype A'] {S : (V → A) → ℚ} {T : (V → A') → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : ¬sign_type_approximation_property O S T) :
    ∃ φ : indexed_function ℚ V → ℝ, multiplicative_submultiplicative φ ∧ φ (mk_indexed_function T) < φ (mk_indexed_function S) ∧
      ∀ S' T' : indexed_function ℚ V, sign_type_approximation_property O S'.f T'.f → φ S' ≤ φ T' := by
  have := mt (sign_type_approximation_property.relation_limit_criterion hT h0) h
  push_neg at this
  obtain ⟨η, hη, hno⟩ := this
  have hC := (card_function_is_cone (K := ℚ) (V := V)).predicate_monotone_in_radius_v2 (order_dual_pair_set O V)
  have hν := fun m => And.intro (order_dual_integral_bound (O := O) (hT.nat_poly_bound_growth_bound_predicates m) (tensor_power_nonzero h0 m))
    (order_dual_valuation_inequality (O := O) (hT.nat_poly_bound_growth_bound_predicates m) (tensor_power_nonzero h0 m))
  obtain ⟨f, hf, f1, reduce_polynomial_identity_to_S⟩ := cone_step_inequality_existence hC (mk_indexed_function S) (mk_indexed_function T) (Real.exp_pos η).le
    (fun m => Real.exp (-(η * m)) • fun W => ν O (nat_poly_bound_growth_bound_predicates m T) (mk_indexed_function (nat_poly_bound_growth_bound_predicates m S) * W))
    (fun m => hC.smul _ (hC.tr _ (hν m) _) _ (Real.exp_pos _).le) (fun m => by
      obtain ⟨J, left_kernel_of_one_minus_eps, equiv_invariance⟩ := nu_is_finite (O := O) (hT.nat_poly_bound_growth_bound_predicates (m + 1)) (tensor_power_nonzero h0 (m + 1))
        (mk_indexed_function (nat_poly_bound_growth_bound_predicates (m + 1) S))
      have hlt := lt_of_not_ge fun hle => hno (m + 1) J m.succ_pos hle equiv_invariance
      simp only [Pi.smul_apply, smul_eq_mul, hC.one _ (hν (m + 1)), left_kernel_of_one_minus_eps, Real.exp_neg]
      rw [inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact hlt.le) fun m W => by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
      rw [show η + -(η * ↑(m + 1)) = -(η * m) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (order_dual_iterated_valuation_bound S hT h0 m W) (Real.exp_pos _).le
  obtain ⟨φ, hφ, hR⟩ := subadditive_monotone_functional.closure_transfer_across_spans hf.1 f1 (insert (Real.exp η, mk_indexed_function T, 1, mk_indexed_function S) (order_dual_pair_set O V)) (by
    rintro r (rfl | hr) U
    · simpa using reduce_polynomial_identity_to_S U
    · exact hf.2 r hr U)
  obtain ⟨t, ht⟩ := Function.ne_iff.mp h0
  have h1 := hR _ (Set.mem_insert _ _)
  have h2 := hφ.lam_ge_1 T t ht
  refine ⟨φ, hφ, ?_, fun S' T' h => by
    simpa using hR (1, S', 1, T') (Set.mem_insert_of_mem _ ⟨S', T', h, rfl⟩)⟩
  dsimp only at h1
  nlinarith [Real.add_one_lt_exp hη.ne']

theorem exists_optimal_potential {φ : indexed_function ℚ V → ℝ} (hφ : multiplicative_submultiplicative φ)
    (infimum_related_value : ∀ S T : indexed_function ℚ V, sign_type_approximation_property O S.f T.f → φ S ≤ φ T) :
    ∃ F : valuation_class_entropy_decomposition_determinant_3 V, F.cell_lifting_data O ∧ ∀ x : valuation_data_entropy_decomposition_determinant_3 V, F.val x = Real.log (φ (mk_indexed_function (push x.y x.T))) := by
  obtain ⟨F, hF⟩ := valuation_class_entropy_decomposition_determinant_3.log_construction_from_potential hφ
  refine ⟨F, fun {W} X' Y' _ _ _ _ S T y _ _ hS0 _ h => ?_, hF⟩
  rcases isEmpty_or_nonempty W with _ | _
  · exact (F.main_conclusion_from_eleven_hypotheses_integral_section_main S y isEmptyElim).trans_le (F.main_conclusion_from_eleven_hypotheses_integral_section_main T y isEmptyElim).ge
  rw [hF, hF]
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_nonzero_2 hS0 y)
  exact Real.log_le_log (by linarith [hφ.lam_ge_1 _ t ht]) (infimum_related_value _ _ (h.push y))

theorem order_dual_relation_from_all_functionals {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_3 V, F.cell_lifting_data O → F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) : sign_type_approximation_property O S T := by
  by_contra hST
  obtain ⟨φ, hφ, hlt, infimum_related_value⟩ := order_dual_separating_function (hT.push id) (push_nonzero_2 h0 id) fun h' =>
    hST (sign_type_approximation_property.dominates_add_le hT (main_implication_framework.push_equiv_forward S) (sign_type_approximation_property.relation_via_integral_equivalence_reverse hT h' (main_implication_framework.push_equiv_backward T)))
  obtain ⟨F, hF, complex_sign_to_zmod2⟩ := exists_optimal_potential hφ infimum_related_value
  have := h F hF
  rw [complex_sign_to_zmod2, complex_sign_to_zmod2] at this
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (push_nonzero_2 h0 id)
  exact absurd this (not_le.mpr (Real.log_lt_log (by linarith [hφ.lam_ge_1 _ t ht]) hlt))

end entropy_decomposition_determinant.OrderDual
