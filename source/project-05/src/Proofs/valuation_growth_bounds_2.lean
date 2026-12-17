module
public import Proofs.pderiv_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial IntermediateField

namespace partial_derivatives_and_valuation_bounds

section height_bound_siegel_lemma
variable {X s : ℕ}

theorem valuation_bound_monotone_partial_derivatives_and_valuation_bounds (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) (hX : 2 ≤ X) {a c : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (hac : a ≤ c) :
    bounded_growth_embeddings X c y := (h_height_axiom s X a c y y hX).1 h hac

theorem valuation_bound_multiplicative_partial_derivatives_and_valuation_bounds (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) (hX : 2 ≤ X) {a c : ℕ} {y y' : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y)
    (h' : bounded_growth_embeddings X c y') : bounded_growth_embeddings X (a + c) (y * y') := (h_height_axiom s X a c y y' hX).2.2.2.1 h h'

theorem valuation_bound_of_one : bounded_growth_embeddings X 0 (1 : integral_closure_of_poly_in_alg_closure s) := by
  unfold bounded_growth_embeddings
  intro χ r _ _
  simp

theorem val_at_power_mul (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) (hX : 2 ≤ X) {a : ℕ} {y : integral_closure_of_poly_in_alg_closure s} (h : bounded_growth_embeddings X a y) (n : ℕ) :
    bounded_growth_embeddings X (n * a) (y ^ n) := by
  induction n with
  | zero => simpa using valuation_bound_of_one
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring]
    exact valuation_bound_multiplicative_partial_derivatives_and_valuation_bounds h_height_axiom hX ih h

theorem val_at_finset_prod (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) (hX : 2 ≤ X) {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → integral_closure_of_poly_in_alg_closure s)
    (h : ∀ i ∈ S, bounded_growth_embeddings X a (f i)) : bounded_growth_embeddings X (S.card * a) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using valuation_bound_of_one
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (S.card + 1) * a = a + S.card * a by ring]
    exact valuation_bound_multiplicative_partial_derivatives_and_valuation_bounds h_height_axiom hX (h i (Finset.mem_insert_self i S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem val_at_mono_bound {σ : Type} {a c : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (h : choice_admissibility X a P) (hac : a ≤ c) :
    choice_admissibility X c P :=
  ⟨h.1.trans hac, h.2.trans (Nat.pow_le_pow_right (by omega) hac)⟩

def b_param_definition (b : ℕ) : ℕ := 2 * (b + 1) ^ (2 * b + 1)

def def_b_squared (b : ℕ) : ℕ := b * b + (b + 1) * b_param_definition b * b

def def_b_plus (b : ℕ) : ℕ := def_b_squared b + b

def def_b_total (b : ℕ) : ℕ := 3 * (b + 1) * b_param_definition b + def_b_plus b

def def_b_total_sq (b : ℕ) : ℕ := def_b_total b * def_b_total b + def_b_total b

theorem param_inequality {b : ℕ} (quadratic_form_bound_by_rank : s ≤ b) :
    2 * ((b + 1) * (def_b_plus b + 1) ^ s) ≤ (b_param_definition b + 1) ^ (s + 1) := by
  have hD : def_b_plus b + 1 ≤ (b + 1) ^ 2 * (b_param_definition b + 1) := by
    have h : (b + 1) ^ 2 * (b_param_definition b + 1) = def_b_plus b + 1 + ((b + 1) * b_param_definition b + b) := by
      unfold def_b_plus def_b_squared
      ring
    omega
  have hM : b_param_definition b = 2 * (b + 1) * ((b + 1) ^ 2) ^ b := by
    unfold b_param_definition
    rw [pow_succ, pow_mul]
    ring
  have hcs : ((b + 1) ^ 2) ^ s ≤ ((b + 1) ^ 2) ^ b := Nat.pow_le_pow_right (by positivity) quadratic_form_bound_by_rank
  calc 2 * ((b + 1) * (def_b_plus b + 1) ^ s) ≤ 2 * ((b + 1) * ((b + 1) ^ 2 * (b_param_definition b + 1)) ^ s) := by
        gcongr
    _ = 2 * (b + 1) * ((b + 1) ^ 2) ^ s * (b_param_definition b + 1) ^ s := by rw [mul_pow]; ring
    _ ≤ 2 * (b + 1) * ((b + 1) ^ 2) ^ b * (b_param_definition b + 1) ^ s := by gcongr
    _ = b_param_definition b * (b_param_definition b + 1) ^ s := by rw [hM]
    _ ≤ (b_param_definition b + 1) * (b_param_definition b + 1) ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (b_param_definition b + 1) ^ (s + 1) := by ring

theorem real_bound_lemma {m n : ℕ} {a c t : ℝ} (hmn : 2 * m ≤ n) (hm : 0 < m) (ha : a ≤ c) (hc : 1 ≤ c)
    (ht : t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m))) : t ≤ n * c := by
  have hmn' : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hmn'
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbase : 1 ≤ (n : ℝ) * max 1 a := by nlinarith [le_max_left 1 a]
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m)) := ht
    _ ≤ ((n : ℝ) * max 1 a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he
    _ = (n : ℝ) * max 1 a := Real.rpow_one _
    _ ≤ n * c := by
        gcongr
        exact max_le hc ha

theorem auxiliary_polynomial_existence_partial_derivatives_and_valuation_bounds (h_height_axiom : height_axiom_system_algebraic_height_and_house_bound) (hHK : height_coefficient_bound_algebraic_height_bounds_5) (h_house_bound_3 : number_field_height_bounds_algebraic_height_bounds_5)
    {b : ℕ} {Θ : integral_closure_of_poly_in_alg_closure s} (v : Option (Fin s) → (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) (hX : 2 ≤ X) (quadratic_form_bound_by_rank : s ≤ b)
    (hΘ : bounded_growth_embeddings X b Θ) (total_coeff_degree : (minpoly (mv_poly_over_int s) Θ).natDegree ≤ b) (boolean_component_weight : ∀ o, has_bounded_ratio_representation X b (v o)) :
    ∃ P : MvPolynomial (Option (Fin s)) ℤ, P ≠ 0 ∧ choice_admissibility X (def_b_total b) P ∧ aeval v P = 0 := by
  classical
  have hint : IsIntegral (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) := Θ.2.tower_top
  haveI : FiniteDimensional (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ := adjoin.finiteDimensional hint
  have h_roots_2 : IsIntegral (mv_poly_over_int s) Θ := Algebra.IsIntegral.isIntegral Θ
  have nat_degree_bound_4 : (minpoly (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).natDegree ≤ b := by
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)
      ((minpoly.monic h_roots_2).map (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s))) ?_)) ?_
    · rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_subalgebra_coe, minpoly.aeval]
      rfl
    · rw [(minpoly.monic h_roots_2).natDegree_map]
      exact total_coeff_degree
  have h_finrank_bound_4 : Module.finrank (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ ≤ b := (adjoin.finrank hint).trans_le nat_degree_bound_4
  have matroid_iso : (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ := mem_adjoin_simple_self (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)
  simp only [has_bounded_ratio_representation] at boolean_component_weight
  choose y z y_hyp z_in_closed_ball h_witness_14 h_mem_12 norm_nonneg_z hyz using boolean_component_weight
  have hwK : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (b_param_definition b + 1)),
      ((Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (b_param_definition b - a o) : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∈ (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ := by
    intro k a
    push_cast
    exact mul_mem (pow_mem matroid_iso _) (prod_mem fun o _ => mul_mem (pow_mem (y_hyp o) _) (pow_mem (z_in_closed_ball o) _))
  have hwH : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (b_param_definition b + 1)),
      bounded_growth_embeddings X (def_b_squared b) (Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (b_param_definition b - a o)) := by
    intro k a
    have hfac : ∀ o ∈ (Finset.univ : Finset (Option (Fin s))),
        bounded_growth_embeddings X (b_param_definition b * b) (y o ^ (a o : ℕ) * z o ^ (b_param_definition b - a o)) := by
      intro o _
      have h := valuation_bound_multiplicative_partial_derivatives_and_valuation_bounds h_height_axiom hX (val_at_power_mul h_height_axiom hX (h_witness_14 o) (a o : ℕ))
        (val_at_power_mul h_height_axiom hX (h_mem_12 o) (b_param_definition b - a o))
      rwa [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)] at h
    have h := valuation_bound_multiplicative_partial_derivatives_and_valuation_bounds h_height_axiom hX (val_at_power_mul h_height_axiom hX hΘ (k : ℕ)) (val_at_finset_prod h_height_axiom hX Finset.univ _ hfac)
    refine valuation_bound_monotone_partial_derivatives_and_valuation_bounds h_height_axiom hX h ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hk : (k : ℕ) ≤ b := Nat.lt_succ_iff.1 k.2
    have h1 : (k : ℕ) * b ≤ b * b := Nat.mul_le_mul_right _ hk
    have h2 : (s + 1) * (b_param_definition b * b) ≤ (b + 1) * (b_param_definition b * b) := Nat.mul_le_mul_right _ (by omega)
    calc (k : ℕ) * b + (s + 1) * (b_param_definition b * b) ≤ b * b + (b + 1) * (b_param_definition b * b) := Nat.add_le_add h1 h2
      _ = def_b_squared b := by unfold def_b_squared; ring
  have pred_trace : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (b_param_definition b + 1)), ∃ P : mv_poly_over_int s,
      algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) P = Algebra.trace (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ ⟨_, hwK k a⟩ ∧
        bounded_growth_embeddings X (def_b_squared b + b) (poly_to_integral_closure_map P) :=
    fun k a => (h_house_bound_3 X (def_b_squared b) b s (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯ _ (hwK k a) hX h_finrank_bound_4 (hwH k a)).2.2.1
  choose P h_trace_zero_3 h_height_bound_16 using pred_trace
  have hPc : ∀ k a, (P k a).totalDegree ≤ def_b_plus b ∧ ∀ m, ((P k a).coeff m).natAbs ≤ X ^ def_b_plus b :=
    fun k a => ⟨(hHK X (def_b_squared b + b) s (P k a) hX (h_height_bound_16 k a)).1,
      (hHK X (def_b_squared b + b) s (P k a) hX (h_height_bound_16 k a)).2.1⟩
  let A : Matrix (Fin (b + 1) × (Fin s → Fin (def_b_plus b + 1))) (Option (Fin s) → Fin (b_param_definition b + 1)) ℤ :=
    Matrix.of fun r a => (P r.1 a).coeff (Finsupp.equivFunOnFinite.symm fun i => ((r.2 i : ℕ)))
  have hrows : Fintype.card (Fin (b + 1) × (Fin s → Fin (def_b_plus b + 1))) =
      (b + 1) * (def_b_plus b + 1) ^ s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcols : Fintype.card (Option (Fin s) → Fin (b_param_definition b + 1)) = (b_param_definition b + 1) ^ (s + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have h2 := param_inequality (s := s) quadratic_form_bound_by_rank
  have hpos : 0 < (b + 1) * (def_b_plus b + 1) ^ s := by positivity
  obtain ⟨t, height_of_finite_family_nonneg, h_extra_32, alternative_bound_from_bundle_holds⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hrows, hcols]; omega) (by rw [hrows]; exact hpos)
  have hAn := (Matrix.norm_le_iff (A := A) (by positivity : (0 : ℝ) ≤ ((X ^ def_b_plus b : ℕ) : ℝ))).2
    fun r a => by
      simp only [A, Matrix.of_apply]
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hPc r.1 a).2 _
  have real_bound_lemma_result := real_bound_lemma (by rw [hrows, hcols]; exact h2) (by rw [hrows]; exact hpos) hAn
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) alternative_bound_from_bundle_holds
  rw [hcols] at real_bound_lemma_result
  have product_valuation_bound_relation_valuation_construction : ∀ a, (t a).natAbs ≤ (b_param_definition b + 1) ^ (s + 1) * X ^ def_b_plus b := by
    intro a
    have h := (norm_le_pi_norm t a).trans real_bound_lemma_result
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨ex, exists_finsupp⟩ : ∃ ex : (Option (Fin s) → Fin (b_param_definition b + 1)) → (Option (Fin s) →₀ ℕ),
      ∀ a o, ex a o = a o := ⟨fun a => Finsupp.equivFunOnFinite.symm fun o => (a o : ℕ), fun a o => by simp⟩
  have hex : Function.Injective ex := by
    intro a a' h
    funext o
    have h' := congrArg (fun f : Option (Fin s) →₀ ℕ => f o) h
    simp only [exists_finsupp] at h'
    exact Fin.ext h'
  obtain ⟨P₀, h_p_zero_def⟩ : ∃ P₀ : MvPolynomial (Option (Fin s)) ℤ, P₀ = ∑ a, monomial (ex a) (t a) := ⟨_, rfl⟩
  have hcoeff : ∀ a, P₀.coeff (ex a) = t a := by
    intro a
    rw [h_p_zero_def, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      rw [if_neg fun h => ha' (hex h)]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsupp : ∀ m ∈ P₀.support, ∃ a, ex a = m := by
    intro m hm
    by_contra hno
    push_neg at hno
    apply mem_support_iff.1 hm
    rw [h_p_zero_def, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun a _ => if_neg (hno a)
  have hP₀ : P₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 height_of_finite_family_nonneg
    intro h
    apply ha
    rw [← hcoeff a, h]
    simp
  have h_sum_le_bound : ∀ a, ((ex a).sum fun _ e => e) ≤ (b + 1) * b_param_definition b := by
    intro a
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [exists_finsupp]
    calc ∑ o, ((a o : ℕ)) ≤ ∑ _o : Option (Fin s), b_param_definition b :=
          Finset.sum_le_sum fun o _ => Nat.lt_succ_iff.1 (a o).2
      _ = (s + 1) * b_param_definition b := by simp
      _ ≤ (b + 1) * b_param_definition b := Nat.mul_le_mul_right _ (by omega)
  have total_coeff_degree_inst : P₀.totalDegree ≤ (b + 1) * b_param_definition b := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, rfl⟩ := hsupp m hm
    exact h_sum_le_bound a
  have l_ne_one : mv_polynomial_l1_norm_polynomial_l1_norm_height P₀ ≤ ∑ a, (t a).natAbs := by
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    calc ∑ m ∈ P₀.support, (P₀.coeff m).natAbs ≤ ∑ m ∈ Finset.univ.image ex, (P₀.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Nat.zero_le _
          obtain ⟨a, rfl⟩ := hsupp m hm
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      _ = ∑ a, (t a).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hex h]
          simp only [hcoeff]
  have h_j_bound_5 : choice_admissibility X (def_b_total b) P₀ := by
    have h3 : 3 * (b + 1) * b_param_definition b = (b + 1) * b_param_definition b + 2 * ((b + 1) * b_param_definition b) := by ring
    refine ⟨total_coeff_degree_inst.trans (by unfold def_b_total; omega), ?_⟩
    have subalgebra_from_hypotheses : b_param_definition b + 1 ≤ X ^ b_param_definition b := succ_le_pow_two hX _
    have hcard : (b_param_definition b + 1) ^ (s + 1) ≤ X ^ ((b + 1) * b_param_definition b) := by
      calc (b_param_definition b + 1) ^ (s + 1) ≤ (X ^ b_param_definition b) ^ (s + 1) := Nat.pow_le_pow_left subalgebra_from_hypotheses _
        _ = X ^ ((s + 1) * b_param_definition b) := by rw [← pow_mul, mul_comm]
        _ ≤ X ^ ((b + 1) * b_param_definition b) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc mv_polynomial_l1_norm_polynomial_l1_norm_height P₀ ≤ ∑ a, (t a).natAbs := l_ne_one
      _ ≤ ∑ _a : Option (Fin s) → Fin (b_param_definition b + 1), (b_param_definition b + 1) ^ (s + 1) * X ^ def_b_plus b :=
          Finset.sum_le_sum fun a _ => product_valuation_bound_relation_valuation_construction a
      _ = (b_param_definition b + 1) ^ (s + 1) * ((b_param_definition b + 1) ^ (s + 1) * X ^ def_b_plus b) := by
          rw [Finset.sum_const, Finset.card_univ, hcols, smul_eq_mul]
      _ ≤ X ^ ((b + 1) * b_param_definition b) * (X ^ ((b + 1) * b_param_definition b) * X ^ def_b_plus b) := by
          gcongr
      _ = X ^ (2 * ((b + 1) * b_param_definition b) + def_b_plus b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ def_b_total b := Nat.pow_le_pow_right (by omega) (by unfold def_b_total; omega)
  obtain ⟨y', hy'⟩ : ∃ y' : Option (Fin s) → (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯, ∀ o, ((y' o : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = y o :=
    ⟨fun o => ⟨y o, y_hyp o⟩, fun o => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option (Fin s) → (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯, ∀ o, ((z' o : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = z o :=
    ⟨fun o => ⟨z o, z_in_closed_ball o⟩, fun o => rfl⟩
  obtain ⟨θ, hθ, h_continuous_theta⟩ : ∃ θ : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯, θ = AdjoinSimple.gen (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) ∧ (θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = Θ :=
    ⟨_, rfl, AdjoinSimple.coe_gen _ _⟩
  have hwe : ∀ k a, (⟨_, hwK k a⟩ : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) = θ ^ (k : ℕ) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (b_param_definition b - a o) := by
    intro k a
    apply Subtype.ext
    push_cast [hy', hz', h_continuous_theta]
    rfl
  have h_extra_28 : ∀ k : Fin (b + 1), ∑ a, t a • P k a = 0 := by
    intro k
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [show (0 : mv_poly_over_int s).coeff m = 0 by simp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∀ i, m i ≤ def_b_plus b
    · have height_bound_bilinear := congrFun h_extra_32 (k, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, Fin.val_mk,
        Finsupp.equivFunOnFinite_symm_coe] at height_bound_bilinear
      rw [← height_bound_bilinear]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · push_neg at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc : (P k a).coeff m = 0 := by
        by_contra hc
        have h1 := le_totalDegree (mem_support_iff.2 hc)
        have h2 := finsupp_single_le_sum_partial_derivatives_and_valuation_bounds m i
        have h3 := (hPc k a).1
        omega
      rw [hc, mul_zero]
  have h_trace_zero_2 : ∀ k : Fin (b + 1), Algebra.trace (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯
      (θ ^ (k : ℕ) * ∑ a, (t a : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (b_param_definition b - a o)) = 0 := by
    intro k
    rw [Finset.mul_sum]
    have log_height_bound : ∀ a, θ ^ (k : ℕ) * ((t a : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (b_param_definition b - a o)) =
        t a • (⟨_, hwK k a⟩ : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) := by
      intro a
      rw [hwe, zsmul_eq_mul]
      ring
    simp only [log_height_bound, map_sum, map_zsmul, ← h_trace_zero_3]
    have h := congrArg (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)) (h_extra_28 k)
    simp only [map_sum, map_zsmul, map_zero] at h
    exact h
  have hE : (∑ a, (t a : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (b_param_definition b - a o)) = 0 := by
    have h_linear_map_2 : Algebra.traceForm (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯
        (∑ a, (t a : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (b_param_definition b - a o)) = 0 := by
      refine (adjoin.powerBasis hint).basis.ext fun i => ?_
      rw [PowerBasis.basis_eq_pow, adjoin.powerBasis_gen, Algebra.traceForm_apply, LinearMap.zero_apply, mul_comm,
        ← hθ]
      have hi : (i : ℕ) < b + 1 := by
        have h : (i : ℕ) < (adjoin.powerBasis hint).dim := i.2
        have h' := adjoin.powerBasis_dim hint
        omega
      exact h_trace_zero_2 ⟨i, hi⟩
    have hnd := traceForm_nondegenerate (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯
    have hz : ∀ n, Algebra.traceForm (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯
        (∑ a, (t a : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (b_param_definition b - a o)) n = 0 :=
      fun n => by rw [h_linear_map_2]; rfl
    exact hnd.1 _ hz
  have h_val_bound_7 : ∀ o, v o * z' o = y' o := fun o => Subtype.ext (by push_cast [hy', hz']; exact hyz o)
  have h_z_ne_zero_3 : ∀ o, z' o ≠ 0 := by
    intro o h
    apply norm_nonneg_z o
    have h' : ((z' o : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) = 0 := by rw [h]; rfl
    rw [hz'] at h'
    exact Subtype.ext h'
  have hrel : aeval v P₀ * ∏ o, z' o ^ b_param_definition b =
      ∑ a, (t a : (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s)⟮(Θ : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (b_param_definition b - a o) := by
    rw [h_p_zero_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [exists_finsupp, ← h_val_bound_7 o, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)]
  have H_product_rule : ∏ o, z' o ^ b_param_definition b ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h_z_ne_zero_3 o)
  exact ⟨P₀, hP₀, h_j_bound_5, (mul_eq_zero.1 (hrel.trans hE)).resolve_right H_product_rule⟩

end height_bound_siegel_lemma

end partial_derivatives_and_valuation_bounds

open partial_derivatives_and_valuation_bounds in
theorem exchange_implies_main_algebraic_height_bounds_5 : congruence_condition_b := by
  intro h_height_axiom _ hHK h_house_bound_3 cone_element_from_finset
  refine ⟨def_b_total_sq, fun G _ hG X b s Θ 𝒟 v j hX quadratic_form_bound_by_rank hΘ total_coeff_degree boolean_component_weight h1 h2 => ?_⟩
  obtain ⟨P₀, hP₀, hs, h_matrix_identity⟩ := auxiliary_polynomial_existence_partial_derivatives_and_valuation_bounds h_height_axiom hHK h_house_bound_3 v hX quadratic_form_bound_by_rank hΘ total_coeff_degree boolean_component_weight
  obtain ⟨P, hPs, poly_nonvanishing, hn, hj⟩ := exists_polynomial_nonvanishing_partial_derivatives_at_root cone_element_from_finset 𝒟.D v j h1 h2 hX P₀ hP₀ hs h_matrix_identity
  exact ⟨P, val_at_mono_bound hX hPs (hG b), poly_nonvanishing, hn, hj⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
