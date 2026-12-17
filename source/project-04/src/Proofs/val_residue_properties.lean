import Proofs.integral_valuation_clearing
import Proofs.ring_hom_quadratic_form
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 MvPolynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [Field Φ] [Algebra k Φ] {v O : surjective_valuation_structure k Φ} {a b x y : Φ} {c d : k}

def set_indicator_representation (v : surjective_valuation_structure k Φ) (a : Φ) (c : k) : Prop := v.valuation_bound_by_exp (a - algebraMap k Φ c) 1
theorem set_indicator_representation.upper_tail_sup (h : set_indicator_representation v a c) : v.valuation_bound_by_exp a 0 := by simpa using (h.mono zero_le_one).add (v.algebraMap_val_nonneg c)
theorem val_is_residue_at_algebraMap (v : surjective_valuation_structure k Φ) (c : k) : set_indicator_representation v (algebraMap k Φ c) c := by simp [set_indicator_representation]
theorem map_zero_index_is_bot : set_indicator_representation v a 0 ↔ v.valuation_bound_by_exp a 1 := by simp [set_indicator_representation]
theorem set_indicator_representation.add (h : set_indicator_representation v a c) (h' : set_indicator_representation v b d) : set_indicator_representation v (a + b) (c + d) := by
  simpa only [set_indicator_representation, map_add, add_sub_add_comm] using surjective_valuation_structure.valuation_bound_by_exp.add h h'
theorem set_indicator_representation.sub_2 (h : set_indicator_representation v a c) (h' : set_indicator_representation v b d) : set_indicator_representation v (a - b) (c - d) := by
  simpa only [set_indicator_representation, map_sub, sub_sub_sub_comm a b] using surjective_valuation_structure.valuation_bound_by_exp.sub_2 h h'
theorem set_indicator_representation.mul (h : set_indicator_representation v a c) (h' : set_indicator_representation v b d) : set_indicator_representation v (a * b) (c * d) := by
  have h1 := surjective_valuation_structure.valuation_bound_by_exp.add (surjective_valuation_structure.valuation_bound_by_exp.mul h h'.upper_tail_sup) ((v.algebraMap_val_nonneg c).mul h')
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
theorem set_indicator_representation.pow (h : set_indicator_representation v a c) (n : ℕ) : set_indicator_representation v (a ^ n) (c ^ n) := by
  induction n with
  | zero => simp [set_indicator_representation]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem set_indicator_representation.eq (h : set_indicator_representation v a c) (h' : set_indicator_representation v a d) : c = d := by
  have h1 := surjective_valuation_structure.valuation_bound_by_exp.sub_2 h' h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.algebraMap_val_ge_one_iff_eq_zero, sub_eq_zero] at h1
theorem set_indicator_representation.mem_and_inv_mem_implies_reduction_nonzero (h : set_indicator_representation v a c) (c0 : c ≠ 0) : a ≠ 0 ∧ v.to_fin_conversion a = 0 := by
  have h1 : ¬ v.valuation_bound_by_exp a 1 := fun e => c0 (h.eq (map_zero_index_is_bot.2 e))
  have h2 := (regular_iff_valuation_bound v le_rfl).1 h.upper_tail_sup
  rw [v.le_valuation_iff_general, not_or] at h1
  exact ⟨h1.1, by omega⟩
theorem val_add_preserves_valuation (a0 : a ≠ 0) (h : v.valuation_bound_by_exp b (v.to_fin_conversion a + 1)) : a + b ≠ 0 ∧ v.to_fin_conversion (a + b) = v.to_fin_conversion a := by
  have h1 : ¬ v.valuation_bound_by_exp (a + b) (v.to_fin_conversion a + 1) := fun e => by simpa [v.le_valuation_iff_int a0] using e.sub_2 h
  have h2 := (v.at_valuation a).add (h.mono (by omega))
  rw [v.le_valuation_iff_general, not_or] at h1
  rw [v.le_valuation_iff_int h1.1] at h2
  exact ⟨h1.1, by omega⟩
theorem valuation_aeval_eval_compat_valuation_homogeneous_polynomials_3 {ι : Type} {y : ι → Φ} {p : ι → k} {n : ℤ} (hn : 0 ≤ n) (h : ∀ i, v.valuation_bound_by_exp (y i - algebraMap k Φ (p i)) n)
    (A : MvPolynomial ι k) : v.valuation_bound_by_exp (aeval y A - algebraMap k Φ (eval p A)) n := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simpa only [map_add, add_sub_add_comm] using hs.add ht
  | mul_X s i hs =>
    have h1 := hs.mul (((h i).mono hn).add (v.algebraMap_val_nonneg (p i)))
    have h2 := (v.algebraMap_val_nonneg (eval p s)).mul (h i)
    rw [add_zero, sub_add_cancel] at h1
    rw [zero_add] at h2
    simpa only [map_mul, aeval_X, eval_X, sub_mul, mul_sub, sub_add_sub_cancel] using h1.add h2
theorem derivation_aeval_chain_rule_valuation_homogeneous_polynomials_3 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k Φ Φ) (y : ι → Φ) (A : MvPolynomial ι k) :
    D (aeval y A) = ∑ i, aeval y (pderiv i A) * D (y i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simp [hs, ht, add_mul, Finset.sum_add_distrib]
  | mul_X s i hs =>
    simp [hs, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite (aeval y), mul_assoc]

variable [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ]
theorem finite_set_not_all_valuations (S : Finset (surjective_valuation_structure k Φ)) : ∃ v, v ∉ S := by
  classical
  obtain ⟨t, ht, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := Φ)
  choose! r hr using fun (v : surjective_valuation_structure k Φ) (fatou_component : v.valuation_bound_by_exp t 0) => v.valuation_shift_to_positive fatou_component
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image r)
  obtain ⟨T, t1, t2⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) (t - algebraMap k Φ c)
  obtain ⟨v, fatou_component, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by rw [transcendental_derivation_valuation_2.valuation_invariant_under_constant_shift_transcendental_derivation_valuation_2]; exact_mod_cast (volume_positive ht).ne'))
  have e : set_indicator_representation v t c := v.le_valuation_iff_general.2 (.inr ((t1 v).1 fatou_component))
  exact ⟨v, fun n => hc (Finset.mem_image.2 ⟨v, n, set_indicator_representation.eq (hr v e.upper_tail_sup) e⟩)⟩

theorem valuation_lower_bound_quadratic (P : valuation_ring_structure k 2) : -(2 * (P.e : ℤ) ^ 2 + 1) ≤ alg_hom_eval k P.Φ := by
  classical
  obtain ⟨i, hi⟩ := P.exists_transcendental_coordinate
  have ib : P.b ≠ i := fun e => hi (by rw [← e, P.one]; exact isAlgebraic_one)
  obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := (by decide : ∀ b i : Fin 3, b ≠ i → ∃ j, b ∉ ({i, j} : Finset (Fin 3)) ∧ i ≠ j ∧
    Finset.univ = ({b, i, j} : Finset (Fin 3))) _ _ ib
  have al : ∀ l, l = P.b ∨ l = i ∨ l = j := fun l => by simpa using h_main_implication.subset (Finset.mem_univ l)
  obtain ⟨D, d0, d1⟩ := transcendental_derivation_valuation_2.exists_derivation_normalizing_transcendental hi
  have H0 := (P.aeval_pull_iff P.minimal_poly_irreducible.2).2 dvd_rfl
  have hg := fun l => P.minimal_poly_irreducible.2.pderiv (i := l)
  have r1 := derivation_aeval_chain_rule_valuation_homogeneous_polynomials_3 D P.y P.H
  have r2 := congrArg (aeval P.y) P.minimal_poly_irreducible.2.sum_X_mul_pderiv
  rw [H0, map_zero, h_main_implication, Finset.sum_insert aeval_ring_hom_transcendence_composite_result, Finset.sum_pair j_cusp_form_discriminant_decay, P.one, d1, D.map_one_eq_zero, mul_zero, zero_add,
    mul_one, eq_comm, add_eq_zero_iff_neg_eq] at r1
  have degree_bound_s : aeval P.y (pderiv j P.H) ≠ 0 := fun e => by
    obtain ⟨l, hl⟩ := prime_not_divides_derivative_of_squarefree P.minimal_poly_prime P.minimal_poly_prime.squarefree dvd_rfl
    rw [e, zero_mul, neg_eq_zero] at r1
    rw [h_main_implication, Finset.sum_insert aeval_ring_hom_transcendence_composite_result, Finset.sum_pair j_cusp_form_discriminant_decay] at r2
    refine hl ((P.aeval_pull_iff (hg l)).1 ?_)
    rcases al l with rfl | rfl | rfl
    exacts [by simpa [H0, e, r1, P.one] using r2, r1, e]
  obtain ⟨μ, m1, double_poly_map, implication_chain⟩ : ∃ μ : surjective_valuation_structure k P.Φ → ℤ, (∀ v : surjective_valuation_structure k P.Φ, v.divisibility_at_point P.y (pderiv j P.H) (μ v)) ∧
      (∀ v, 0 ≤ μ v) ∧ ∀ v : surjective_valuation_structure k P.Φ, v.valuation_bound_by_exp (D (P.y j)) (-μ v) :=
    ⟨fun v => v.to_fin_conversion (aeval P.y (pderiv j P.H)) - (P.H.totalDegree - 1 : ℕ) * v.neg_log_sup_val P.y,
      fun v => (surjective_valuation_structure.valuation_pull_scaled (hg j)).2 ((v.at_valuation _).mono (by linarith)),
      fun v => by linarith [(v.le_valuation_iff_int degree_bound_s).1 ((surjective_valuation_structure.valuation_pull_scaled (hg j)).1 (v.valuation_ge_zero_of_zero_poly _ _))],
      fun v => ((surjective_valuation_structure.val_mul_shift degree_bound_s).1 (r1 ▸ ((surjective_valuation_structure.valuation_pull_scaled (hg i)).1 (v.valuation_ge_zero_of_zero_poly _ _)).rel_neg_x)).mono (by linarith)⟩
  have generator_difference : ∀ (v : surjective_valuation_structure k P.Φ) l (c : k), v.valuation_bound_by_exp (D (P.y l)) (-μ v) → v.to_fin_conversion (P.y l - algebraMap k _ c) ≠ 0 →
      1 - v.to_fin_conversion (P.y l - algebraMap k _ c) - μ v ≤ v.derivation_from_valuation D := fun v l c a b => by
    obtain ⟨s, t⟩ := v.valuation_of_nonzero_derivation_exact d0 b
    rw [map_sub, D.map_algebraMap, sub_zero] at s t
    rw [v.le_valuation_iff_int s] at a
    omega
  have galois_division_valuation : ∀ v : surjective_valuation_structure k P.Φ, v.valuation_bound_by_exp (D (P.y i)) (-μ v) := fun v => d1 ▸ v.one_val_nonneg.mono (neg_nonpos.2 (double_poly_map v))
  have nu : ∀ v : surjective_valuation_structure k P.Φ, ∃ n : ℤ, 1 - n - μ v ≤ v.derivation_from_valuation D ∧
      ∀ (A : mv_poly_8_vars k 2) r, A.IsHomogeneous r → v.divisibility_at_point P.y A 1 → v.divisibility_at_point P.y A n := fun v => by
    by_cases e : ∀ l, v.valuation_bound_by_exp (P.y l) 0
    · choose p hp using fun l => v.valuation_shift_to_positive (e l)
      have z : v.neg_log_sup_val P.y = 0 := surjective_valuation_structure.val_exact_at_index (i := P.b) e (by simp [P.one, surjective_valuation_structure.le_valuation_iff_general])
      have y_is_nonzero : (fun l => P.y l - algebraMap k _ (p l)) ≠ 0 := fun s =>
        transcendental_iff_not_in_k.1 hi _ (sub_eq_zero.1 (congrFun s i))
      obtain ⟨l, le_E_j, l1⟩ := v.exists_max_val_eq_eval y_is_nonzero
      have q_times_H1_times_exp_le_H1_pi := (v.le_valuation_iff_int le_E_j).1 (hp l)
      refine ⟨_, generator_difference v l (p l) ?_ (by omega), fun A r hA s => ?_⟩
      · rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.zero_all _, galois_division_valuation v, implication_chain v]
      rw [surjective_valuation_structure.valuation_pull_scaled hA, z, mul_zero, zero_add] at s ⊢
      have := valuation_aeval_eval_compat_valuation_homogeneous_polynomials_3 (by omega) (fun s => l1 ▸ v.val_of_apply_le_val_of (fun l => P.y l - algebraMap k _ (p l)) s) A
      rwa [set_indicator_representation.eq (valuation_aeval_eval_compat_valuation_homogeneous_polynomials_3 zero_le_one hp A) (map_zero_index_is_bot.2 s), map_zero, sub_zero] at this
    · obtain ⟨l, hl⟩ := not_forall.1 e
      have := generator_difference v l 0 (by
        rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.zero_all _, galois_division_valuation v, implication_chain v])
      rw [regular_iff_valuation_bound v le_rfl] at hl
      rw [map_zero, sub_zero] at this
      exact ⟨1, by have := this (by omega); omega, fun _ _ _ => id⟩
  choose ν n1 shift_two using nu
  rw [conductor_as_sum_of_valuations d0, finsum_eq_sum_of_support_subset _ (s := (finite_nonzero_derivations_on_valuations D).toFinset) fun v fatou_component => by simpa using fatou_component]
  generalize (finite_nonzero_derivations_on_valuations D).toFinset = S
  obtain ⟨O, hO⟩ := finite_set_not_all_valuations S
  have e0 := P.polynomial_e_positive
  obtain ⟨N, hN⟩ : ∃ N, N + S.card + 1 = P.e * (S.card + 1) := ⟨P.e * (S.card + 1) - (S.card + 1), by
    have := Nat.le_mul_of_pos_left (S.card + 1) e0; omega⟩
  have ne : ∀ v ∈ S, v ≠ O := fun v fatou_component => ne_of_mem_of_not_mem fatou_component hO
  obtain ⟨A, a1, a2, a3⟩ := existence_nonzero_denominator P (S.card + 1) (insert O S) (fun v => if v = O then N else 1) (by
    rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v fatou_component => if_neg (ne v fatou_component), ← Finset.card_eq_sum_ones]
    omega)
  have h1 := weighted_degree_sum_bound a1 a2 (insert O S) (fun v => if v = O then N else ν v) fun v fatou_component => by
    have := a3 v fatou_component
    split_ifs at this ⊢
    exacts [this, shift_two v A _ a1 this]
  have h2 := weighted_degree_sum_bound (hg j) degree_bound_s S μ fun v _ => m1 v
  have h3 := Finset.sum_le_sum (s := S) fun v _ => n1 v
  have h4 : ((P.H.totalDegree - 1 : ℕ) : ℤ) ≤ P.e := Nat.cast_le.2 (Nat.sub_le _ _)
  rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v fatou_component => if_neg (ne v fatou_component), ← P.minimal_poly_degree_equals_height] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h3
  rw [← P.minimal_poly_degree_equals_height] at h2
  zify at hN
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg P.e)]

theorem padic_valuation_approximation (hx : is_minimal_regular_neg O x) (h2 : O.to_fin_conversion x = -2) (hy : is_regular_at_valuation_homogeneous_polynomials_3 O y) (h3 : O.to_fin_conversion y = -3) : ∃ (y : Φ) (p q r : k), is_regular_at_valuation_homogeneous_polynomials_3 O y ∧
    O.to_fin_conversion y = -3 ∧ y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have y_is_nonzero : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨main_result_101, nonzero_weight_existence_main_implication_chains_2⟩ := valuation_reduced_set (O := O) (a := x ^ 3) (pow_ne_zero 2 y_is_nonzero) ((O.at_valuation _).mono (by simp [h2, h3]))
  have c0 : main_result_101 ≠ 0 := fun e => by simp [e, O.le_valuation_iff_int (pow_ne_zero 3 x0), h2, h3] at nonzero_weight_existence_main_implication_chains_2
  obtain ⟨shifted_cl_index, main_implication_chain_main_implication_chains_2⟩ := valuation_reduced_set (mul_ne_zero x0 y_is_nonzero) (nonzero_weight_existence_main_implication_chains_2.mono (by simp [O.valuation_mul_eq_add_valuation_log_properties x0 y_is_nonzero, h2, h3]))
  obtain ⟨four_element_fin_vector, bounded_rational_projection_with_lifting_main_implication_chains⟩ := valuation_reduced_set (pow_ne_zero 2 x0) (main_implication_chain_main_implication_chains_2.mono (by simp [O.valuation_mul_eq_add_valuation_log_properties x0 y_is_nonzero, h2, h3]))
  obtain ⟨matrix_divisibility_implies_subspace_preservation, eval_rename_sum_inr_eq_aeval_map⟩ := valuation_reduced_set y_is_nonzero (bounded_rational_projection_with_lifting_main_implication_chains.mono (by simp [h2, h3]))
  obtain ⟨α, β, e⟩ := hx.linear_map_preserves_reduction (fun v fatou_component => ((((hx.reg.pow 3 v fatou_component).sub_2 ((hy.pow 2 v fatou_component).smul main_result_101)).sub_2
    ((hx.reg.mul hy v fatou_component).smul shifted_cl_index)).sub_2 ((hx.reg.pow 2 v fatou_component).smul four_element_fin_vector)).sub_2 ((hy v fatou_component).smul matrix_divisibility_implies_subspace_preservation))
    ((regular_iff_valuation_bound O hx.neg.le).1 (eval_rename_sum_inr_eq_aeval_map.mono (by omega)))
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq main_result_101 two_pos
  have s0 : s ≠ 0 := fun e => c0 (by simp [e])
  obtain ⟨shifted_cl_index, rfl⟩ : ∃ t, shifted_cl_index = 2 * s * t := ⟨shifted_cl_index / (2 * s), by field_simp⟩
  obtain ⟨matrix_divisibility_implies_subspace_preservation, rfl⟩ : ∃ t, matrix_divisibility_implies_subspace_preservation = 2 * s * t := ⟨matrix_divisibility_implies_subspace_preservation / (2 * s), by field_simp⟩
  have s1 : O.to_fin_conversion (s • y) = -3 := by rw [Algebra.smul_def, O.valuation_mul_eq_add_valuation_log_properties ((map_ne_zero _).2 s0) y_is_nonzero, O.valuation_algebra_map_eq_zero, h3, zero_add]
  refine ⟨s • y + (shifted_cl_index • x + algebraMap k Φ matrix_divisibility_implies_subspace_preservation), shifted_cl_index ^ 2 - four_element_fin_vector, 2 * shifted_cl_index * matrix_divisibility_implies_subspace_preservation - α, matrix_divisibility_implies_subspace_preservation ^ 2 - β,
    fun v fatou_component => ((hy v fatou_component).smul s).add (hx.reg.regular_add_scalar _ _ v fatou_component), (val_add_preserves_valuation (smul_ne_zero s0 y_is_nonzero)
      ((((O.at_valuation x).mono (by omega)).smul shifted_cl_index).add ((O.algebraMap_val_nonneg matrix_divisibility_implies_subspace_preservation).mono (by omega)))).2.trans s1, ?_⟩
  simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
  linear_combination -e

variable [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E]
theorem valuation_preservation_under_map (φ : E →ₐ[k] Φ) {P Q : surjective_valuation_structure k Φ} {h : Φ} {z : E} (hh : is_minimal_regular_neg P h) (hz : is_minimal_regular_neg (project_2 φ P) z)
    (le : (project_2 φ P).to_fin_conversion z ≤ P.to_fin_conversion h) (e : project_2 φ O = project_2 φ P) (h1 : O.valuation_bound_by_exp h 1) (h2 : Q.valuation_bound_by_exp h 1) : project_2 φ Q = project_2 φ P := by
  obtain ⟨m, α, β, m0, -, -, rel, -, frobenius_composition⟩ := (borel_step φ hh hz).2 le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have ev : ∀ (v : surjective_valuation_structure k Φ) (γ : ℕ → k), v.valuation_bound_by_exp h 1 →
      set_indicator_representation v (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (γ i) * h ^ i) (γ 0) := fun v γ s => by
    rw [set_indicator_representation, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    exact surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum fun i _ => ((v.algebraMap_val_nonneg _).mul (s.pow _)).mono (by omega)
  have r : (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (α i) * h ^ i) * φ z =
      0 - (h ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap k Φ (β i) * h ^ i) := by
    rw [← rel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  have eval2_vanishing_specialized := fun (v : surjective_valuation_structure k Φ) (s : v.valuation_bound_by_exp h 1) =>
    r ▸ (map_zero_index_is_bot.2 (v.zero_all 1)).sub_2 (((map_zero_index_is_bot.2 s).pow (m + 1)).add (ev v β s))
  have a0 : α 0 = 0 := by_contra fun n => by
    have s := surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (m := 0) (n := 0) (eval2_vanishing_specialized O h1).upper_tail_sup fun t => n ((ev O α h1).eq (map_zero_index_is_bot.2 t))
    rw [valuation_composition_at_zero_iff, e, regular_iff_valuation_bound _ le_rfl] at s
    exact s.not_gt hz.neg
  by_contra n
  have s := (eval2_vanishing_specialized Q h2).eq (map_zero_index_is_bot.2 ((map_zero_index_is_bot.1 (a0 ▸ ev Q α h2)).mul ((valuation_composition_at_zero_iff φ Q z).2 (hz.reg _ n))))
  exact frobenius_composition 0 (by simpa [Finset.sum_range_succ'] using s) (by simp [Finset.sum_range_succ', a0])

theorem diophantine_composition_error_bound (galois_topology_filter : ∀ (O : surjective_valuation_structure k Φ) a, is_regular_at_valuation_homogeneous_polynomials_3 O a → O.to_fin_conversion a ≠ -1) (hx : is_minimal_regular_neg O x) (h2 : O.to_fin_conversion x = -2) (hy : is_regular_at_valuation_homogeneous_polynomials_3 O y)
    (h3 : O.to_fin_conversion y = -3) {p q r a : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r) {P : surjective_valuation_structure k Φ}
    (ha : set_indicator_representation P x a) (c0 : a ^ 3 + p * a ^ 2 + q * a + r ≠ 0) : ∃ (h : Φ) (Q : surjective_valuation_structure k Φ) (a' : k), is_minimal_regular_neg P h ∧
      P.to_fin_conversion h = -2 ∧ O.valuation_bound_by_exp h 1 ∧ Q.valuation_bound_by_exp h 1 ∧ set_indicator_representation Q x a' ∧
        4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (a' + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 := by
  classical
  have y_is_nonzero : y ≠ 0 := fun e => by simp [e] at h3
  have p_ne_o : P ≠ O := fun s => ((regular_iff_valuation_bound O le_rfl).1 (s ▸ ha.upper_tail_sup)).not_gt hx.neg
  obtain ⟨b, hb : set_indicator_representation P y b⟩ := P.valuation_shift_to_positive (hy P p_ne_o)
  have box_power := (hb.pow 2).eq (e ▸ (((ha.pow 3).add ((val_is_residue_at_algebraMap P p).mul (ha.pow 2))).add ((val_is_residue_at_algebraMap P q).mul ha)).add (val_is_residue_at_algebraMap P r))
  have index_three : b ≠ 0 := fun s => c0 (by rw [← box_power, s, zero_pow two_ne_zero])
  obtain ⟨l, hl⟩ : ∃ l, 2 * b * l = 3 * a ^ 2 + 2 * p * a + q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero index_three)⟩
  have sl2_triple_module_conversion := congrArg (algebraMap k Φ) box_power
  have etale_lifting := congrArg (algebraMap k Φ) hl
  simp only [map_add, map_mul, map_pow, map_ofNat] at sl2_triple_module_conversion etale_lifting
  obtain ⟨matrix_modular_reduction_p_adic, valuation_dependent_determinant, schwarz_form_and_metric_smoothness⟩ := hx.sub_2 a
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap k Φ b + algebraMap k Φ l * (x - algebraMap k Φ a) := ⟨_, rfl⟩
  have t1 : is_regular_at_valuation_homogeneous_polynomials_3 O t := fun v fatou_component => ht ▸ (v.algebraMap_val_nonneg b).add ((v.algebraMap_val_nonneg l).mul (matrix_modular_reduction_p_adic.reg v fatou_component))
  have t2 : O.valuation_bound_by_exp t (O.to_fin_conversion y + 1) :=
    ht ▸ ((O.algebraMap_val_nonneg b).mono (by omega)).add (((O.algebraMap_val_nonneg l).mul (O.at_valuation _)).mono (by omega))
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : ∀ v, set_indicator_representation v x a → set_indicator_representation v t b := fun v s => by
    simpa [ht] using (val_is_residue_at_algebraMap v b).add ((val_is_residue_at_algebraMap v l).mul (s.sub_2 (val_is_residue_at_algebraMap v a)))
  have id : (y - t) * ((y + t) / (x - algebraMap k Φ a) ^ 2) = x - algebraMap k Φ (l ^ 2 - p - 2 * a) := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 schwarz_form_and_metric_smoothness), ht]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - sl2_triple_module_conversion - (x - algebraMap k Φ a) * etale_lifting
  obtain ⟨u0, u1⟩ := val_add_preserves_valuation y_is_nonzero t2
  obtain ⟨kronecker_delta_index, period_matrix_col0⟩ := val_add_preserves_valuation y_is_nonzero t2.rel_neg_x
  rw [← sub_eq_add_neg] at kronecker_delta_index period_matrix_col0
  have perm_cond_hyp := fun v : surjective_valuation_structure k Φ => v.valuation_div_eq_sub u0 (pow_ne_zero 2 schwarz_form_and_metric_smoothness)
  simp only [surjective_valuation_structure.order_of_power_lower_bound, Nat.cast_ofNat] at perm_cond_hyp
  have h0 := div_ne_zero u0 (pow_ne_zero 2 schwarz_form_and_metric_smoothness)
  generalize (y + t) / (x - algebraMap k Φ a) ^ 2 = h at id perm_cond_hyp h0
  have search_elimination : ∀ v, v ≠ O → 0 ≤ v.to_fin_conversion (y - t) + v.to_fin_conversion h := fun v fatou_component => by
    rw [← v.valuation_mul_eq_add_valuation_log_properties kronecker_delta_index h0, id]
    exact (regular_iff_valuation_bound v le_rfl).1 ((hx.sub_2 _).1.reg v fatou_component)
  have one_le_I1 := fun v fatou_component => (regular_iff_valuation_bound v le_rfl).1 ((hy v fatou_component).sub_2 (t1 v fatou_component))
  have three_le_two_pow_I1 := fun v fatou_component => (regular_iff_valuation_bound v le_rfl).1 ((hy v fatou_component).add (t1 v fatou_component))
  have h_is_pull_family_5 := ((hb.add (bound_on_bind_one_pow_lie_lattice_entry_bounds P ha)).mem_and_inv_mem_implies_reduction_nonzero (add_self_eq_zero.not.2 index_three)).2
  obtain ⟨R, escape_set, hR⟩ : ∃ R, R ≠ O ∧ R.to_fin_conversion (y - t) < R.to_fin_conversion (x - algebraMap k Φ a) := by_contra fun n =>
    galois_topology_filter O ((y - t) / (x - algebraMap k Φ a)) (fun v fatou_component => (regular_iff_valuation_bound v le_rfl).2 (by
      rw [v.valuation_div_eq_sub kronecker_delta_index schwarz_form_and_metric_smoothness, sub_nonneg]
      exact not_lt.1 fun s => n ⟨v, fatou_component, s⟩)) (by rw [O.valuation_div_eq_sub kronecker_delta_index schwarz_form_and_metric_smoothness]; omega)
  have local_term_lattice_bound := one_le_I1 R escape_set
  have poly_q := (P.le_valuation_iff_int schwarz_form_and_metric_smoothness).1 ha
  have abelian_range_decomposition : P ≠ R := fun s => by
    have := search_elimination P p_ne_o
    rw [perm_cond_hyp, h_is_pull_family_5, s] at this
    omega
  obtain ⟨T, s1, s2⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) (x - algebraMap k Φ a)
  rw [matrix_modular_reduction_p_adic.reg.frame_sum_formula, valuation_dependent_determinant, h2] at s2
  have main_theorem_chain_2_main_implication_chains : ∀ U ⊆ T, ∑ v ∈ U, v.to_fin_conversion (x - algebraMap k Φ a) ≤ 2 := fun U s =>
    (Finset.sum_le_sum_of_subset_of_nonneg s fun v fatou_component _ => ((s1 v).1 fatou_component).le).trans s2.le
  have main_theorem_chain_3_main_implication_chains : ({P, R} : Finset _) ⊆ T := Finset.insert_subset ((s1 P).2 poly_q) (Finset.singleton_subset_iff.2 ((s1 R).2 (by omega)))
  have hypotheses_implication_chain := main_theorem_chain_2_main_implication_chains _ main_theorem_chain_3_main_implication_chains
  rw [Finset.sum_pair abelian_range_decomposition] at hypotheses_implication_chain
  have hP : P.to_fin_conversion h = -2 := by rw [perm_cond_hyp]; omega
  have hO : O.to_fin_conversion h = 1 := by rw [perm_cond_hyp]; omega
  have m_theorem : is_regular_at_valuation_homogeneous_polynomials_3 P h := fun v fatou_component => (regular_iff_valuation_bound v le_rfl).2 (by
    by_cases subtype_base_element : v = O
    · rw [subtype_base_element]; omega
    by_cases mk_ring_element_from_cd : v = R
    · have := search_elimination R escape_set
      rw [mk_ring_element_from_cd]; omega
    have a1 := three_le_two_pow_I1 v subtype_base_element
    by_cases h_theta_vanishing : v ∈ T
    · have a2 := main_theorem_chain_2_main_implication_chains _ (Finset.insert_subset h_theta_vanishing main_theorem_chain_3_main_implication_chains)
      rw [Finset.sum_insert (by simp [fatou_component, mk_ring_element_from_cd]), Finset.sum_pair abelian_range_decomposition] at a2
      rw [s1] at h_theta_vanishing
      omega
    · rw [s1] at h_theta_vanishing
      rw [perm_cond_hyp]; omega)
  obtain ⟨U, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) h
  rw [m_theorem.frame_sum_formula, hP, ← Finset.add_sum_erase _ _ ((primrec_snd_unpair O).2 (by omega)), hO] at witt_vector_generator_root_height_bounds_3_2
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := U.erase O) (f := fun v => v.to_fin_conversion h) (by omega)
  obtain ⟨h_mem_erase_2, hQ⟩ := Finset.mem_erase.1 hQ
  have q_bracket_bound : Q.valuation_bound_by_exp h 1 := (Q.le_valuation_iff_int h0).2 ((primrec_snd_unpair Q).1 hQ)
  exact ⟨h, Q, _, ⟨m_theorem, by omega, fun a s s' => by have := galois_topology_filter P a s; omega⟩, hP, (O.le_valuation_iff_int h0).2 hO.ge, q_bracket_bound,
    show Q.valuation_bound_by_exp _ 1 from id ▸ ((hy Q h_mem_erase_2).sub_2 (t1 Q h_mem_erase_2)).mul q_bracket_bound, by rw [← box_power, ← hl]; ring⟩

end
end height_chain_conjectures.C
