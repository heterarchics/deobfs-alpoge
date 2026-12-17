module
public import Proofs.matrix_block_valuation_bounds
import Proofs.orthogonal_complement_lie_bracket
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open diophantine_approximation_height_bounds Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.System
open Fintype (card)

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

private theorem mv_poly_variable_coeff_natabs_eq_one {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift h hb, he⟩

private theorem height_sum_X_le {ι : Type} [Fintype ι] : main_estimates_and_descent (card ι + 1) (∑ i,
    X i : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    omega
  · have key : ∀ s : Finset ι, ∑ a ∈ (∑ i ∈ s, X i : MvPolynomial ι ℤ).support,
        ((∑ i ∈ s, X i : MvPolynomial ι ℤ).coeff a).natAbs ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        refine (mvpoly_coeff_sum_triangle _ _).trans ?_
        rw [mv_poly_variable_coeff_natabs_eq_one]
        omega
    have h2 : card ι ≤ 2 ^ (card ι + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (key Finset.univ).trans (by rw [Finset.card_univ]; exact h2)

private theorem pred_holds_for_one {σ : Type} (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [MvPolynomial.totalDegree_one]; omega, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, MvPolynomial.support_monomial]
  simpa using Nat.one_le_two_pow

private theorem succ_at_zero {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 1 y (0 : K) := by
  refine ⟨X none, MvPolynomial.X_ne_zero _, ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩, by simp⟩
  rw [mv_poly_variable_coeff_natabs_eq_one]
  norm_num

private abbrev mk_indep_data (S : filtration_data_structure_submodule_filtration_floor_decomposition) (h : AlgebraicIndependent ℚ S.y) : alg_indep_data_algebraic_independence_bounding where
  K := S.K
  τ := Fin S.m ⊕ Fin S.s
  y := S.y
  indep := h

private theorem alg_dependence_sum_growth {G : ℕ →
    ℕ} (hR : size_bound_class.number_field_p_adic_transfer G) {S : filtration_data_structure_submodule_filtration_floor_decomposition} (h : AlgebraicIndependent ℚ S.y)
    {ℓ : ℕ} {ι : Type} [Fintype ι] (t : ι → S.K) (ht : ∀ i,
        bounded_dependence_with_constant ℓ S.y (t i)) (hc : card ι + 1 ≤ ℓ) :
    bounded_dependence_with_constant (G ℓ) S.y (∑ i, t i) :=
  (hR (mk_indep_data S h) ℓ ι).1 t _ ht ⟨∑ i, X i, 1, integrality_degree_monotone_polynomial_homogenization_lift hc height_sum_X_le, pred_holds_for_one ℓ,
      by simp, by simp [MvPolynomial.aeval_X]⟩

private theorem sum_derivation_apply {K ι : Type} [Field K] [CharZero K] [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem structure_degree_bound_monotone {S : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : g ≤ g') (hS : S.size_bound_class g) : S.size_bound_class g' :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => approximation_monotone_in_degree_approximation_ring_operations h (hS.size.1 j),
    fun l => approximation_monotone_in_degree_approximation_ring_operations h (hS.size.2.1 l), fun i => approximation_monotone_in_degree_approximation_ring_operations h (hS.size.2.2 i)⟩

private theorem has_derivatives_monotone {S : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : g ≤ g') {κ : Type} {v : κ →
    Derivation ℚ S.K S.K}
    (boolean_component_weight : S.vertical_independent g v) : S.vertical_independent g' v :=
  ⟨boolean_component_weight.1, boolean_component_weight.2.1, fun a i => approximation_monotone_in_degree_approximation_ring_operations h (boolean_component_weight.2.2 a i)⟩

private theorem linear_independent_X (S : filtration_data_structure_submodule_filtration_floor_decomposition) : LinearIndependent S.K S.D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ S.K S.K => d (S.T j)) hc
  simp only [sum_derivation_apply, S.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ,
    ite_true, Derivation.zero_apply] at h
  exact h

theorem main_lift_preservation_result_nullstellensatz_lift_framework : prop_lift_preservation_d := by
  intro h_norm_bound_8 log_height_bound_4 _ G G' hL sl_condition hDL S g n r' v f γ hS boolean_component_weight hn h_aeval_ne_zero_2 hinv h_gamma_bound_3 hsurj hinj
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨hA, hR, -⟩ := sl_condition
  set W := Submodule.span S.K (Set.range v) with h_span_2
  have hind : AlgebraicIndependent ℚ S.y := hS.indep
  have hsucc : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have up : ∀ {i j : ℕ} {x : S.K}, i ≤ j → bounded_dependence_with_constant (G^[i] g) S.y x → bounded_dependence_with_constant (G^[j] g) S.y x :=
    fun h hx => approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer h le_rfl) hx
  have hcard : ∀ {i k : ℕ}, 1 ≤ i → k ≤ g → k + 1 ≤ G^[i] g := by
    intro i k hi hk
    have := hG.sum_le_iterate_bound i g
    omega
  have add' : ∀ {i : ℕ} {a b : S.K}, bounded_dependence_with_constant (G^[i] g) S.y a → bounded_dependence_with_constant (G^[i] g) S.y b →
      bounded_dependence_with_constant (G^[i + 1] g) S.y (a + b) := fun ha hb => by
    rw [← hsucc]; exact (hA (mk_indep_data S hind) _ _ _ ha hb).1
  have mul' : ∀ {i : ℕ} {a b : S.K}, bounded_dependence_with_constant (G^[i] g) S.y a → bounded_dependence_with_constant (G^[i] g) S.y b →
      bounded_dependence_with_constant (G^[i + 1] g) S.y (a * b) := fun ha hb => by
    rw [← hsucc]; exact (hA (mk_indep_data S hind) _ _ _ ha hb).2.1
  have neg' : ∀ {i : ℕ} {a : S.K}, bounded_dependence_with_constant (G^[i] g) S.y a → bounded_dependence_with_constant (G^[i + 1] g) S.y (-a) :=
    fun ha => by rw [← hsucc]; exact (hA (mk_indep_data S hind) _ _ _ ha ha).2.2.1
  have inv' : ∀ {i : ℕ} {a : S.K}, bounded_dependence_with_constant (G^[i] g) S.y a → bounded_dependence_with_constant (G^[i + 1] g) S.y a⁻¹ :=
    fun ha => by rw [← hsucc]; exact (hA (mk_indep_data S hind) _ _ _ ha ha).2.2.2.1
  have sub' : ∀ {i : ℕ} {a b : S.K}, bounded_dependence_with_constant (G^[i] g) S.y a → bounded_dependence_with_constant (G^[i] g) S.y b →
      bounded_dependence_with_constant (G^[i + 2] g) S.y (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact add' (up (Nat.le_succ _) ha) (neg' hb)
  have div' : ∀ {i : ℕ} {a b : S.K}, bounded_dependence_with_constant (G^[i] g) S.y a → bounded_dependence_with_constant (G^[i] g) S.y b →
      bounded_dependence_with_constant (G^[i + 2] g) S.y (a / b) := fun ha hb => by
    rw [div_eq_mul_inv]; exact mul' (up (Nat.le_succ _) ha) (inv' hb)
  have sum' : ∀ {i k : ℕ} (t : Fin k → S.K), 1 ≤ i → k ≤ g → (∀ j, bounded_dependence_with_constant (G^[i] g) S.y (t j)) →
      bounded_dependence_with_constant (G^[i + 1] g) S.y (∑ j, t j) := fun t hi hk ht => by
    rw [← hsucc]; exact alg_dependence_sum_growth hR hind t ht (by simpa using hcard hi hk)
  have h_bounded_dep_8 : bounded_dependence_with_constant (G^[1] g) S.y 0 :=
    approximation_monotone_in_degree_approximation_ring_operations (by have := hG.sum_le_iterate_bound 1 g; omega) (succ_at_zero S.y)
  have hypothesis_chain_for_unipotent_case_group_action_estimates : bounded_dependence_with_constant (G^[2] g) S.y 1 := by
    have h := (hA (mk_indep_data S hind) _ _ _ h_bounded_dep_8 h_bounded_dep_8).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [hsucc] at h
    simpa using h
  have h_bounded_dep_6 : ∀ j i, bounded_dependence_with_constant (G^[2] g) S.y (S.D j (S.T i)) := fun j i => by
    rw [S.dual]
    split_ifs
    · exact hypothesis_chain_for_unipotent_case_group_action_estimates
    · exact up (by norm_num) h_bounded_dep_8
  have h_indep_embedding : S.vertical_independent (G^[2] g) S.D :=
    ⟨fun a x hx => S.vertical a x hx, linear_independent_X S, h_bounded_dep_6⟩
  have h_intro_55 : ∀ i, S.size_bound_class (G^[i] g) := fun i => structure_degree_bound_monotone (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg i g) hS
  have global_presentation_existence_conjecture_trivial : S.vertical_independent (G^[2] g) v := has_derivatives_monotone (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g) boolean_component_weight
  have expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → d = ∑ j, d (S.T j) • S.D j :=
    fun d hd => h_norm_bound_8 S.K S.κ S.s S.T S.D S.basis ⟨fun i x hx => S.vertical i x hx, S.dual⟩ d hd
  obtain ⟨-, -, -, h_c_sq_bound⟩ := hDL S g (Fin r') v hS boolean_component_weight
  obtain ⟨nu, u, component_weight, h_weight_bound_12⟩ := h_c_sq_bound Empty (fun e => e.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_eval_3
  have hV2 : S.vertical_independent (G^[2] g) V := has_derivatives_monotone (hG.iterate_monotone_in_exponent_height_bounds_transfer (i :=
      1) (by norm_num) le_rfl) component_weight
  obtain ⟨-, -, hc3, -⟩ := hDL S (G^[2] g) _ V (h_intro_55 2) hV2
  have h_eval_in_a : ∀ j, S.D j ∈ Submodule.span S.K (Set.range V) := fun j =>
    (h_weight_bound_12 (S.D j)).2 ⟨fun x hx => S.vertical j x hx, fun m => m.elim⟩
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun S.K).1 (h_eval_in_a j)
  have h_valuation_conditions : ∀ j a, bounded_dependence_with_constant (G^[3] g) S.y (cf j a) := fun j a => by
    rw [← hsucc]; exact hc3 (cf j) (fun i => by rw [hcf j]; exact h_bounded_dep_6 j i) a
  obtain ⟨-, h_prop_3, -, -⟩ := hDL S (G^[2] g) _ v (h_intro_55 2) global_presentation_existence_conjecture_trivial
  obtain ⟨-, h_dl_bound, -, -⟩ := hDL S (G^[2] g) _ S.D (h_intro_55 2) h_indep_embedding
  have hf2 : ∀ i, bounded_dependence_with_constant (G^[2] g) S.y (f i) := fun i => up (Nat.zero_le 2) (h_aeval_ne_zero_2 i).1
  have bounded_shift_3 : ∀ i, bounded_dependence_with_constant (G^[2] g) S.y (γ i) := fun i => up (Nat.zero_le 2) (h_aeval_ne_zero_2 i).2
  have hvf : ∀ a i, bounded_dependence_with_constant (G^[3] g) S.y (v a (f i)) := fun a i =>
      by rw [← hsucc]; exact h_prop_3 a _ (hf2 i)
  have h_val_ne_zero_2 : ∀ a i, bounded_dependence_with_constant (G^[3] g) S.y (v a (γ i)) := fun a i =>
      by rw [← hsucc]; exact h_prop_3 a _ (bounded_shift_3 i)
  have hDf : ∀ j i, bounded_dependence_with_constant (G^[3] g) S.y (S.D j (f i)) := fun j i => by
    rw [← hsucc]; exact h_dl_bound j _ (hf2 i)
  have bounded_dependence_2 : ∀ j i, bounded_dependence_with_constant (G^[3] g) S.y (S.D j (γ i)) := fun j i => by
    rw [← hsucc]; exact h_dl_bound j _ (bounded_shift_3 i)
  have hq : ∀ (d : Derivation ℚ S.K S.K) i, bounded_dependence_with_constant (G^[3] g) S.y (d (f i)) →
      bounded_dependence_with_constant (G^[5] g) S.y (d (f i) / f i) := fun d i h => div' h (up (by norm_num) (hf2 i))
  have h_derivation_valuation : ∀ d : Derivation ℚ S.K S.K, (∀ i, bounded_dependence_with_constant (G^[3] g) S.y (d (f i))) →
      bounded_dependence_with_constant (G^[7] g) S.y (log_deriv_pairing f γ d) := fun d h =>
    sum' (fun i => γ i * (d (f i) / f i)) (by norm_num) hn fun i =>
        mul' (up (by norm_num) (bounded_shift_3 i)) (hq d i (h i))
  have h_deriv_bound_3 : ∀ j a, bounded_dependence_with_constant (G^[9] g) S.y (commutator_pairing f γ (S.D j) (v a)) := fun j a =>
    sum' (fun i => v a (γ i) * (S.D j (f i) / f i) - S.D j (γ i) *
        (v a (f i) / f i)) (by norm_num) hn fun i =>
      sub' (mul' (up (by norm_num) (h_val_ne_zero_2 a i)) (hq _ i (hDf j i))) (mul' (up (by norm_num) (bounded_dependence_2 j i))
          (hq _ i (hvf a i)))
  obtain ⟨orbit_boundedness, hBD⟩ : ∃ orbit_boundedness : Fin S.s → Fin r' → S.K, ∀ j a,
      orbit_boundedness j a = commutator_pairing f γ (S.D j) (v a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_submodule_expr, h_fin_map_exists⟩ : ∃ h_submodule_expr : Fin nu → Fin S.s → S.K, ∀ k j, h_submodule_expr k j = cf j (.inr k) := ⟨_,
      fun _ _ => rfl⟩
  obtain ⟨log_deriv_fn, log_deriv_witness⟩ : ∃ log_deriv_fn : Fin S.s → S.K, ∀ j, log_deriv_fn j = log_deriv_pairing f γ (S.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨coeff_map_3, h_witness_42⟩ : ∃ coeff_map_3 : Fin r' × Fin r' → Fin S.s → S.K, ∀ p j,
      coeff_map_3 p j = orbit_boundedness j p.1 * log_deriv_pairing f γ (v p.2) - orbit_boundedness j p.2 * log_deriv_pairing f γ (v p.1) := ⟨_, fun _ _ =>
          rfl⟩
  have h_w_bound_4 : ∀ k j, bounded_dependence_with_constant (G^[12] g) S.y (h_submodule_expr k j) := fun k j => by
    rw [h_fin_map_exists]; exact up (by norm_num) (h_valuation_conditions j _)
  have valuation_geometric_cond : ∀ j, bounded_dependence_with_constant (G^[12] g) S.y (log_deriv_fn j) := fun j => by
    rw [log_deriv_witness]; exact up (by norm_num) (h_derivation_valuation _ (hDf j))
  have h_twenty_over_r_lt_a : ∀ p j, bounded_dependence_with_constant (G^[12] g) S.y (coeff_map_3 p j) := fun p j => by
    rw [h_witness_42, hBD, hBD]
    exact sub' (mul' (h_deriv_bound_3 j p.1) (up (by norm_num) (h_derivation_valuation _ (hvf p.2))))
      (mul' (h_deriv_bound_3 j p.2) (up (by norm_num) (h_derivation_valuation _ (hvf p.1))))

  have h_derivation_expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      d = ∑ a, (∑ j, cf j a * d (S.T j)) • V a := fun d hd => by
    conv_lhs => rw [expand d hd]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have d_vanishes_on_s : ∀ d ∈ W, ∀ x ∈ S.κ, d x = 0 := fun d hd =>
    ((h_weight_bound_12 d).1 (Submodule.span_mono
      (Set.range_subset_iff.2 fun a => ⟨Sum.inl a, rfl⟩ : Set.range v ⊆ Set.range V) hd)).1
  have replace_form_fixed : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ W ↔ ∀ k, ∑ j, h_submodule_expr k j * d (S.T j) = 0) := by
    intro d hd
    simp only [h_fin_map_exists]
    constructor
    · intro hW k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (S.T j)) - Sum.elim c 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_derivation_expand d hd, Fintype.sum_sum_type]
        simp [h_eval_3, hc]
      have := Fintype.linearIndependent_iff.1 component_weight.2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_derivation_expand d hd, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
      simp [h]
  have h_log_deriv_2 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      log_deriv_pairing f γ d = ∑ j, log_deriv_fn j * d (S.T j) := by
    intro d hd
    conv_lhs => rw [expand d hd]
    rw [← composed_pairing_eq_wronskian, map_sum]
    simp only [map_smul, composed_pairing_eq_wronskian, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [log_deriv_witness, mul_comm]
  have wronskian_derivation_2 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a,
      bilinear_wronskian_form f γ d (v a) = ∑ j, orbit_boundedness j a * d (S.T j) := by
    intro d hd a
    conv_lhs => rw [expand d hd]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, symm_lie_bracket_wronskian, hBD, mul_comm]
  have log_deriv_linear : ∀ c : Fin r' → S.K, log_deriv_pairing f γ (∑ a, c a • v a) = ∑ a, c a * log_deriv_pairing f γ (v a) :=
      fun c => by
    rw [← composed_pairing_eq_wronskian, map_sum]
    simp only [map_smul, composed_pairing_eq_wronskian, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := h_gamma_bound_3
  obtain ⟨w₀, h_surj_preimage, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_log_deriv_eq_one : log_deriv_pairing f γ w₀ = 1 := by
    simp only [log_deriv_pairing, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ a, log_deriv_pairing f γ (v a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 h_surj_preimage
    rw [← hc, log_deriv_linear] at h_log_deriv_eq_one
    simp [hcon] at h_log_deriv_eq_one
  have sum_g_t_eq : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a b,
      ∑ j, coeff_map_3 (a, b) j * d (S.T j) =
        bilinear_wronskian_form f γ d (v a) * log_deriv_pairing f γ (v b) - bilinear_wronskian_form f γ d (v b) * log_deriv_pairing f γ (v a) :=
            by
    intro d hd a b
    rw [wronskian_derivation_2 d hd a, wronskian_derivation_2 d hd b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_witness_42]; ring
  have delta_bound_hypothesis : ∀ d ∈ kernel_submodule_lie_bracket_wronskian W f γ, ((∀ x ∈ kernel_submodule_lie_bracket_wronskian W f γ, bilinear_wronskian_form f γ d x = 0) ↔
      ∀ a b, bilinear_wronskian_form f γ d (v a) * log_deriv_pairing f γ (v b) - bilinear_wronskian_form f γ d (v b) *
          log_deriv_pairing f γ (v a) = 0) := by
    intro d _
    constructor
    · intro h a b
      have hx : log_deriv_pairing f γ (v b) • v a - log_deriv_pairing f γ (v a) • v b ∈ kernel_submodule_lie_bracket_wronskian W f γ := by
        refine mem_kernel_submodule_iff.2 ⟨W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)), ?_⟩
        rw [← composed_pairing_eq_wronskian, map_sub, map_smul, map_smul, composed_pairing_eq_wronskian, composed_pairing_eq_wronskian,
            smul_eq_mul,
          smul_eq_mul]
        ring
      have := h _ hx
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    · intro h x hx
      obtain ⟨hxW, hx0⟩ := mem_kernel_submodule_iff.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hxW
      rw [log_deriv_linear] at hx0
      have key : log_deriv_pairing f γ (v a₀) * bilinear_wronskian_form f γ d (∑ a, c a • v a) = 0 := by
        rw [map_sum, Finset.mul_sum]
        calc ∑ a, log_deriv_pairing f γ (v a₀) * bilinear_wronskian_form f γ d (c a • v a)
            = ∑ a, bilinear_wronskian_form f γ d (v a₀) * (c a * log_deriv_pairing f γ (v a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [map_smul, smul_eq_mul]
                linear_combination c a * h a a₀
          _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
      exact (mul_eq_zero.1 key).resolve_left ha₀
  have h_char_eq : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → (d ∈ kernel_submodule_lie_bracket_wronskian W f γ ↔
      (∀ k, ∑ j, h_submodule_expr k j * d (S.T j) = 0) ∧ ∑ j, log_deriv_fn j * d (S.T j) = 0) := fun d hd => by
    rw [mem_kernel_submodule_iff, replace_form_fixed d hd, h_log_deriv_2 d hd]
  have valuation_ring_char : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f γ) (bilinear_wronskian_form f γ) ↔ ((∀ k, ∑ j, h_submodule_expr k j * d (S.T j) = 0) ∧
        ∑ j, log_deriv_fn j * d (S.T j) = 0) ∧ ∀ p, ∑ j, coeff_map_3 p j * d (S.T j) = 0) := fun d hd => by
    rw [orthogonal_complement_in_submodule_mem_iff, ← h_char_eq d hd]
    constructor
    · rintro ⟨hH, h⟩
      exact ⟨hH, fun ⟨a, b⟩ => by rw [sum_g_t_eq d hd]; exact (delta_bound_hypothesis d hH).1 h a b⟩
    · rintro ⟨hH, h⟩
      exact ⟨hH, (delta_bound_hypothesis d hH).2 fun a b => by rw [← sum_g_t_eq d hd]; exact h (a, b)⟩

  obtain ⟨-, -, -, d_const_ge_four⟩ := hDL S (G^[12] g) (Fin 0) (fun a => a.elim0) (h_intro_55 12)
    ⟨fun a => a.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
  obtain ⟨nR, constant_times_variable, h_bound_exists, span_eq_2⟩ := d_const_ge_four ((Fin nu ⊕ Unit) ⊕ (Fin r' × Fin r'))
    (Sum.elim (Sum.elim h_submodule_expr fun _ => log_deriv_fn) coeff_map_3)
    (by rintro ((k | _) | p) i; exacts [h_w_bound_4 k i, valuation_geometric_cond i, h_twenty_over_r_lt_a p i]) (fun _ a => a.elim0)
  have support_subset_2 : Submodule.span S.K (Set.range constant_times_variable) = orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f γ) (bilinear_wronskian_form f γ) := by
    have hr : Set.range (Sum.elim (fun a : Fin 0 => a.elim0) constant_times_variable) = Set.range constant_times_variable := by
      rw [Set.Sum.elim_range]
      simp
    ext d
    rw [← hr, span_eq_2]
    constructor
    · rintro ⟨hd, h⟩
      exact (valuation_ring_char d hd).2 ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · intro hd
      have h_forall_k_j : ∀ x ∈ S.κ, d x = 0 := d_vanishes_on_s d (mem_kernel_submodule_iff.1 (orthogonal_complement_in_submodule_mem_iff.1 hd).1).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (valuation_ring_char d h_forall_k_j).1 hd
      exact ⟨h_forall_k_j, by rintro ((k | _) | p); exacts [h1 k, h2, h3 p]⟩
  have h_u_in_r : S.vertical_independent (G^[13] g) constant_times_variable := by
    have hli : LinearIndependent S.K constant_times_variable := by
      have := (linearIndependent_sum.1 h_bound_exists.2.1).2.1
      rwa [Sum.elim_comp_inr] at this
    have : S.vertical_independent (G (G^[12] g)) constant_times_variable := ⟨fun a => h_bound_exists.1 (.inr a), hli, fun a i =>
        h_bound_exists.2.2 (.inr a) i⟩
    rwa [hsucc] at this
  have const_var_in_orth_comp : ∀ a, constant_times_variable a ∈ orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f γ) (bilinear_wronskian_form f γ) := fun a =>
    support_subset_2 ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨-, -, -, dl_result⟩ := hDL S (G^[13] g) _ constant_times_variable (h_intro_55 13) h_u_in_r
  obtain ⟨indexed_case, h, h_case_bound, h_cost⟩ := dl_result (Fin nu ⊕ Unit) (Sum.elim h_submodule_expr fun _ => log_deriv_fn)
    (by rintro (k | _) i; exacts [up (by norm_num) (h_w_bound_4 k i), up (by norm_num) (valuation_geometric_cond i)])
    (by
      intro m a
      have := (h_char_eq (constant_times_variable a) (h_u_in_r.1 a)).1 (orthogonal_complement_in_submodule_mem_iff.1 (const_var_in_orth_comp a)).1
      rcases m with k | _
      exacts [this.1 k, this.2])
  have span_range_eq_h : Submodule.span S.K (Set.range (Sum.elim constant_times_variable h)) = kernel_submodule_lie_bracket_wronskian W f γ := by
    ext d
    rw [h_cost]
    constructor
    · rintro ⟨hd, hm⟩
      exact (h_char_eq d hd).2 ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · intro hd
      have h_forall_k_j := d_vanishes_on_s d (mem_kernel_submodule_iff.1 hd).1
      obtain ⟨h1, h2⟩ := (h_char_eq d h_forall_k_j).1 hd
      exact ⟨h_forall_k_j, by rintro (k | _); exacts [h1 k, h2]⟩
  have hF0 : S.vertical_independent (G^[14] g) (Sum.elim constant_times_variable h) := by
    rwa [hsucc] at h_case_bound
  have in_ker : ∀ x, Sum.elim constant_times_variable h x ∈ kernel_submodule_lie_bracket_wronskian W f γ := fun x =>
      span_range_eq_h ▸ Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨-, -, -, h_iterate⟩ := hDL S (G^[14] g) _ (Sum.elim constant_times_variable h) (h_intro_55 14) hF0
  obtain ⟨ne, e, h_ne_condition, obtain_ne_e⟩ := h_iterate (Fin nu) h_submodule_expr (fun k i => up (by norm_num) (h_w_bound_4 k i))
    (fun k x => (replace_form_fixed _ (hF0.1 x)).1 (mem_kernel_submodule_iff.1 (in_ker x)).1 k)
  have h_irreducible_dim3 : Submodule.span S.K (Set.range (Sum.elim (Sum.elim constant_times_variable h) e)) = W := by
    ext d
    rw [obtain_ne_e]
    exact ⟨fun ⟨hd, hm⟩ => (replace_form_fixed d hd).2 hm, fun hd => ⟨d_vanishes_on_s d hd, (replace_form_fixed d (d_vanishes_on_s d hd)).1 hd⟩⟩
  have kernel_span_disjoint : Disjoint (kernel_submodule_lie_bracket_wronskian W f γ) (Submodule.span S.K (Set.range e)) := by
    have := (linearIndependent_sum.1 h_ne_condition.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, span_range_eq_h] at this
  have homogeneous_submodule : LinearIndependent S.K e := by
    have := (linearIndependent_sum.1 h_ne_condition.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  have euler_eval_in_span : ∀ k, e k ∈ W := fun k => h_irreducible_dim3 ▸ Submodule.subset_span ⟨.inr k, rfl⟩
  have hne1 : ne ≤ 1 := by
    let φ : (Fin ne → S.K) →ₗ[S.K] S.K := composed_pairing_map f γ ∘ₗ Fintype.linearCombination S.K e
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro t ht
      have hmem : ∑ k, t k • e k ∈ kernel_submodule_lie_bracket_wronskian W f γ :=
        mem_kernel_submodule_iff.2 ⟨W.sum_mem fun k _ => W.smul_mem _ (euler_eval_in_span k), by
          rw [← composed_pairing_eq_wronskian]; exact ht⟩
      have tau_maps_into_o : ∑ k, t k • e k ∈ Submodule.span S.K (Set.range e) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact funext (Fintype.linearIndependent_iff.1 homogeneous_submodule t
          (Submodule.disjoint_def.1 kernel_span_disjoint _ hmem tau_maps_into_o))
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  have h_measure_bound : ne ≠ 0 := by
    rintro rfl
    have hr : Set.range (Sum.elim (Sum.elim constant_times_variable h) e) = Set.range (Sum.elim constant_times_variable h) := by
      rw [Set.Sum.elim_range (Sum.elim constant_times_variable h) e]
      simp
    have w_in_kernel : w₀ ∈ kernel_submodule_lie_bracket_wronskian W f γ := by
      rw [← span_range_eq_h, ← hr, h_irreducible_dim3]
      exact h_surj_preimage
    rw [(mem_kernel_submodule_iff.1 w_in_kernel).2] at h_log_deriv_eq_one
    exact zero_ne_one h_log_deriv_eq_one
  obtain rfl : ne = 1 := by omega
  let b : (Fin nR ⊕ Fin indexed_case) ⊕ Unit → Derivation ℚ S.K S.K := Sum.elim (Sum.elim constant_times_variable h) fun _ => e 0
  have h_b_eq_sum_elim : b = Sum.elim (Sum.elim constant_times_variable h) e ∘ Sum.map id (fun _ => (0 : Fin 1)) := by
    funext x
    rcases x with x | _ <;> rfl
  have h_next_component : Function.Injective (Sum.map id (fun _ : Unit =>
      (0 : Fin 1)) : (Fin nR ⊕ Fin indexed_case) ⊕ Unit → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
  have admissible_data_cond : S.vertical_independent (G^[15] g) b := by
    have : S.vertical_independent (G (G^[14] g)) b := by
      rw [h_b_eq_sum_elim]
      exact ⟨fun x => h_ne_condition.1 _, h_ne_condition.2.1.comp _ h_next_component, fun x i => h_ne_condition.2.2 _ i⟩
    rwa [hsucc] at this
  have hrange : Set.range b = Set.range (Sum.elim (Sum.elim constant_times_variable h) e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | _
      exacts [⟨.inl y, rfl⟩, ⟨.inr 0, rfl⟩]
    · rintro ⟨y, rfl⟩
      rcases y with y | k
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr (), by rw [Subsingleton.elim k 0]; rfl⟩
  obtain ⟨-, h_radical_dim_bound⟩ := radical_finite_dim_bound hi₀ hsurj hinj
  have h_charpoly_eval : Submodule.span S.K (Set.range h) ≤ kernel_submodule_lie_bracket_wronskian W f γ :=
    span_range_eq_h ▸ Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)
  obtain ⟨-, h_submodule_dim⟩ := submodule_dim_bound hi₀ hinj h_charpoly_eval
  have linear_indep : LinearIndependent S.K h := by
    have := (linearIndependent_sum.1 h_case_bound.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  rw [← support_subset_2, finrank_span_eq_card h_u_in_r.2.1, Fintype.card_fin, Fintype.card_fin] at h_radical_dim_bound
  rw [finrank_span_eq_card linear_indep, Fintype.card_fin, Fintype.card_fin] at h_submodule_dim
  have disjoint_orthogonal_complement : Disjoint (orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f γ) (bilinear_wronskian_form f γ)) (Submodule.span S.K
      (Set.range h)) := by
    have := (linearIndependent_sum.1 h_case_bound.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, support_subset_2] at this
  have h_submodule_bound_2 : kernel_submodule_lie_bracket_wronskian W f γ ≤
      orthogonal_complement_in_submodule (kernel_submodule_lie_bracket_wronskian W f γ) (bilinear_wronskian_form f γ) ⊔ Submodule.span S.K (Set.range h) := by
    intro x hx
    rw [← span_range_eq_h, Set.Sum.elim_range, Submodule.span_union, support_subset_2] at hx
    exact hx
  have he0 : log_deriv_pairing f γ (e 0) ≠ 0 := fun h0 =>
    homogeneous_submodule.ne_zero 0 (Submodule.disjoint_def.1 kernel_span_disjoint _ (mem_kernel_submodule_iff.2 ⟨euler_eval_in_span 0, h0⟩)
      (Submodule.subset_span ⟨0, rfl⟩))
  refine ⟨nR, indexed_case, b, h_radical_dim_bound, h_submodule_dim, has_derivatives_monotone ?_ admissible_data_cond, ?_, ?_, ?_, he0, ?_, ?_⟩
  · exact (hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num : 15 ≤ 99) le_rfl).trans (hL.2 g)
  · rw [hrange, h_irreducible_dim3]
  · show lie_subalgebra_adelic_transcendence_setup (Submodule.span S.K (Set.range constant_times_variable))
    rw [support_subset_2]
    exact quotient_is_lie_ideal log_height_bound_4 hinv
  · intro x
    exact (mem_kernel_submodule_iff.1 (in_ker x)).2
  · intro a x
    exact (bracket_eval_on_kernel log_height_bound_4 (orthogonal_complement_in_submodule_mem_iff.1 (const_var_in_orth_comp a)).1 (in_ker x)).trans
      ((orthogonal_complement_in_submodule_mem_iff.1 (const_var_in_orth_comp a)).2 _ (in_ker x))
  · exact complement_det_nonzero log_height_bound_4 h_charpoly_eval disjoint_orthogonal_complement h_submodule_bound_2 linear_indep rfl

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
