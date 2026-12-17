import Proofs.prime_pullback_transcendence
import Proofs.antisym_commutator_jacobian
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial hiding funext
open IntermediateField E291425
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta alg_indep_cardinal_bound transcendence_degree_le_cardinal_reduction_valuation_roth)
open height_chain_conjectures.frame_data_structures (Lift torus_embedding_data good_matrix_predicate opt orbit_set_is_closed)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

theorem alg_indep_homogeneous_clear_denominators (hx : AlgebraicIndependent κ x) (a b : τ → hermitian_complex_structure κ 2) (m : τ → ℕ)
    (h : ∀ i, (a i).IsHomogeneous (m i) ∧ (b i).IsHomogeneous (m i) ∧ b i ≠ 0) (P : MvPolynomial τ κ) :
    ∃ (N D : hermitian_complex_structure κ 2) (n : ℕ), N.IsHomogeneous n ∧ D.IsHomogeneous n ∧ D ≠ 0 ∧
      aeval (fun i => aeval x (a i) / aeval x (b i)) P * aeval x D = aeval x N ∧
      ∀ y, eval y D ≠ 0 → eval (fun i => eval y (a i) / eval y (b i)) P * eval y D = eval y N := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, one_ne_zero, by simp, by simp⟩
  | add P Q p q =>
    obtain ⟨N, D, n, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := p
    obtain ⟨N', D', n', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ := q
    refine ⟨N * D' + D * N', D * D', n + n', (a1.mul box_scalar_multiple).add (a2.mul box_power), a2.mul box_scalar_multiple, mul_ne_zero a3 card_le_two_pow_threshold, ?_, fun y z => ?_⟩
    · simp only [map_add, map_mul, ← a_le_t_minus_invR_times_J_with_Q, ← complex_expression_le_bound]; ring
    · rw [map_mul] at z
      simp only [map_add, map_mul, ← iterated_double_bound_ackermann_five y (left_ne_zero_of_mul z), ← bound_le_two_pow_threshold y (right_ne_zero_of_mul z)]; ring
  | mul_X P i p =>
    obtain ⟨N, D, n, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := p
    refine ⟨N * a i, D * b i, n + m i, a1.mul (h i).1, a2.mul (h i).2.1, mul_ne_zero a3 (h i).2.2, ?_, fun y z => ?_⟩
    · rw [map_mul, map_mul, map_mul, aeval_X, mul_mul_mul_comm, a_le_t_minus_invR_times_J_with_Q, div_mul_cancel₀ _ ((map_ne_zero_iff _ hx).2 (h i).2.2)]
    · rw [map_mul] at z
      rw [map_mul, map_mul, map_mul, eval_X, mul_mul_mul_comm, iterated_double_bound_ackermann_five y (left_ne_zero_of_mul z),
        div_mul_cancel₀ _ (right_ne_zero_of_mul z)]
theorem neg_exponent_from_prime_divisibility (hx : AlgebraicIndependent κ x) (a b E : Fin 3 → hermitian_complex_structure κ 2) (h0 : ∀ i, a i ≠ 0 ∧ Prime (E i) ∧ E i ∣ a i)
    (h : ∀ i j, (E i ∣ a j → i = j) ∧ ¬ E i ∣ b j) (n : Fin 3 → ℤ) (c : κ)
    (e : ∏ i, (aeval x (a i) / aeval x (b i)) ^ n i = algebraMap κ Ω c) (i) : n i ≤ 0 := not_lt.1 fun p => by
  have a0 : ∀ i, aeval x (a i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 (h0 i).1
  have index_three : ∀ i, aeval x (b i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 fun z => (h i i).2 (z ▸ dvd_zero _)
  have c0 : c ≠ 0 := (map_ne_zero (algebraMap κ Ω)).1
    (e ▸ Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (div_ne_zero (a0 j) (index_three j)))
  have : ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat = C c * ∏ j, a j ^ (-n j).toNat * b j ^ (n j).toNat := hx (by
    rw [map_mul, aeval_C, ← e, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := a0 j
    have := index_three j
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (n j), zpow_sub₀ (div_ne_zero (a0 j) (index_three j)), Int.toNat_sub_toNat_neg]
    simp only [map_mul, map_pow, zpow_natCast, div_pow]
    field_simp)
  have d1 : E i ∣ ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat :=
    ((dvd_pow (h0 i).2.2 (by omega : (n i).toNat ≠ 0)).mul_right _).trans
      (Finset.dvd_prod_of_mem (fun j => a j ^ (n j).toNat * b j ^ (-n j).toNat) (Finset.mem_univ i))
  rw [this] at d1
  obtain ⟨j, -, hj⟩ := ((h0 i).2.1.dvd_finsetProd_iff _).1 ((c0.isUnit.map C).dvd_mul_left.1 d1)
  have hj := ((h0 i).2.1.dvd_or_dvd hj).resolve_right fun z => (h i j).2 ((h0 i).2.1.dvd_of_dvd_pow z)
  obtain rfl := (h i j).1 ((h0 i).2.1.dvd_of_dvd_pow hj)
  rw [show (-n i).toNat = 0 by omega, pow_zero] at hj
  exact (h0 i).2.1.not_dvd_one hj
theorem infinite_distinct_primes_with_property {p : hermitian_complex_structure κ 2 → Prop} (h : ∀ G, G ≠ 0 → ∃ E, Prime E ∧ p E ∧ ¬ E ∣ G) :
    ∃ E : ℕ → hermitian_complex_structure κ 2, (∀ i, Prime (E i) ∧ p (E i)) ∧ ∀ i j, E i ∣ E j → i = j := by
  choose! iterate_99 hn using h
  let G : ℕ → hermitian_complex_structure κ 2 := fun n => (fun g => g * iterate_99 g)^[n] 1
  have s : ∀ n, G (n + 1) = G n * iterate_99 (G n) := fun n => Function.iterate_succ_apply' _ n _
  have g_at_base : ∀ n, G n ≠ 0 := fun n => by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => rw [s]; exact mul_ne_zero ih (hn _ ih).1.ne_zero
  have d : ∀ i j, i < j → ¬ iterate_99 (G j) ∣ iterate_99 (G i) := fun i j nat_log_eval z => (hn _ (g_at_base j)).2.2 (z.trans (by
    clear z
    induction j, nat_log_eval using Nat.le_induction with
    | base => rw [s]; exact dvd_mul_left _ _
    | succ j _ ih => rw [s]; exact ih.mul_right _))
  exact ⟨fun n => iterate_99 (G n), fun i => ⟨(hn _ (g_at_base i)).1, (hn _ (g_at_base i)).2.1⟩, fun i j z => le_antisymm (not_lt.1 fun c => d _ _ c z)
    (not_lt.1 fun c => d _ _ c ((hn _ (g_at_base i)).1.associated_of_dvd (hn _ (g_at_base j)).1 z).symm.dvd)⟩
theorem exists_alg_closed_extension_with_indep_trdeg2 (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (x : Fin 3 → Ω),
    AlgebraicIndependent κ x ∧ ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := by
  haveI : Algebra.IsAlgebraic (hermitian_complex_structure κ 2) (dual_basis_structure_galois_valuation_descent κ) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have := ((IsTranscendenceBasis.mvPolynomial (Fin 3) κ).algebraMap_comp (A := dual_basis_structure_galois_valuation_descent κ)).algebraMap_comp
    (A := AlgebraicClosure (dual_basis_structure_galois_valuation_descent κ))
  exact ⟨AlgebraicClosure (dual_basis_structure_galois_valuation_descent κ), inferInstance, inferInstance, inferInstance, _, this.1, this.isAlgebraic_field.1⟩
theorem pull_preserves_relation_approximation_germ_main [IsAlgClosed κ] (frobenius_composition : main_conjecture_approximation_germ_main) {f : homogeneous_injective_system κ 2} {A : hermitian_complex_structure κ 2} (p : valuation_algebraic_dependence_2 f A) : valuation_algebraic_dependence_2 f (f.pull A) :=
  ⟨(f.pull_preserves_irreducibility_and_degree p.1).1, fun E e1 e2 => by
    obtain ⟨E', c1, -, c2⟩ := (frobenius_composition.1 κ 2 f).1 E e1
    obtain ⟨q, m, field_extension_valuation_closure, existence_of_t_and_pi⟩ := p.2 E' c1 ((c2 A).1 e2)
    refine ⟨q, 0 + 1 + m, field_extension_valuation_closure, ?_⟩
    rw [homogeneous_injective_system.pow_add_morphism_pullback_composition, homogeneous_injective_system.compose_pull, homogeneous_injective_system.pow_succ_2, homogeneous_injective_system.compose_pull, homogeneous_injective_system.pow_zero_morphism_pullback_composition, homogeneous_injective_system.pull_identity_morphism_pullback_composition]
    exact (c2 _).2 existence_of_t_and_pi⟩
theorem no_indep_triple_in_trdeg2_field {T : Type} [Fintype T] (W : IntermediateField κ Ω) (h : Algebra.trdeg κ W ≤ 2) (y : T → Ω)
    (a : Fintype.card T = 3) (b : ∀ t, y t ∈ W) : ¬ AlgebraicIndependent κ y := fun z => by
  have := (alg_indep_cardinal_bound W y z fun t => isAlgebraic_algebraMap (⟨_, b t⟩ : W)).trans h
  rw [Cardinal.mk_fintype, a] at this
  norm_cast at this
theorem exists_trdeg2_subfield_containing_ratios (x0 : x 0 ≠ 0) : ∃ W : IntermediateField κ Ω, W ≤ adjoin κ (ratio_in_field x) ∧ Algebra.trdeg κ W ≤ 2 ∧
    ∀ (a b : hermitian_complex_structure κ 2) n, a.IsHomogeneous n → b.IsHomogeneous n → aeval x a / aeval x b ∈ W := by
  obtain ⟨W, hW⟩ : ∃ W, W = adjoin κ (Set.range fun i : Fin 2 => x i.succ / x 0) := ⟨_, rfl⟩
  have period_matrix_col0 : ∀ i, ((x 0)⁻¹ • x) i ∈ W := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show (x 0)⁻¹ * x 0 ∈ W
      rw [inv_mul_cancel₀ x0]
      exact W.one_mem
    · rw [hW]
      exact subset_adjoin _ _ ⟨i, div_eq_inv_mul _ _⟩
  have period_matrix_col1 : ∀ a : hermitian_complex_structure κ 2, aeval ((x 0)⁻¹ • x) a ∈ W := fun a =>
    reduction_valuation_roth.aeval_preserves_subring_reduction_valuation_roth W.toSubfield.toSubring period_matrix_col0 fun _ => W.algebraMap_mem _
  refine ⟨W, ?_, ?_, fun a b n p q => ?_⟩
  · rw [hW]
    exact adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, rfl⟩)
  · rw [hW]
    exact (transcendence_degree_le_cardinal_reduction_valuation_roth _).trans (Cardinal.mk_range_le.trans_eq (by simp))
  · rw [← mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero x0)), ← E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 p, ← E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 q]
    exact div_mem (period_matrix_col1 a) (period_matrix_col1 b)

end
end height_chain_conjectures.approximation_germ_main
