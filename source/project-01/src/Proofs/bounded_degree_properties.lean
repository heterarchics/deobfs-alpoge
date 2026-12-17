import Proofs.algebraic_independence_heights_2
import Proofs.approximation_height_transfer
import Proofs.transcendence_valuation_bound
import Proofs.galois_module_rank_bounds
import Proofs.vanishing_degree_pigeonhole
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.index_type_main
theorem bound_a_by_Q_k_x {a x : ℕ} (k : ℕ) (hk : 2 ≤ k) (h : a ≤ 65536 * ((x + 65536) * (x + 65536))) : a ≤ Q.T k x :=
  h.trans (Q.T_inequality_via_sum_indices 2 0 (Q.Le.mul .le_of_le_default ((Q.Le.le_of_le_R (Q.iterate_ge_self_approximation_growth_bounds 0 _)).mul (.le_of_le_R (Q.iterate_ge_self_approximation_growth_bounds 0 _)))))
end hilbert_function_degree_bounds.index_type_main

namespace height_chain_conjectures.K.index_type_main
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
noncomputable section

def effective_nullstellensatz_property_bounded_degree_properties (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι dual_algebraic_closure_Q)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω), Top S z → witt_ideal dual_algebraic_closure_Q z ∈ Ps) ∧ ∀ a : ι → dual_algebraic_closure_Q, is_pull_family S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a
def bounded_elimination_property (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω) (q : κ → MvPolynomial ι dual_algebraic_closure_Q), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ period_lift_condition (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ dual_algebraic_closure_Q, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def refinement_with_imaginary_split (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z → ∃ r : MvPolynomial ι dual_algebraic_closure_Q, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → dual_algebraic_closure_Q, is_pull_family S a → eval a r ≠ 0 → witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a
def bounded_transfer_property_bounded_degree_properties (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type) [Field Ω]
  [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι dual_algebraic_closure_Q), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z →
  (∀ i, polynomial_data_structure dual_algebraic_closure_Q (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ dual_algebraic_closure_Q, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def bounded_solution_count_property (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ : Fin N → Ω), 2 ≤ T →
  filtered_ring_structure_witt_verschiebung_filtration S T → period_lift_condition ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)}.encard ≤ (T ^ c : ℕ)
def degree_bounded_nonvanishing_property (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → ∃ q q' : poly_q N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → dual_algebraic_closure_Q, is_pull_family S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), period_lift_condition ξ ∧ period_lift_condition η ∧
      is_pull_family S (Sum.elim ξ η) ∧ witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b)
def degree_bound_via_field_tower (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Φ : E291425.homogeneous_injective_system dual_algebraic_closure_Q N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField dual_algebraic_closure_Q Ω), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (H_det_one Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, polynomial_data_structure dual_algebraic_closure_Q ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (H_det_one Φ η))) → (∃ l, ¬ polynomial_data_structure dual_algebraic_closure_Q ξ (H_det_one Φ η l)) → Φ.d ≤ T ^ c
def binomial_rank_bound_property (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  filtered_ring_structure_witt_verschiebung_filtration S T → Top S (Sum.elim ξ η) → period_lift_condition ξ → (∀ l, polynomial_data_structure dual_algebraic_closure_Q ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p a) ∧
      finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def homogeneous_ideal_membership_bound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

section
open MvPolynomial Module Set
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open IntermediateField (adjoin)
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem bounded_separating_polynomial_bound : refinement_with_imaginary_split (fun x => 2 * x + 2 * x) := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := separation_two_valuations (top_iff_adjoin_eq_top.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
    rw [← reduction_valuation_roth.zeta_theta_valuation_subring.transcendence_degree_comap_rename (IsScalarTower.toAlgHom dual_algebraic_closure_Q Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact step_indicator_diff_orthogonal_pair_lattice_steps hT hS (top_iff_adjoin_eq_top.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt mem_kernel_iff_aeval_zero.2 main_theorem_chain_2_main_implication_chains,
    fun a ha h => main_theorem_chain_3_main_implication_chains _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt mem_kernel_iff_aeval_zero.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (minimal_primes_card_bound hT hS s s1)⟩
theorem main_theorem_2_bounded_degree_properties : bounded_elimination_property (fun x => 2 * x) := fun ι κ _ _ => ⟨2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := alg_indep_extend_to_maximal (k := dual_algebraic_closure_Q) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (aeval_ring_hom_transcendence_composite_result.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := alg_indep_extend_to_maximal (k := dual_algebraic_closure_Q) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (alg_indep_iff_rank_eq_card.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((alg_indep_iff_rank_eq_card.1 aeval_ring_hom_transcendence_composite_result).trans (alg_indep_rank_monotone fun a => alg_indep_at_element
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ := existence_of_irreducible_defining_polynomial (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz choice_I2_lower_bound fun i => by simpa using choice_alpha_exponential_bound (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have proper_subgroup_existence : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) dual_algebraic_closure_Q,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (j_cusp_form_discriminant_decay l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f proper_subgroup_existence fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((degreeOf_le_of_dvd_algebraic_independence_heights_3 ((real_inequality_convexity (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ proper_subgroup_existence
        (e.trans (map_zero _).symm))) a).trans_eq (degreeOf_rename_avoided_var _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (two_pow_q_le_C hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (real_inequality_convexity _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩
theorem main_theorem_3_bounded_degree_properties : effective_nullstellensatz_property_bounded_degree_properties (fun x => 2 * x) := fun ι _ => ⟨2 * Fintype.card ι, le_rfl, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, minimal_primes_card_bound hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (top_iff_adjoin_eq_top.1 hz), fun a ha => by
      haveI : (witt_ideal dual_algebraic_closure_Q a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := witt_ideal dual_algebraic_closure_Q a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
      exact ⟨L, _, _, ‹_›, z, top_iff_adjoin_eq_top.2 hQ, le⟩⟩⟩
theorem main_theorem_4_bounded_degree_properties : bounded_transfer_property_bounded_degree_properties (fun x => 2 * (2 * (x + 1))) := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), le_rfl, fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 real_inequality_convexity using fun o : Option ι => norm_le_one_clears_denominator hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (two_pow_q_le_C hT _))
  have h : ∀ o : Option ι, lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((aeval_bounded_by_degree_algebraic_independence_heights_3 _ le_rfl).mul (real_inequality_convexity o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem solution_count_bound_2N : bounded_solution_count_property (fun N => N + N) := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), (by simp), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (main_assembly (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨alg_indep_at_element ξ, h.2⟩⟩⟩
theorem nonvanishing_bound_4Nplus4N : degree_bounded_nonvanishing_property (fun N => 4 * (N + N)) := fun N => by
  obtain ⟨c, hcb, hc⟩ := main_theorem_2_bounded_degree_properties (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : poly_q N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : poly_q N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
      simp only [mem_kernel_iff_aeval_zero, aeval_rename]
      by_cases i : period_lift_condition (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (top_iff_adjoin_eq_top.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => field_extension_valuation_closure Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => existence_of_t_and_pi Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => ev_negation_identity Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (minimal_primes_card_bound hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := key .inl
  obtain ⟨q', h_q_exists_2, h_q_prime_prop, h_q_prime_2⟩ := key .inr
  refine ⟨q, q', field_extension_valuation_closure, h_q_exists_2, existence_of_t_and_pi, h_q_prime_prop, fun a b h ha hb => ?_⟩
  haveI : (witt_ideal dual_algebraic_closure_Q (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := witt_ideal dual_algebraic_closure_Q (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => ev_negation_identity _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => h_q_prime_2 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := mem_kernel_iff_aeval_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_kernel_iff_aeval_zero, aeval_rename]
  · have := mem_kernel_iff_aeval_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_kernel_iff_aeval_zero, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(top_iff_adjoin_eq_top.2 hQ).1, le⟩
end

section
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω]
theorem field_tower_degree_bound : degree_bound_via_field_tower (fun N => (2 * (2 * (N + N + 1)) + 1) * (N + N)) := fun N => by
  classical
  obtain ⟨c, hcb, int⟩ := main_theorem_4_bounded_degree_properties (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; exact Nat.mul_le_mul_right _ (by omega)), fun T S Φ Ω _ _ _ ξ η E h d n t m al membership_predicate_from_set_family ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.primrec_fst_of_tuple (cons_one_prefix η) i = cons_one_prefix (H_det_one Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have substitution_preserves_property : range (H_det_one Φ η) ⊆ epsilon_closure (range η) := range_subset_iff.2 fun l => adjoin_subset_integral_closure
    (coefficient_mem_intermediate_field (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize H_det_one Φ η = ζ at t membership_predicate_from_set_family h₀ fr substitution_preserves_property
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ epsilon_closure (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (mem_closure_iff_algebraic.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ epsilon_closure (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (subset_alg_indep_closure _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ epsilon_closure (E ∪ ζ '' A) := not_forall.1 fun k => hl (closure_monotone_via_subset (union_subset
    (fun x hx => val_mono_of_divides subset_union_left (mem_closure_iff_algebraic.2 (al x hx))) (subset_union_right.trans (subset_alg_indep_closure _)))
      (closure_monotone_via_subset (range_subset_iff.2 k) (substitution_preserves_property (mem_range_self l))))
  have hx : Transcendental (adjoin dual_algebraic_closure_Q (E ∪ ζ '' A)) (η s) := fun k =>
    hs (mem_closure_iff_algebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have E_in_algebra : E ≤ adjoin dual_algebraic_closure_Q (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ epsilon_closure (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin dual_algebraic_closure_Q (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (subset_alg_indep_closure _)) (h1.trans (val_mono_of_divides (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (E_in_algebra (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin dual_algebraic_closure_Q (E ∪ ζ '' A) = κ at hx E_in_algebra e2
  obtain ⟨r, -, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := int T S Ω _ e 1 h d t (fun i => mem_closure_iff_algebraic.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have norm_quotient_bound : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at norm_quotient_bound D1 D2
  haveI : IsScalarTower dual_algebraic_closure_Q (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finite_dimensional_bound_over_subfield norm_quotient_bound (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => mem_closure_iff_algebraic.1 (closure_monotone_via_subset (range_subset_iff.2 fun a => mem_closure_iff_algebraic.2 (IsAlgebraic.of_pow norm_quotient_bound (mem_closure_iff_algebraic.1
      (subset_alg_indep_closure _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (transcendental_relative_finite_rank_bound (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over dual_algebraic_closure_Q O := fun a => hO (algebraMap dual_algebraic_closure_Q κ a)
    have v1 : max 1 (value_group_of_family O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine le_cubic_bound Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (cons_one_prefix ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [cons_one_prefix] using zmod4_eval_ring_hom O o
    · exact real_inequality_convexity (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have substitution_preserves_property : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars dual_algebraic_closure_Q := fun i => (IntermediateField.mem_restrictScalars dual_algebraic_closure_Q).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at substitution_preserves_property
    have h_eta_in_o : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars dual_algebraic_closure_Q := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, E_in_algebra hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => substitution_preserves_property (.inr a))) (membership_predicate_from_set_family i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField dual_algebraic_closure_Q Ω)
        (div_mem (aeval_in_subring_valuation_bounds_and_evaluation (fun a => substitution_preserves_property (e a)) r) (by rw [den, ← eval_as_cons]; exact aeval_in_subring_valuation_bounds_and_evaluation h_eta_in_o _)) (pow_mem (h_eta_in_o s) _))) hx
theorem rank_bound_explicit : binomial_rank_bound_property (fun N => 2 * (2 * (N + N + 1)) + (N + N)) := fun N => by
  obtain ⟨c, hcb, int⟩ := main_theorem_4_bounded_degree_properties (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S Ω' _ _ index_map_x η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[dual_algebraic_closure_Q] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q index_map_x η' p q) = finrank dual_algebraic_closure_Q (polarization_compatibility_structure dual_algebraic_closure_Q (φ ∘ index_map_x) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule dual_algebraic_closure_Q Ω => finrank dual_algebraic_closure_Q U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [aeval_composition_aeval_homogeneous_representation, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, polynomial_data_structure dual_algebraic_closure_Q (φ ∘ index_map_x) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ index_map_x = ξ at t i al
  generalize φ ∘ η' = η at t al
  have h_is_algebraic_12 : ∀ s, polynomial_data_structure dual_algebraic_closure_Q ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [alg_indep_at_element ξ l, al l]
  obtain ⟨r, r1, r2, real_inequality_convexity, -⟩ := int T S Ω _ Sum.inl 1 h d t h_is_algebraic_12 (by simp) (by simp)
  obtain ⟨f1, f2⟩ := finite_dimensional_bound_over_subfield (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact h_is_algebraic_12) (adjoin dual_algebraic_closure_Q (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin dual_algebraic_closure_Q (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (threshold_count ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := module_rank_upper_lower_bound (η := η) i r1 r2 (fun l => real_inequality_convexity (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := submodule_power_mul h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith
end
end
end height_chain_conjectures.K.index_type_main

namespace height_chain_conjectures.X.index_type_main
open MvPolynomial Module Finset
open NumberField Height height_chain_conjectures.K
variable {K : Type} [Field K] {N s : ℕ}
noncomputable section
theorem ideal_membership_bound_3Nplus3 : height_chain_conjectures.K.index_type_main.homogeneous_ideal_membership_bound (fun N => 3 * (N + 1)) := fun N => ⟨3 * (N + 1), le_rfl, fun K _ _ s F hs h1 h2 m G hm hG => growack_properties_imply_nullstellensatz_bound ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [lower_half_digit, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩
end
end height_chain_conjectures.X.index_type_main

namespace height_chain_conjectures.K.index_type_main
open height_chain_conjectures.X.index_type_main
theorem separating_polynomial_property_holds : separating_polynomial_property_algebraic_independence_heights_3 := fun ι _ =>
  (bounded_separating_polynomial_bound ι).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem nonvanishing_witness_property_holds : nonvanishing_witness_property := fun ι κ _ _ =>
  (main_theorem_2_bounded_degree_properties ι κ).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem bounded_ideal_membership_result : bounded_ideal_membership_property_algebraic_independence_heights_3 := fun ι _ =>
  (main_theorem_3_bounded_degree_properties ι).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem division_witness_result : division_witness_property := fun ι κ _ _ =>
  (main_theorem_4_bounded_degree_properties ι κ).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem fiber_encard_bound_result : fiber_encard_bound_property := fun N =>
  (solution_count_bound_2N N).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem bivariate_witness_result : bivariate_witness_property := fun N =>
  (nonvanishing_bound_4Nplus4N N).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem finite_dimensional_main_statement : main_statement_finite_dimensional := fun N =>
  (field_tower_degree_bound N).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem finrank_growth_bound_result : finrank_growth_bound_property := fun N =>
  (rank_bound_explicit N).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem homogeneous_decomposition_result : homogeneous_decomposition_property_algebraic_independence_heights_3 := fun N =>
  (ideal_membership_bound_3Nplus3 N).imp fun c h => ⟨h.1.trans (hilbert_function_degree_bounds.index_type_main.bound_a_by_Q_k_x 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
end height_chain_conjectures.K.index_type_main
