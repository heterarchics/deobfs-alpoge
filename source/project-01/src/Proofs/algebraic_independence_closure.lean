import Proofs.coeff_subring_degree_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {E : IntermediateField ℚ dual_algebraic_closure_Q}
def epsilon_closure (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid dual_algebraic_closure_Q Ω).closure s
theorem mem_closure_iff_algebraic {s : Set Ω} {a : Ω} : a ∈ epsilon_closure s ↔ IsAlgebraic (Algebra.adjoin dual_algebraic_closure_Q s) a := by
  rw [epsilon_closure, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem subset_alg_indep_closure (s : Set Ω) : s ⊆ epsilon_closure s := Matroid.subset_closure _ _ (subset_univ _)
theorem closure_monotone_via_subset {s t : Set Ω} (h : s ⊆ epsilon_closure t) : epsilon_closure s ⊆ epsilon_closure t := Matroid.closure_subset_closure_of_subset_closure h
theorem val_mono_of_divides {s t : Set Ω} (h : s ⊆ t) : epsilon_closure s ⊆ epsilon_closure t := closure_monotone_via_subset (h.trans (subset_alg_indep_closure t))
theorem adjoin_subset_integral_closure {s : Set Ω} {a : Ω} (h : a ∈ IntermediateField.adjoin dual_algebraic_closure_Q s) : a ∈ epsilon_closure s :=
  mem_closure_iff_algebraic.2 (IntermediateField.isAlgebraic_adjoin_iff.1
    (isAlgebraic_algebraMap (⟨a, h⟩ : IntermediateField.adjoin dual_algebraic_closure_Q s)))
theorem degree_monotone_in_range {z : ι → Ω} {z' : κ → Ω} (h : range z ⊆ epsilon_closure (range z')) : rank_in_subset dual_algebraic_closure_Q z ≤ rank_in_subset dual_algebraic_closure_Q z' :=
  (Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)
theorem encode_list_le_top [Fintype ι] (z : ι → Ω) : (range z).encard ≤ Fintype.card ι := by
  rw [← image_univ]; exact (encard_image_le _ _).trans (by simp)
theorem degree_le_card_index [Fintype ι] (z : ι → Ω) : rank_in_subset dual_algebraic_closure_Q z ≤ Fintype.card ι := (Matroid.eRk_le_encard _ _).trans (encode_list_le_top z)
theorem degree_eq_iff_fin_N {ξ : Fin N → Ω} : period_lift_condition ξ ↔ (N : ℕ∞) ≤ rank_in_subset dual_algebraic_closure_Q ξ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [rank_in_subset, (AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range).eRk_eq_encard, ← image_univ,
      h.injective.encard_image]; simp
  · have a := encode_list_le_top ξ
    have b := Matroid.eRk_le_encard (AlgebraicIndependent.matroid dual_algebraic_closure_Q Ω) (range ξ)
    rw [Fintype.card_fin] at a
    refine .of_subtype_range (injOn_univ.1 (finite_univ.injOn_of_encard_image_eq ?_))
      (AlgebraicIndependent.matroid_indep_iff.1
        ((Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range ξ)).2 (b.antisymm (a.trans h))))
    rw [image_univ, a.antisymm (h.trans b)]; simp
theorem range_subset_integral_closure_of_degree_bound {ξ : Fin N → Ω} (h : period_lift_condition ξ) {z : ι → Ω} (k : range ξ ⊆ range z) (r : rank_in_subset dual_algebraic_closure_Q z ≤ N) :
    range z ⊆ epsilon_closure (range ξ) := fun a ha => by_contra fun n => by
  have := (Matroid.eRk_insert_eq_add_one (M := AlgebraicIndependent.matroid dual_algebraic_closure_Q Ω) ⟨trivial, n⟩).ge.trans
    ((Matroid.eRk_mono _ (insert_subset ha k)).trans r)
  have := (add_le_add (degree_eq_iff_fin_N.1 h) le_rfl).trans this
  norm_cast at this; omega
theorem independence_preserved_under_smaller_degree {Ω' : Type} [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] {z : ι → Ω} {z' : ι → Ω'} (h : witt_ideal dual_algebraic_closure_Q z' ≤ witt_ideal dual_algebraic_closure_Q z) (e : κ → ι)
    (k : period_lift_condition (z ∘ e)) : period_lift_condition (z' ∘ e) := algebraicIndependent_iff.2 fun p hp => algebraicIndependent_iff.1 k p
  ((aeval_rename e z p).symm.trans (h ((aeval_rename e z' p).trans hp)))
theorem aeval_in_subring_valuation_bounds_and_evaluation {F : IntermediateField dual_algebraic_closure_Q Ω} {a : ι → Ω} (h : ∀ i, a i ∈ F) (p : MvPolynomial ι dual_algebraic_closure_Q) : aeval a p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)
theorem coefficient_mem_intermediate_field {F : IntermediateField dual_algebraic_closure_Q Ω} {a : Fin N → Ω} (h : ∀ i, a i ∈ F) (f j n) : ∀ l, orbit_action f j a n l ∈ F := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun l => div_mem (by rw [← eval_as_cons]; exact aeval_in_subring_valuation_bounds_and_evaluation ih _) (by rw [den, ← eval_as_cons]; exact aeval_in_subring_valuation_bounds_and_evaluation ih _)
theorem blowup_preserves_rank_inequality {z : ι → Ω} {a : ι → dual_algebraic_closure_Q} (h : witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a) {q : MvPolynomial ι dual_algebraic_closure_Q} (k : eval a q ≠ 0) :
    aeval z q ≠ 0 := fun e => k (h e)
theorem total_degree_product_bound_algebraic_independence_heights_3_3 {J : Type} (s : Finset J) {q : J → MvPolynomial ι dual_algebraic_closure_Q} {d : ℕ} (h : ∀ j ∈ s, (q j).totalDegree ≤ d) :
    (∏ j ∈ s, q j).totalDegree ≤ s.card * d := (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ h)

structure place_type_measure_minkowski_constructions (O : ValuationSubring Ω) (r : Ω → dual_algebraic_closure_Q) : Prop where
  fiber_over_set : Over dual_algebraic_closure_Q O
  red : ring_hom_on_valuation_subring dual_algebraic_closure_Q O r
theorem exists_valuation_reduction {z : ι → Ω} {a : ι → dual_algebraic_closure_Q} (h : witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q a) : ∃ O r, place_type_measure_minkowski_constructions O r ∧ (∀ i, z i ∈ O) ∧ r ∘ z = a := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι dual_algebraic_closure_Q →+* Ω, ∀ p, φ p = aeval z p :=
    ⟨(aeval z : MvPolynomial ι dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] Ω).toRingHom, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : φ.range →+* dual_algebraic_closure_Q, ∀ p, g (φ.rangeRestrict p) = eval a p :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨eval a, fun p hp =>
      h ((hφ p).symm.trans (congrArg Subtype.val hp))⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
  obtain ⟨O, hO, ρ, h1, h2⟩ := reduction_valuation_roth.valuation_subring_extension_alg_closed φ.range g
  have k : ∀ p x, aeval z p = x → ∃ hx : x ∈ O, ρ ⟨x, hx⟩ = eval a p := fun p x e => by
    rw [← hφ] at e; subst e
    exact ⟨hO ⟨p, rfl⟩, (h1 (φ.rangeRestrict p)).trans (hg p)⟩
  choose fiber_over_set nat_index_eq using fun c => k (C c) _ (aeval_C z c)
  choose m pair_two_eq_add using fun i => k (X i) _ (aeval_X z i)
  refine ⟨O, fun x => if hx : x ∈ O then ρ ⟨x, hx⟩ else 0, ⟨fiber_over_set, ring_hom_on_subring_is_valid fiber_over_set ρ
    (fun c => (nat_index_eq c).trans (eval_C c)) h2 fun _ hx => dif_pos hx⟩, m, funext fun i => ?_⟩
  rw [Function.comp_apply, dif_pos (m i), pair_two_eq_add, eval_X]
namespace place_type_measure_minkowski_constructions
variable {O : ValuationSubring Ω} {r : Ω → dual_algebraic_closure_Q} (P : place_type_measure_minkowski_constructions O r) {z : ι → Ω}
include P
theorem ev (h : ∀ i, z i ∈ O) (q : MvPolynomial ι dual_algebraic_closure_Q) : eval (r ∘ z) q = r (aeval z q) := P.red.aeval P.fiber_over_set h q
theorem zero_2 : r 0 = 0 := by simpa using P.red.const 0
theorem witt_ideal (h : ∀ i, z i ∈ O) : witt_ideal dual_algebraic_closure_Q z ≤ witt_ideal dual_algebraic_closure_Q (r ∘ z) := fun q hq =>
  (P.ev h q).trans (by rw [show aeval z q = 0 from hq, P.zero_2])
theorem height_monotone_under_map_reduction_ring_height_bounds {ξ η : Fin N → Ω} (h : ∀ i, ξ i ∈ O) (k : ∀ i, η i ∈ O) :
    reduction_valuation_roth.witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ reduction_valuation_roth.witt_ideal dual_algebraic_closure_Q (Sum.elim (r ∘ ξ) (r ∘ η)) :=
  Sum.comp_elim r ξ η ▸ P.witt_ideal (by rintro (i | i); exacts [h i, k i])
theorem has_transition [Fintype ι] (h : ∀ i, z i ∈ O) {D : ℕ} {a : Ω} (k : lattice_reindexing_linear_maps dual_algebraic_closure_Q z D a) : a ∈ O := by
  have := k O P.fiber_over_set
  rwa [max_eq_left (show value_group_of_family O z ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (h i)), one_pow,
    O.valuation_le_one_iff] at this
theorem mem_and_inv_mem_implies_reduction_nonzero {a b : Ω} (h : a ∈ O) (k : r a ≠ 0) (m : a * b ∈ O) : b ∈ O := by
  rw [← O.valuation_le_one_iff] at m ⊢
  rwa [map_mul, ((O.valuation_le_one_iff a).2 h).antisymm (not_lt.1 (mt (P.red.zero a h).2 k)), one_mul] at m
end place_type_measure_minkowski_constructions
def polynomial_transfer_property : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι dual_algebraic_closure_Q)) (Ω : Type)
  [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι dual_algebraic_closure_Q), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → Top S z →
  range z ⊆ epsilon_closure (range (z ∘ e)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ ρ : MvPolynomial κ dual_algebraic_closure_Q, ρ.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) ρ ≠ 0 ∧ ∀ O r, place_type_measure_minkowski_constructions O r → (∀ i, z (e i) ∈ O) → eval (r ∘ z ∘ e) ρ ≠ 0 → (∀ i, z i ∈ O) ∧ eval (r ∘ z) q ≠ 0
theorem pair_snd_has_int_bound (h : zilber_pink_proof) : polynomial_transfer_property := fun ι κ _ _ => (h ι κ).imp fun c h T S Ω _ _ z e q a b t al d n =>
  (h T S Ω z e q a b t (fun i => mem_closure_iff_algebraic.1 (al ⟨i, rfl⟩)) d n).imp fun ρ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun O r P m k => by
    rw [P.ev (z := z ∘ e) m] at k
    have term_one_x := fun i => P.mem_and_inv_mem_implies_reduction_nonzero (aeval_in_over_ring P.fiber_over_set (y := z ∘ e) m ρ) k (P.has_transition (z := z ∘ e) m (h3 i))
    refine ⟨term_one_x, fun q0 => k ?_⟩
    rw [← div_mul_cancel₀ (aeval (z ∘ e) ρ) n, P.red.mul _ (P.has_transition (z := z ∘ e) m h4) _ (aeval_in_over_ring P.fiber_over_set term_one_x q), ← P.ev term_one_x, q0,
      mul_zero]⟩

abbrev clifford_algebra_relations (N : ℕ) := (Fin N → dual_algebraic_closure_Q) → (Fin N → dual_algebraic_closure_Q) → Prop
def divisibility_at_point (P : clifford_algebra_relations N) (k : ℕ) : Set (lie_adjoint_and_bilinear_forms N) := {q | q.totalDegree ≤ k ∧ ∀ a b, P a b → eval (Sum.elim a b) q = 0}
variable {P P' : clifford_algebra_relations N} {k k' : ℕ} {ξ η : Fin N → Ω}
theorem is_pull_family.vanishing_lifting (h : is_pull_family (divisibility_at_point P k) (Sum.elim ξ η)) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : is_pull_family (divisibility_at_point P' k') (Sum.elim ξ η) :=
  fun q hq => h q ⟨hq.1.trans l, fun a b p => hq.2 a b (m a b p)⟩
theorem approximation_existence_algebraic_independence_heights_3.mono (h : approximation_existence_algebraic_independence_heights_3 ξ η k P) (m : ∀ a b, P a b → P' a b) (l : k' ≤ k) : approximation_existence_algebraic_independence_heights_3 ξ η k' P' := fun q d n =>
  let ⟨a, b, p, r⟩ := h q (d.trans l) n
  ⟨a, b, m a b p, r⟩
theorem approximation_existence_algebraic_independence_heights_3.on (h : approximation_existence_algebraic_independence_heights_3 ξ η k P) : is_pull_family (divisibility_at_point P k) (Sum.elim ξ η) := fun q hq => by_contra fun n =>
  let ⟨a, b, p, _, r⟩ := h q hq.1 n
  r (hq.2 a b p)
theorem approximation_existence_algebraic_independence_heights_3.domain_membership {f f' : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {j n : ℕ} (h : approximation_existence_algebraic_independence_heights_3 ξ η k P) (m : ∀ a b, P a b → density_condition_good_points_density f j n a ∧ density_condition_good_points_density f' j n b) :
    density_condition_good_points_density f j n ξ ∧ density_condition_good_points_density f' j n η := by
  obtain ⟨a, b, p, i, -⟩ := h 1 (by simp) (by simp)
  refine ⟨iterate_product_nonzero_iff.2 ?_, iterate_product_nonzero_iff.2 ?_⟩
  · simpa [aeval_rename] using blowup_preserves_rank_inequality i (q := rename Sum.inl (prod_map_scalar_id f j n)) (by simpa [eval_rename] using iterate_product_nonzero_iff.1 (m a b p).1)
  · simpa [aeval_rename] using blowup_preserves_rank_inequality i (q := rename Sum.inr (prod_map_scalar_id f' j n)) (by simpa [eval_rename] using iterate_product_nonzero_iff.1 (m a b p).2)
theorem approximation_existence_algebraic_independence_heights_3.push {Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N} (e : Φ'.d = Φ.d) (h : approximation_existence_algebraic_independence_heights_3 ξ η (k * (2 * Φ.d)) P) (x : den Φ ξ ≠ 0)
    (y : den Φ' η ≠ 0) (m : ∀ a b, P a b → den Φ a ≠ 0 ∧ den Φ' b ≠ 0 ∧ P' (H_det_one Φ a) (H_det_one Φ' b)) :
    approximation_existence_algebraic_independence_heights_3 (H_det_one Φ ξ) (H_det_one Φ' η) k P' := fun q d n => by
  choose p p1 p2 using two_system_vanishing_equivalence e
  obtain ⟨a, b, h1, h2, h3⟩ := h (p q) ((p1 q).trans (Nat.mul_le_mul_right _ d)) (mt (p2 q Ω ξ η x y).1 n)
  obtain ⟨m1, rho_inv_mul_eq_one, implication_chain_14⟩ := m a b h1
  exact ⟨_, _, implication_chain_14, fun Q hQ => (p2 Q _ a b m1 rho_inv_mul_eq_one).1 (h2 ((p2 Q Ω ξ η x y).2 hQ)), mt (p2 q _ a b m1 rho_inv_mul_eq_one).2 h3⟩
theorem separation_degree_bound (g : ideal_dimension_formula) (N : ℕ) : ∃ c : ℕ, ∀ (T k : ℕ) (P P' : clifford_algebra_relations N) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω),
    2 ≤ T → Top (divisibility_at_point P' T) (Sum.elim ξ η) → (∀ a b, P a b → P' a b) → is_pull_family (divisibility_at_point P (k + T ^ c)) (Sum.elim ξ η) →
      approximation_existence_algebraic_independence_heights_3 ξ η k P := (g (Fin N ⊕ Fin N)).imp fun c g T k P P' Ω _ _ ξ η h t m o q d n => by
  obtain ⟨r, r1, r2, real_inequality_convexity⟩ := g T _ Ω _ h (fun _ h => h.1) t
  by_contra! H
  refine mul_ne_zero n r2 ((map_mul _ _ _).symm.trans (o (q * r) ⟨(totalDegree_mul _ _).trans (add_le_add d r1),
    fun a b p => ?_⟩))
  rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
  exact fun h => H a b p (real_inequality_convexity _ (fun q hq => hq.2 a b (m a b p)) h)
def bounded_height_property_algebraic_independence_heights_3 (S : Set (lie_adjoint_and_bilinear_forms N)) (m : ℕ) : Prop := ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (ξ η : Fin N → Ω), period_lift_condition ξ →
  is_pull_family S (Sum.elim ξ η) → rank_in_subset dual_algebraic_closure_Q (Sum.elim ξ η) ≤ m
theorem bounded_height_property_algebraic_independence_heights_3.top {S : Set (lie_adjoint_and_bilinear_forms N)} {m : ℕ} (h : bounded_height_property_algebraic_independence_heights_3 S m) (i : period_lift_condition ξ) (o : is_pull_family S (Sum.elim ξ η)) (r : m ≤ rank_in_subset dual_algebraic_closure_Q (Sum.elim ξ η)) :
    Top S (Sum.elim ξ η) := ⟨o, fun Ω' _ _ _ z' o' l => by
  have := h Ω' (z' ∘ Sum.inl) (z' ∘ Sum.inr) (independence_preserved_under_smaller_degree l Sum.inl i)
  rw [Sum.elim_comp_inl_inr] at this
  exact (this o').trans r⟩
theorem main_diophantine_approximation_algebraic_independence_heights_3 (h : log_determinant_comparison_inequality) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) [FiniteDimensional ℚ E] (Φ Φ' : E291425.homogeneous_injective_system dual_algebraic_closure_Q N)
    (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (J : Type) [Fintype J] (cc : J → μ.X → dual_algebraic_closure_Q)
    (ψ : J → _), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → period_lift_condition ξ →
    (∀ j, ∃ B, test_data E R (ψ j) B ∧ aeval η B ≠ 0) →
    approximation_existence_algebraic_independence_heights_3 ξ η (Φ.d ^ c) (fun a b => cost_structure Φ H a ∧ cost_structure Φ' H b ∧ ∀ j, μ.weight_of_pair (cc j) (ψ j) a b ≤ β₀) → ∃ q : lie_adjoint_and_bilinear_forms N,
      q.totalDegree ≤ Fintype.card J * Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
        witt_ideal dual_algebraic_closure_Q (Sum.elim ξ η) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → cost_structure Φ H a → cost_structure Φ' H b →
          ∀ j, μ.weight_of_pair (cc j) (ψ j) a b ≤ β₀ + 1 / R := (h N).imp
  fun c h E p₀ D θ μ _ Φ Φ' Ω _ _ ξ η R H β₀ J _ cc ψ a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 t g => by
    choose B t1 t2 using t
    choose q field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity using fun j => h E p₀ D θ μ Φ Φ' Ω ξ η R H β₀ (cc j) (ψ j) (B j) a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 (t1 j) (t2 j)
      (g.mono (fun _ _ p => ⟨p.1, p.2.1, p.2.2 j⟩) le_rfl)
    refine ⟨∏ j, q j, total_degree_product_bound_algebraic_independence_heights_3_3 _ fun j _ => field_extension_valuation_closure j, ?_, fun a b i n s s' j => ev_negation_identity j a b i ?_ s s'⟩
    · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => existence_of_t_and_pi j
    · rw [map_prod] at n; exact Finset.prod_ne_zero_iff.1 n j (Finset.mem_univ j)
def bounded_matrix_structure {p₀ D : ℕ} {θ : ℝ} (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) (P : ℕ) {I : Type} (c : I → μ.X → dual_algebraic_closure_Q) : Prop := ∀ (J : Type) (s : Finset J)
  (ψ : J → (Fin N → dual_algebraic_closure_Q) → dual_algebraic_closure_Q) (a b : Fin N → dual_algebraic_closure_Q) (y : J → Fin N → dual_algebraic_closure_Q), s.card ≤ P → (∀ x, μ.τ x ∘ a = b) →
  (∀ j ∈ s, ψ j b ∈ E ∧ ψ j b ≠ 0 ∧ pair_height (ψ j b) ≤ θ * P ∧ ∀ i, μ.weight_of_pair (c i) (ψ j) a (y j) ≤ 1 / P ^ 7) →
    ∃ x, ∀ j ∈ s, μ.v x (ψ j (y j) - ψ j b) < μ.v x (ψ j b)
theorem existence_of_approximation_coefficients (h : vector_non_degeneracy_from_large_set) (d : mu_valuation_properties) {p₀ D : ℕ} {θ : ℝ} (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) [FiniteDimensional ℚ E] (hE : finrank ℚ E ^ 2 ≤ D)
    (N : ℕ) {P : ℕ} (hP : 4 ≤ P) (hθ : 1 ≤ θ * P) :
    ∃ c : Fin (2 * P ^ 4 + 1) → μ.X → dual_algebraic_closure_Q, (∀ i x, c i x ∈ E) ∧ bounded_matrix_structure (N := N) μ P c := by
  have p : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have t : 0 < θ := pos_of_mul_pos_left (one_pos.trans_le hθ) (by linarith)
  obtain ⟨c, c1, c2⟩ := h E p₀ D θ μ (P ^ 4) t (Nat.one_le_pow _ _ (by omega)) ((Nat.le_self_pow two_ne_zero _).trans hE)
  obtain ⟨d1, d2, d3⟩ := d E p₀ D θ μ
  refine ⟨c, c1, fun J s ψ a b y k e m => c2 J s (fun j => ψ j b) (fun j => ψ j (y j)) (θ * P) (1 / P ^ 7) (fun j hj => ?_) ?_⟩
  · obtain ⟨m1, rho_inv_mul_eq_one, implication_chain_14, galois_division_valuation⟩ := m j hj
    refine ⟨m1, rho_inv_mul_eq_one, implication_chain_14, fun i => (d2 _ (fun x => (μ.τ x).symm (c i x * ψ j b)) _).trans ?_⟩
    have := galois_division_valuation i
    simp only [height_data_structure_algebraic_independence_heights_3.weight_of_pair, e] at this
    rwa [d1, d3 hE _ fun x => mul_mem (c1 i x) m1, zero_add]
  · have k' : (s.card : ℝ) ≤ P := by exact_mod_cast k
    have primrec2_pair_fst : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    push_cast
    calc _ ≤ P * (3 * (P : ℝ) ^ 4 * (1 / P ^ 7) + 6 * (θ * P) / (θ * P ^ 4)) := by gcongr <;> linarith
      _ = 9 / P ^ 2 := by field_simp; ring
      _ < 1 := (div_lt_one (by positivity)).2 (by nlinarith)

end height_chain_conjectures.K
