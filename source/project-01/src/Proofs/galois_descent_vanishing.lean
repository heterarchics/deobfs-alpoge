import Proofs.transcendence_height_bound
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
variable {N : ℕ} {ι Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {E : IntermediateField ℚ dual_algebraic_closure_Q}
def lie_algebra_slice_axioms_bundle (E : IntermediateField ℚ dual_algebraic_closure_Q) (g : Ω ≃+* Ω) : Prop := ∀ c ∈ E, g (algebraMap dual_algebraic_closure_Q Ω c) = algebraMap dual_algebraic_closure_Q Ω c
theorem good_pair_condition_algebraic_independence_heights_3.equiv_of_same_kernel {P : clifford_algebra_relations N} {k : ℕ} {ξ η : Fin N → Ω} (hP : ∀ a b, P a b → ∀ l, a l ∈ E ∧ b l ∈ E) {g : Ω ≃+* Ω} (hg : lie_algebra_slice_axioms_bundle E g)
    (h : good_pair_condition_algebraic_independence_heights_3 P k ξ η) : good_pair_condition_algebraic_independence_heights_3 P k (g ∘ ξ) (g ∘ η) := by
  obtain ⟨g₀, e⟩ : ∃ g₀ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q, ∀ c, algebraMap dual_algebraic_closure_Q Ω (g₀ c) = g.symm (algebraMap dual_algebraic_closure_Q Ω c) := by
    haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q Ω).injective
    haveI : IsScalarTower ℚ dual_algebraic_closure_Q Ω := .of_algebraMap_eq' (RingHom.ext_rat _ _)
    let g' : Ω ≃ₐ[ℚ] Ω := { g.symm with commutes' := fun q => by simp }
    exact ⟨g'.restrictNormal dual_algebraic_closure_Q, g'.restrictNormal_commutes dual_algebraic_closure_Q⟩
  have ev : ∀ {ι : Type} (z : ι → Ω) (q : MvPolynomial ι dual_algebraic_closure_Q), aeval (g ∘ z) q = g (aeval z (map g₀ q)) := fun z q => by
    induction q using MvPolynomial.induction_on with
    | C c => simp [e]
    | add p q a b => simp [a, b]
    | mul_X p i a => simp [a]
  have i : ∀ x : Fin N → Ω, period_lift_condition x → period_lift_condition (g ∘ x) := fun x h => algebraicIndependent_iff.2 fun q hq =>
    map_injective g₀ g₀.injective ((algebraicIndependent_iff.1 h _ (by simpa [ev] using hq)).trans (map_zero _).symm)
  refine ⟨i _ h.1, i _ h.2.1, fun q hq => ?_⟩
  rw [← Sum.comp_elim, ev, h.2.2 _ ⟨(Finset.sup_mono (support_map_subset _ _)).trans hq.1, fun a b p => ?_⟩, map_zero]
  have : g₀ ∘ Sum.elim a b = Sum.elim a b := funext fun s => (algebraMap dual_algebraic_closure_Q Ω).injective
    ((e _).trans (g.symm_apply_eq.2 (hg _ (by rcases s with l | l; exacts [(hP a b p l).1, (hP a b p l).2])).symm))
  rw [← this, eval_map, ← eval₂_comp, hq.2 a b p, map_zero]
theorem galois_descent_adjoin (fix : unique_fixed_point_nearby) [IsAlgClosed Ω] {x : ι → Ω} {s : Ω} (al : IsAlgebraic (IntermediateField.adjoin dual_algebraic_closure_Q (range x)) s)
    (h : ∀ g : Ω ≃+* Ω, lie_algebra_slice_axioms_bundle E g → g ∘ x = x → g s = s) : s ∈ IntermediateField.adjoin dual_algebraic_closure_Q (range x) := by
  haveI := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q (IntermediateField.adjoin dual_algebraic_closure_Q (range x))).injective
  obtain ⟨u, hu⟩ := fix _ Ω _ al fun τ => h τ.toRingEquiv (fun c _ => τ.commutes (algebraMap dual_algebraic_closure_Q _ c))
    (funext fun l => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (mem_range_self l)⟩)
  exact hu ▸ u.2
theorem bounded_degree_aeval [Fintype ι] (z : ι → Ω) {p : MvPolynomial ι dual_algebraic_closure_Q} {D : ℕ} (h : p.totalDegree ≤ D) :
    lattice_reindexing_linear_maps dual_algebraic_closure_Q z D (aeval z p) := fun O hO => by
  rw [aeval_def, eval₂_eq]
  refine O.valuation.map_sum_le fun m hm => ?_
  rw [map_mul, map_prod]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (b := max 1 (value_group_of_family O z)) (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i))
      (Finset.mem_univ i))) _))).trans ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right' (le_max_left _ _) ((le_totalDegree hm).trans h)
theorem frobenius_endomorphism_exists (int : zilber_pink_proof) (fix : unique_fixed_point_nearby) (field_extension_height_bound_main : height_property_from_product_bound) (N : ℕ) : ∃ c : ℕ, ∀ (T : ℕ) (S : Set (lie_adjoint_and_bilinear_forms N)) (E : IntermediateField ℚ dual_algebraic_closure_Q)
    (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (ξ h_complexity_nn : Fin N → Ω) (C : Finset (Fin N → Ω)) (l : Fin N), 2 ≤ T →
    filtered_ring_structure_witt_verschiebung_filtration S T → bounded_height_property_algebraic_independence_heights_3 S N → period_lift_condition ξ → h_complexity_nn ∈ C → C.card ≤ T → (∀ η ∈ C, period_lift_condition η ∧ is_pull_family S (Sum.elim ξ η)) →
    (∀ g : Ω ≃+* Ω, lie_algebra_slice_axioms_bundle E g → g ∘ h_complexity_nn ∈ C → ∀ η ∈ C, g ∘ η ∈ C) → ∃ A B : poly_q N, CompatibleResidueMapClass E A ∧ CompatibleResidueMapClass E B ∧ B ≠ 0 ∧
      A.totalDegree ≤ T ^ c ∧ B.totalDegree ≤ T ^ c ∧ ∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A := by
  classical
  obtain ⟨c, int⟩ := int (Fin 4 × Fin N) (Fin N)
  refine ⟨c + 2, fun T S E Ω _ _ _ ξ h_complexity_nn C l h d ratio_le_sum_cross i m cd hC st => ?_⟩
  obtain ⟨i0, approx_zero_diophantine_approximation_main_3⟩ := hC _ m
  have eq : ∀ g : Ω ≃+* Ω, lie_algebra_slice_axioms_bundle E g → g ∘ h_complexity_nn ∈ C → g (∑ η ∈ C, (h_complexity_nn l - η l)) = ∑ η ∈ C, (g (h_complexity_nn l) - η l) := fun g a b => by
    have j : Function.Injective fun η : Fin N → Ω => g ∘ η := g.injective.comp_left
    have := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (st g a b)) (Finset.card_image_of_injective C j).ge
    conv_rhs => rw [← this, Finset.sum_image j.injOn]
    simp
  have fx : ∀ g : Ω ≃+* Ω, lie_algebra_slice_axioms_bundle E g → g ∘ h_complexity_nn = h_complexity_nn → g (∑ η ∈ C, (h_complexity_nn l - η l)) = ∑ η ∈ C, (h_complexity_nn l - η l) := fun g a b => by
    rw [eq g a (b.symm ▸ m), show g (h_complexity_nn l) = h_complexity_nn l from congrFun b l]
  have : ∀ η ∈ C, ∃ r : poly_q N, r.totalDegree ≤ T ^ c ∧ aeval h_complexity_nn r ≠ 0 ∧ lattice_reindexing_linear_maps dual_algebraic_closure_Q h_complexity_nn (T ^ c) (aeval h_complexity_nn r * (h_complexity_nn l - η l)) := by
    intro η hη
    have o : is_pull_family (root_counting_bound S) (four_vector_interleave ξ h_complexity_nn ξ η) := triangle_vanishing_iff.2 ⟨approx_zero_diophantine_approximation_main_3, approx_zero_diophantine_approximation_main_3, (hC η hη).2⟩
    have j := four_vector_interleave_nonzero i i0 i (hC η hη).1
    obtain ⟨r, r1, r2, real_inequality_convexity, -⟩ := int T _ Ω _ (Prod.mk 1) 1 h (triangle_degree_preservation d) (triangle_topological_property ratio_le_sum_cross j o)
      (fun s => mem_closure_iff_algebraic.1 (range_subset_under_vanishing ratio_le_sum_cross j o 1 ⟨s, rfl⟩)) (by simp) (by simp)
    exact ⟨r, r1, r2, fun O hO => by rw [mul_sub]; exact O.valuation.map_sub_le (real_inequality_convexity (1, l) O hO) (real_inequality_convexity (3, l) O hO)⟩
  choose! r r1 r2 real_inequality_convexity using this
  have al : ∀ η ∈ C, IsIntegral (IntermediateField.adjoin dual_algebraic_closure_Q (range h_complexity_nn)) (η l) := fun η hη =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (mem_closure_iff_algebraic.1 (((ratio_le_sum_cross.eq i (hC η hη).1 (hC η hη).2).trans
      (ratio_le_sum_cross.eq i i0 approx_zero_diophantine_approximation_main_3).symm).le (subset_alg_indep_closure _ ⟨l, rfl⟩)))).isIntegral
  have dp : ∀ s ⊆ C, (∏ η ∈ s, r η).totalDegree ≤ T ^ (c + 1) := fun s hs => (total_degree_product_bound_algebraic_independence_heights_3_3 s fun η hη => r1 η (hs hη)).trans
    (submodule_power_mul h ((Finset.card_le_card hs).trans (cd.trans (pow_one T).ge)) le_rfl (by omega))
  obtain ⟨A, a1, a2⟩ := adjoin_element_bounded_degree_polynomial i0 (e := T ^ (c + 1) + T ^ c) (mul_mem (aeval_in_subring_valuation_bounds_and_evaluation (fun l =>
    IntermediateField.subset_adjoin _ _ (mem_range_self l)) (∏ η ∈ C, r η)) (galois_descent_adjoin fix
      (IsIntegral.sum _ fun η hη => (al _ m).sub (al η hη)).isAlgebraic fx)) fun O hO => by
    rw [Finset.mul_sum]
    refine O.valuation.map_sum_le fun η hη => ?_
    rw [← Finset.prod_erase_mul C r hη, map_mul (aeval h_complexity_nn), mul_assoc, map_mul, pow_add]
    exact mul_le_mul' (bounded_degree_aeval h_complexity_nn (dp _ (C.erase_subset η)) O hO) (real_inequality_convexity η hη O hO)
  obtain ⟨A', B', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance⟩ := field_extension_height_bound_main N E Ω h_complexity_nn _ A _ (T ^ (c + 2)) i0
    (Finset.prod_ne_zero_iff.2 fun η hη => nonvanishing_eval_implies_nonzero_poly (r2 η hη)) (a1.trans (sum_le_exp_ge_two h le_rfl le_rfl (by omega)))
    ((dp C subset_rfl).trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega))) a2.symm fun g a b => fx g a (funext b)
  refine ⟨A', B', box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, fun η₁ hη => ?_⟩
  have z : ∀ x : Fin N → Ω, period_lift_condition x → witt_ideal dual_algebraic_closure_Q x = ⊥ := fun x k => (RingHom.injective_iff_ker_eq_bot _).1 k
  obtain ⟨τ, rfl⟩ := equiv_of_same_kernel ((z _ i0).trans (z _ (hC _ hη).1).symm)
  have := congrArg τ poly_struct_invariance
  rw [map_mul, show τ (∑ η ∈ C, (h_complexity_nn l - η l)) = _ from eq τ.toRingEquiv (fun c _ => τ.commutes c) hη] at this
  exact (congrArg (· * _) (aeval_composition_aeval_homogeneous_representation τ.toAlgHom h_complexity_nn B')).trans (this.trans (aeval_composition_aeval_homogeneous_representation τ.toAlgHom h_complexity_nn A').symm)
theorem place_type_measure_minkowski_constructions.G_sum {O : ValuationSubring Ω} {r : Ω → dual_algebraic_closure_Q} (P : place_type_measure_minkowski_constructions O r) {J : Type} (s : Finset J) {u : Ω} {t : J → Ω} (h : u ∈ O)
    (k : ∀ j ∈ s, t j ∈ O) : r (∑ j ∈ s, (u - t j)) = ∑ j ∈ s, (r u - r (t j)) := by
  induction s using Finset.cons_induction with
  | empty => exact P.zero_2
  | cons j s _ ih =>
    rw [Finset.forall_mem_cons] at k
    have := P.red.add _ (sub_mem h k.1) _ k.1
    rw [sub_add_cancel] at this
    rw [Finset.sum_cons, Finset.sum_cons, P.red.add _ (sub_mem h k.1) _ (sum_mem fun j m => sub_mem h (k.2 j m)), ih k.2,
      eq_sub_of_add_eq this.symm]
theorem fin (int : polynomial_transfer_property) (hq : cubic_height_bound) (N : ℕ) : ∃ c : ℕ, ∀ E p₀ D θ (μ : height_data_structure_algebraic_independence_heights_3 E p₀ D θ) (P T : ℕ) (I : Type) (cc : I → μ.X → dual_algebraic_closure_Q)
    (S : Set (lie_adjoint_and_bilinear_forms N)) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω] (ξ h_complexity_nn : Fin N → Ω) (C : Finset (Fin N → Ω))
    (l : Fin N) (A B : poly_q N) (Dg : clifford_algebra_relations N) (H : ℝ), 2 ≤ T → filtered_ring_structure_witt_verschiebung_filtration S T → bounded_height_property_algebraic_independence_heights_3 S N → period_lift_condition ξ → h_complexity_nn ∈ C → C.card ≤ T → C.card ≤ P →
    C.card ≤ p₀ → C.card * (2 * H + 2) ≤ θ * P → bounded_matrix_structure (N := N) μ P cc → CompatibleResidueMapClass E A → CompatibleResidueMapClass E B → A.totalDegree ≤ T →
    (∀ a b, Dg a b → (∀ x, μ.τ x ∘ a = b) ∧ ∀ l, b l ∈ E) → approximation_existence_algebraic_independence_heights_3 ξ h_complexity_nn (T ^ c) Dg →
    (∀ η₁ ∈ C, aeval η₁ B * ∑ η ∈ C, (η₁ l - η l) = aeval η₁ A) → (∀ η ∈ C, period_lift_condition η ∧ is_pull_family S (Sum.elim ξ η) ∧
      poly_degree_bound_structure ξ η T fun a b => eval b B ≠ 0 ∧ ((∃ b₀, Dg a b₀) → vector_height b ≤ H ∧
        ∀ i, μ.weight_of_pair (cc i) (fun y => eval y A / eval y B) a b ≤ 1 / P ^ 7)) → A = 0 := by
  obtain ⟨c, int⟩ := int (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + 2, fun E p₀ D θ μ P T I cc S Ω _ _ _ ξ h_complexity_nn C l A B Dg H h d ratio_le_sum_cross i m c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector conditional_select h_a_b_prop h_nhd_mem dA dg g e hC =>
    by_contra fun n => ?_⟩
  have : ∀ η ∈ C, ∃ ρ : poly_q N, ρ.totalDegree ≤ T ^ c ∧ aeval ξ ρ ≠ 0 ∧ ∀ O r, place_type_measure_minkowski_constructions O r → (∀ l, ξ l ∈ O) → eval (r ∘ ξ) ρ ≠ 0 →
      (∀ l, η l ∈ O) ∧ eval (r ∘ η) B ≠ 0 ∧ ((∃ b₀, Dg (r ∘ ξ) b₀) → vector_height (r ∘ η) ≤ H ∧
        ∀ i, μ.weight_of_pair (cc i) (fun y => eval y A / eval y B) (r ∘ ξ) (r ∘ η) ≤ 1 / P ^ 7) := fun η hη => by
    obtain ⟨-, o, q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := hC η hη
    obtain ⟨ρ, r1, r2, real_inequality_convexity⟩ := int T S Ω _ Sum.inl q h d (ratio_le_sum_cross.top_from_openness i o) (range_subset_integral_closure_of_degree_bound i (range_x_subset_elim_x_y ξ η) (ratio_le_sum_cross Ω ξ η i o)) field_extension_valuation_closure existence_of_t_and_pi
    refine ⟨ρ, r1, r2, fun O r P a b => ?_⟩
    obtain ⟨term_one_x, total_scale⟩ := real_inequality_convexity O r P a b
    rw [Sum.comp_elim] at total_scale
    exact ⟨fun l => term_one_x (.inr l), ev_negation_identity _ _ (P.height_monotone_under_map_reduction_ring_height_bounds a fun l => term_one_x (.inr l)) total_scale⟩
  choose! ρ r1 r2 real_inequality_convexity using this
  obtain ⟨a, b, p, j, k⟩ := g (rename Sum.inl (∏ η ∈ C, ρ η) * rename Sum.inr A) ((totalDegree_mul _ _).trans (sum_le_exp_ge_two h
    ((totalDegree_rename_le _ _).trans ((total_degree_product_bound_algebraic_independence_heights_3_3 C r1).trans (submodule_power_mul h (c1.trans (pow_one T).ge) le_rfl le_rfl)))
    ((totalDegree_rename_le _ _).trans (dA.trans (pow_one T).ge)) (by omega))) (by
      rw [map_mul, aeval_rename, aeval_rename, map_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 r2) (mt (algebraicIndependent_iff.1 (hC _ m).1 A) n))
  obtain ⟨O, r, Q, z, e'⟩ := exists_valuation_reduction j
  obtain rfl : r ∘ ξ = a := congrArg (· ∘ Sum.inl) e'
  obtain rfl : r ∘ h_complexity_nn = b := congrArg (· ∘ Sum.inr) e'
  rw [map_mul, eval_rename, eval_rename, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at k
  have y := fun η hη => real_inequality_convexity η hη O r Q (fun l => z (.inl l)) (k.1 η hη)
  have substitution_hom : ∀ η₁ ∈ C, eval (r ∘ η₁) A / eval (r ∘ η₁) B = ∑ η ∈ C, (r (η₁ l) - r (η l)) := fun η₁ hη => by
    rw [div_eq_iff (y _ hη).2.1, Q.ev (y _ hη).1, Q.ev (y _ hη).1, ← e _ hη, Q.red.mul _ (aeval_in_over_ring Q.fiber_over_set (y _ hη).1 B) _
      (sum_mem fun η a => sub_mem ((y _ hη).1 l) ((y η a).1 l)), Q.G_sum C ((y _ hη).1 l) fun η a => (y η a).1 l, mul_comm]
  have hh : ∀ η ∈ C, pair_height (r (η l)) ≤ H := fun η a => ((hq.2.1 N _).2.1 l).trans ((y η a).2.2 ⟨_, p⟩).1
  obtain ⟨x, hx⟩ := conditional_select _ C (fun _ y => eval y A / eval y B) _ _ (fun η => r ∘ η) c2 (dg _ _ p).1 fun η a =>
    ⟨div_mem (eval_preserves_E h_a_b_prop (dg _ _ p).2) (eval_preserves_E h_nhd_mem (dg _ _ p).2), div_ne_zero k.2 (y _ m).2.1,
      ((congrArg pair_height (substitution_hom _ m)).trans_le (hq.2.2 _ C _ _ H (hh _ m) hh)).trans four_element_fin_vector, ((y η a).2.2 ⟨_, p⟩).2⟩
  obtain ⟨η, a, b⟩ := (μ.nonarchimedean_valuation_sum_bound x).finset_image_add_of_nonempty
    (fun η => eval (r ∘ η) A / eval (r ∘ η) B - eval (r ∘ h_complexity_nn) A / eval (r ∘ h_complexity_nn) B) ⟨_, m⟩
  refine (b.trans_lt (hx η a)).ne ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl substitution_hom]
  simp [← Finset.mul_sum, μ.int x _ (Finset.card_pos.2 ⟨_, m⟩) matrix_divisibility_implies_subspace_preservation]
theorem existence_nonvanishing_denominator {f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {L W i t : ℕ} {U : ℝ} (s : construction_data_foundations f L W U) (hi : i ≤ L)
    (fiber_over_set : ∀ j < L, ∀ l, CompatibleResidueMapClass E ((f j).F l)) {ψ} {B : poly_q N} (h : test_data E (W ^ t) ψ B) {b : Fin N → dual_algebraic_closure_Q} (o : density_condition_good_points_density f 0 i b)
    (n : eval (orbit_action f 0 b i) B ≠ 0) : ∃ B', test_data E (W ^ (t + 3 * i + 1)) (fun y => ψ (orbit_action f 0 y i)) B' ∧ B' ≠ 0 := by
  obtain ⟨A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := h
  obtain ⟨p, p1, p2, main_composite_result_height_bounds⟩ := clear_denominators_existence (iterate_system f 0 i) A a3
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := clear_denominators_existence (iterate_system f 0 i) B a_le_t_minus_invR_times_J_with_Q
  have v : ∀ j < i, ∀ l, CompatibleResidueMapClass E ((f (0 + j)).F l) := fun j _ => fiber_over_set _ (by omega)
  have d : ∀ p : poly_q N, p.totalDegree ≤ W ^ t * (iterate_system f 0 i).d → (p * prod_map_scalar_id f 0 i).totalDegree ≤ W ^ (t + 3 * i + 1) := fun p k =>
    (totalDegree_mul _ _).trans (sum_le_exp_ge_two s.two (k.trans (submodule_power_mul s.two le_rfl (s.product_degree_bounds_product_degree_height_induction (by omega)).2 le_rfl))
      (s.product_total_degree_bound_product_degree_height_induction (by omega)) (by omega))
  refine ⟨q * prod_map_scalar_id f 0 i, ⟨p * prod_map_scalar_id f 0 i, (coeffs_in_subring_algebraic_independence_heights_3 E _).mul_mem (p2 E a1 (iterate_irreducible v)) (eval_preserved_under_product v),
    (coeffs_in_subring_algebraic_independence_heights_3 E _).mul_mem (existence_of_t_and_pi E a2 (iterate_irreducible v)) (eval_preserved_under_product v), d p p1, d q field_extension_valuation_closure, fun y k => ?_⟩,
    mul_ne_zero (nonvanishing_eval_implies_nonzero_poly ((ev_negation_identity _ b o.iterate_system.1).trans_ne (mul_ne_zero (pow_ne_zero _ o.iterate_system.1) (o.iterate_system.2 ▸ n)))) (nonvanishing_eval_implies_nonzero_poly (iterate_product_nonzero_iff.1 o))⟩
  rw [map_mul, mul_ne_zero_iff] at k
  have o := (iterate_product_nonzero_iff.2 k.2).iterate_system
  have e1 : eval y p = _ * eval _ A := main_composite_result_height_bounds _ y o.1
  have e2 : eval y q = _ * eval _ B := ev_negation_identity _ y o.1
  rw [map_mul, map_mul, mul_div_mul_right _ _ k.2, e1, e2, mul_div_mul_left _ _ (pow_ne_zero _ o.1), o.2]
  exact iterated_double_bound_ackermann_five _ (o.2 ▸ right_ne_zero_of_mul (e2 ▸ k.1))

end height_chain_conjectures.K
