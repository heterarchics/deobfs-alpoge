import Proofs.sl2_triple_approximation
import Proofs.resultant_prime_bound
import Proofs.bounded_equivalence_classes
import Proofs.ackermann_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A Polynomial IntermediateField fast_growing_bounds_algebraic.W
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem _root_.fast_growing_bounds_algebraic.W.existence_of_solution_over_complex (h : exists_good_structure_data D) : ∃ Z, irreducible_triple_structure D (K := ℂ) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, witt_trunc_lift, r2⟩ := h
  have t := three_way_shifted_sum P
  have h_sym_replace : ∀ i j, A i j = A j i := fun i j => congrFun₂ witt_trunc_lift j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, w_is_grade_zero, p⟩ := P.eval_shift_hom.1.pos
    refine absurd ((P.eval_shift_hom.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, h_sym_replace j i] at this
    have : A i j ≤ -2 := by have := P.eval_shift_hom.1.neg i j d; have := n i j d; omega
    nlinarith [w_is_grade_zero i, w_is_grade_zero j]
  obtain ⟨θ, h_lift_indep, -, lift_component, pl, T, T1, iterated_tower_bounds⟩ := index_to_variable cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : vec_2 D.n ℂ →+ vec_2 D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ vanishing_propagation D.L P.e P.f, ∀ y ∈ vanishing_propagation D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.mapped_G_satisfies_condition F (fun p => n (iterated_tower_bounds _ m _ m' (p θ h_lift_indep lift_component)).symm) a b, s_preserves_b]
  have nat_literal_bound := mass_construction t d a (h_sym_replace j i ▸ a)
  generalize one_point_weighted_sum_probabilistic_independence_bounds : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at nat_literal_bound
  have mZ : ∀ p q, Z p q ∈ vanishing_propagation D.L P.e P.f ∧ monotone_predicate_le E (Z p q) := one_point_weighted_sum_probabilistic_independence_bounds ▸ matrix_entry_predicate_preservation (fun x => x ∈ vanishing_propagation D.L P.e P.f ∧ monotone_predicate_le E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨e_i_in_minimal_lie_sub i, t.spectral_sum_mul_e i⟩ ⟨minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (e_i_in_minimal_lie_sub j), (t.spectral_sum_mul_e i).commutator_x (t.spectral_sum_mul_e j)⟩ ⟨f_i_in_minimal_lie_sub i, t.auxiliary_complex_matrix_G_result i⟩ ⟨e_i_in_minimal_lie_sub j, t.spectral_sum_mul_e j⟩
    ⟨minimal_lie_sub_closed_under_B (f_i_in_minimal_lie_sub j) (f_i_in_minimal_lie_sub i), (t.auxiliary_complex_matrix_G_result j).commutator_x (t.auxiliary_complex_matrix_G_result i)⟩ ⟨f_i_in_minimal_lie_sub j, t.auxiliary_complex_matrix_G_result j⟩
  suffices H : irreducible_triple_structure D fun p q => Φ (Z p q) from ⟨_, H⟩
  refine ⟨nat_literal_bound.map Φ (P := (· ∈ vanishing_propagation D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨minimal_lie_sub_closed_under_B a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst one_point_weighted_sum_probabilistic_independence_bounds; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [b_antisymmetric]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine invariant_submodule_contains_all_eigenvectors t P.eval_shift_hom.1 h_sym_replace (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, s_preserves_b]; exact id' _ m _
    · rw [← t.ad_B_E_L_identity, Submodule.mem_comap, ← one σ m _ (minimal_lie_sub_closed_under_B (e_i_in_minimal_lie_sub i) (f_i_in_minimal_lie_sub i)) _ (e_i_in_minimal_lie_sub i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (lie_algebra_galois_descent.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).iterate_R_ge_two cm
  · rw [(t.spectral_sum_mul_e k).congr h]; exact (al σ m k).1
  · rw [(t.spectral_sum_mul_e k).conj h, (t.spectral_sum_mul_e k).swap_flag cm, t.property_embedding_monotone_in_R]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2
theorem _root_.fast_growing_bounds_algebraic.W.solution_iff_cyclic_vector {Z} : irreducible_triple_structure D (K := ℂ) Z ↔ projection_pair_data (ad D.L ℂ · *ᵥ ·) Z ∧ ∀ M : sq_matrix D.n ℂ, M *ᵥ Z 0 1 = 0 →
    (∀ b w, M *ᵥ w = 0 → M *ᵥ ad D.L ℂ b *ᵥ w = 0) → M = 0 :=
  ⟨fun h => ⟨h.1, fun M a b => toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 (h.2 _ a b))⟩, fun h => ⟨h.1, fun W a b =>
    let ⟨M, e⟩ := submodule_as_kernel_of_matrix W
    eq_top_iff.2 fun x _ => (e x).1 (by rw [h.2 M ((e _).2 a) fun c w m => (e _).2 (b c w ((e w).1 m)), zero_mulVec])⟩⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
namespace fast_growing_bounds_algebraic.W
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M K Polynomial IntermediateField
variable {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ}
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
theorem bounded_solution_exists_explicit_bound_construction (alternating_form : bounded_equivalence_instance_one) (b : growth_param_conditions R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R) :
    complex_invariance (A 40 R) fun p : Unit × (Fin 3 → Fin 3 → Fin D.n → ℂ) => irreducible_triple_structure D p.2 := by
  have := alternating_form.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) D.n 0 := ⟨l⟩
  have : ∀ i, algebraic_element ℂ (sc_from_ack_two b) ((D.L.c i).map (Int.cast : ℤ → ℂ)) 1 := fun i => ⟨fun y => (algebraic_element.int (E := ℂ) (c := D.L.c i y.1 y.2.1)
    (h := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hc _ _ _))⟩) (i := 0)).al y.2.2⟩
  simp only [solution_iff_cyclic_vector, matrix_determinant_diophantine_approximation.M.projection_pair_data, ad]
  exact bounded_equivalence_monotone (sc_from_ack_two b) 40
theorem bound_A30_lower_estimate (R : ℕ) : prime_bound ((R + 1) ^ R * 2 ^ R) ≤ A 30 R := by
  simp only [prime_bound, origin_point]
  exact N.R_le_iterated_F _
theorem prime_field_solution_existence (alternating_form : bounded_equivalence_instance_one) (wi : tensor_ranking_instance_1) (scaling_factor_existence : bounded_field_operations) (fl : bounded_set_finiteness) (li : bounded_complex_number) (b : growth_param_conditions R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R)
    (h : matrix_determinant_diophantine_approximation.exists_good_structure_data D) : ∃ r ≤ A 74 R, ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, irreducible_triple_structure D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  obtain ⟨Z, h⟩ := existence_of_solution_over_complex h
  have : sc_reaches_class (sc_from_ack_two b) D.n 0 := ⟨l⟩
  have c : to_lex_ordering ℂ (Fin 3 → Fin 3 → Fin D.n → ℂ) ≤ A 40 R := count_in_set (sc_from_ack_two b) _ 40
  have c0 : ∀ x, to_lex_ordering ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  have bound_iterated : growth_param_conditions (A 40 R) := b.trans (P.bound_A_monotone _ _)
  obtain ⟨Z, h, u⟩ := (wi _ _ _ bound_iterated (c0 _) c _ (bounded_solution_exists_explicit_bound_construction alternating_form b l hc) () () Z h).1
  replace u := scaling_factor_existence.1 _ _ _ (bound_iterated.trans (P.bound_A_monotone 2 _)) (c0 _) (c.trans (P.bound_A_monotone 2 _)) () Z nofun u
  have k_leq_R_bound : growth_param_conditions (A 1 (A 2 (A 40 R))) := (bound_iterated.trans (P.bound_A_monotone _ _)).trans (P.bound_A_monotone _ _)
  have e : A 74 R = A 30 (A 1 (A 1 (A 2 (A 40 R)))) := by simp only [A, ← Function.iterate_add_apply]
  rw [e]
  generalize A 1 (A 2 (A 40 R)) = R' at u k_leq_R_bound
  obtain ⟨-, -, ζ, ⟨Q, q0, q_bracket_bound, pm_identity, ev_negation_identity⟩, i, e, -⟩ := fl R' (.range (derivation_basis_structure.e (K := ℂ) Z)) k_leq_R_bound (Set.forall_mem_range.2 u)
  have d := minpoly.isIntegrallyClosed_dvd i ev_negation_identity
  obtain ⟨r, _, r1, r2, ⟨φ⟩⟩ := pair_shift i ((natDegree_le_of_dvd d q0).trans q_bracket_bound) fun z m =>
    (li _ z ⟨Q, q0, q_bracket_bound, pm_identity, aeval_eq_zero_of_dvd_aeval_eq_zero d m⟩).1
  replace r1 := (P.bound_A_monotone 1 _).trans_lt r1
  refine ⟨r, r2.trans (bound_A30_lower_estimate _), ‹_›, (P.iterate_R_ge_two k_leq_R_bound).trans r1.le, _, (irreducible_triple_structure.teichmuller_downward (K := ℚ⟮ζ⟯) (K' := ℂ) (Z := fun p q k =>
    ⟨Z p q k, e.ge (subset_adjoin _ _ ⟨(p, q, k, ()), rfl⟩)⟩) h).up φ, fun p q => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => le_of_gen_le ?_ r1⟩
  rw [Function.comp_apply, ← map_natCast φ, ← map_mul]
  exact (isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap _ ℂ _) by
    rw [map_mul, map_natCast]; exact (li _ _ (u (p, q, k, ()))).2.2.2.2.1)).map φ.toIntAlgHom
end fast_growing_bounds_algebraic.W
