import Proofs.bounded_degree_implications
import Proofs.interpolation_degree_bounds
import Proofs.alg_hom_to_base_field
import Proofs.monomial_sum_assembly
import Proofs.transcendence_basis_lifts

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace transcendence_main_conjectures.transcendence_basis_height_assembly.Y
open MvPolynomial Set IntermediateField
open effective_complexity_bounds (monomial_product_eval_multilinear_expansion_and_weighted_bounds cost_structure U U_lower_bound lie_ideal_dimension_bounds)
open reduction_valuation_roth (witt_ideal)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open transcendence_main_conjectures.S (minpoly_nat_degree_degree_finrank_bounds)
open transcendence_main_conjectures.W (bounded_by_m)
open Fintype (card)
open scoped Classical

theorem transfer_generic_to_witness (opaque_theorem_in_namespace_Y : transcendence_main_conjectures.Y.specialization_preservation_bounded_degree_implications) (down : derivation_approximation_framework.height_property_simplified_transfer) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) {K W W' σ : Type} [Field K] [Field W] [Field W'] [Algebra dual_algebraic_closure_Q K]
    [Algebra K W] [Algebra K W'] [Fintype σ] {M : Finset (Option σ →₀ ℕ)} {r r' : M → K} {w : Option σ → W} {w' : Option σ → W'}
    (t : adjoin K (range w) = ⊤) (t' : adjoin K (range w') = ⊤) (i : AlgebraicIndependent K (w ∘ some))
    (i' : AlgebraicIndependent K (w' ∘ some)) (le : witt_ideal dual_algebraic_closure_Q r' ≤ witt_ideal dual_algebraic_closure_Q r) (z : aeval w (comap_valuation r) = 0) (z' : aeval w' (comap_valuation r') = 0)
    (n : comap_valuation r ≠ 0) (d : ∀ m ∈ M, m none ≤ minpoly_nat_degree_degree_finrank_bounds K w) (gt : GT.transcendence_basis_derivation_property K W) : GT.transcendence_basis_derivation_property K W' := by
  obtain ⟨F, _, _, j, p, main_conclusion_quotients_generate_valuation_conditions, rfl⟩ := gen (k := dual_algebraic_closure_Q) r
  obtain ⟨F', _, _, j', p', tp', rfl⟩ := gen (k := dual_algebraic_closure_Q) r'
  rw [transcendence_degree_comap_rename, transcendence_degree_comap_rename] at le
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q F).injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q F').injective
  let _ : Algebra F K := j.toRingHom.toAlgebra
  let _ : Algebra F' K := j'.toRingHom.toAlgebra
  let _ : Algebra F W := ((algebraMap K W).comp (algebraMap F K)).toAlgebra
  let _ : Algebra F' W' := ((algebraMap K W').comp (algebraMap F' K)).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' K W' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨E, _, _, a, v, instance_transfer, rfl⟩ := gen (k := F) w
  obtain ⟨E', _, _, a', v', h_gen_result, rfl⟩ := gen (k := F') w'
  let _ : Algebra dual_algebraic_closure_Q E' := ((algebraMap F' E').comp (algebraMap dual_algebraic_closure_Q F')).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q F' E' := .of_algebraMap_eq fun _ => rfl
  have e : comap_valuation (j ∘ p) = MvPolynomial.map (algebraMap F K) (comap_valuation p) := (sum_monomials_map (algebraMap F K) p).symm
  have e' : comap_valuation (j' ∘ p') = MvPolynomial.map (algebraMap F' K) (comap_valuation p') := (sum_monomials_map (algebraMap F' K) p').symm
  rw [e] at z n
  rw [e'] at z'
  obtain ⟨n1, d1, g1⟩ := descend_2 down instance_transfer t i z n gt
  refine up sub t' (opaque_theorem_in_namespace_Y dual_algebraic_closure_Q F' E' F E M σ (comap_valuation X) p' p v' v tp' main_conclusion_quotients_generate_valuation_conditions le h_gen_result instance_transfer (low i' z').1 (low i z).1 ?_ ?_ ?_
    ((sum_monomials_degree_of_bound _ d).trans d1) g1)
  · rw [aeval_sum_monomials_X]
    exact (low i' z').2
  · rw [aeval_sum_monomials_X]
    exact (low i z).2
  · rwa [aeval_sum_monomials_X]

def case_analysis_map (s : ℕ) : ℕ := (s + 2) ^ 2 ^ (s + 16)
def tower_bound_intermediate (s : ℕ) : ℕ := U 9 s + (s + 1) * (case_analysis_map s + 2) ^ s + case_analysis_map s + s
def max_valuation (s : ℕ) : ℕ := (tower_bound_intermediate s + 1) ^ (s + 1)
def tower_bound_product (s : ℕ) : ℕ := (tower_bound_intermediate s + 9) * (max_valuation s + s)

theorem bound (s : ℕ) : U 35 (U 20 (U 9 (U 9 (U 3 (99 * (tower_bound_product s + 1)))))) ≤ transcendence_main_conjectures.W.iterated_ack 7 (100 ^ 3) s := by
  have c : bounded_by_m 7 4 s (case_analysis_map s) := .pow (.step_succ .le_of_le_R) (.pow .le_of_le_default (.add .le_of_le_R .le_of_le_default))
  have u : bounded_by_m 7 203 s (U 9 s) := bounded_by_m.mono (transcendence_main_conjectures.valuation_approximation_interpolation.W.U_bound_by 9 s)
  have c1 : bounded_by_m 7 200 s (case_analysis_map s) := c.mono
  have c2 : bounded_by_m 7 204 s (case_analysis_map s) := c.mono
  have b : bounded_by_m 7 206 s (tower_bound_intermediate s) := .add (.add (.add u (.mul (.step_succ .le_of_le_R) (.pow (.step_succ c1) .le_of_le_R))) c2) .le_of_le_R
  have m : bounded_by_m 7 208 s (max_valuation s) := .pow (.step_succ b) (.step_succ .le_of_le_R)
  have box_power : bounded_by_m 7 208 s (tower_bound_intermediate s) := b.mono
  have p : bounded_by_m 7 210 s (tower_bound_product s) := .mul (.add box_power .le_of_le_default) (.add m .le_of_le_R)
  have g : bounded_by_m 7 212 s (99 * (tower_bound_product s + 1)) := .mul .le_of_le_default (.step_succ p)
  generalize 99 * (tower_bound_product s + 1) = x at g
  have h : U 35 (U 20 (U 9 (U 9 (U 3 x)))) ≤ U 76 x :=
    lie_ideal_dimension_bounds (b := 41) (lie_ideal_dimension_bounds (b := 21) (lie_ideal_dimension_bounds (b := 12) (lie_ideal_dimension_bounds (b := 3) le_rfl)))
  exact bounded_by_m.mono (bounded_by_m.ack_le_add_iter (h.trans (transcendence_main_conjectures.valuation_approximation_interpolation.W.U_bound_by 76 x)) g)

theorem tower_bound_ordering (s : ℕ) : s ≤ case_analysis_map s ∧ tower_bound_intermediate s < max_valuation s ∧ (U 9 s + 1) ^ s ≤ max_valuation s ∧ U 9 s * ((U 9 s + 1) ^ s + s) ≤ tower_bound_product s ∧ max_valuation s + s ≤ tower_bound_product s ∧
    (s + 2) * max_valuation s ≤ tower_bound_product s ∧ U 9 s + (s + 1) * (case_analysis_map s + 2) ^ s + case_analysis_map s + s = tower_bound_intermediate s := by
  have e : U 9 s + (s + 1) * (case_analysis_map s + 2) ^ s + case_analysis_map s + s = tower_bound_intermediate s := rfl
  have a : (U 9 s + 1) ^ s ≤ max_valuation s := (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ s))
  exact ⟨(Nat.le_add_right s 2).trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _), Nat.le_self_pow (Nat.succ_ne_zero s) _, a,
    Nat.mul_le_mul (by omega) (by omega), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by omega), e⟩

theorem first (opaque_result : transcendence_main_conjectures.S.transcendence_basis_embedding_bound) (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (va : transcendence_main_conjectures.valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme) {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {N s c B e : ℕ} {X : Set (Fin N → K)} (cut : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate s X) (h : derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e X) (derivation_lift_to_poly : (s + 2) ^ 2 ^ (N + 16) ≤ c)
    (n1 : s ≤ c) (shift_two : c ≤ B) (degree_triple : (N + 1) * (c + 2) ^ N ≤ B) :
    ∃ (L W : Type) (_ : Field L) (_ : Field W) (_ : Algebra K L) (_ : Algebra K W) (ξ : Fin N → L) (d : ℕ) (w : Option (Fin d) → W)
      (M : Finset (Fin N →₀ ℕ)) (M' : Finset (Option (Fin d) →₀ ℕ)) (co : Option (Option (Fin d)) → M → K) (r : M' → K),
      d ≤ N ∧ Nonempty (Fin d) ∧ (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ m ∈ M, m.degree ≤ B) ∧ (∀ m ∈ M', m.degree ≤ B) ∧
      aeval ξ (comap_valuation (co none)) ≠ 0 ∧ (AlgebraicIndependent K fun o => aeval ξ (comap_valuation (co (some (some o)))) / aeval ξ (comap_valuation (co none))) ∧
      aeval (fun o => aeval ξ (comap_valuation (co (some o))) / aeval ξ (comap_valuation (co none))) (comap_valuation r) = 0 ∧ adjoin K (range w) = ⊤ ∧
      AlgebraicIndependent K (w ∘ some) ∧ aeval w (comap_valuation r) = 0 ∧ comap_valuation r ≠ 0 ∧ (∀ m ∈ M', m none ≤ minpoly_nat_degree_degree_finrank_bounds K w) ∧ GT.transcendence_basis_derivation_property K W := by
  obtain ⟨L, _, _, ξ₁, a₁, b₁, W, h_sober_point_2, -, -, hW, trivial_type_class, gt⟩ := h
  obtain ⟨L₀, _, _, j₀, ξ, h_trans_basis, rfl⟩ := gen (k := K) ξ₁
  have hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P =>
    (SetLike.ext_iff.1 (transcendence_degree_comap_rename j₀ ξ) P).symm.trans (h_sober_point_2 P)
  have le : W ≤ j₀.fieldRange := hW.trans_le (adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact div_mem ⟨_, comp_aeval_apply ξ j₀ _⟩ ⟨_, comp_aeval_apply ξ j₀ _⟩))
  have j : W →ₐ[K] L₀ := ((AlgEquiv.ofInjectiveField j₀).symm : j₀.range →ₐ[K] L₀).comp (inclusion le)
  obtain ⟨d, hd, w, predicate_closed_under_iterate, embed_torsion, hw⟩ := opaque_result va K L₀ N s _ ξ cut hξ h_trans_basis W gt ⟨j⟩
  obtain ⟨a, b, transcendence_basis_degree_bound, fourier_transform_sum_b_identity, index_three, hab⟩ := hw j
  have moment_generating_function : j ∘ w = fun o => aeval ξ (a o) / aeval ξ b := _root_.funext hab
  have ind : AlgebraicIndependent K ((j ∘ w) ∘ some) := predicate_closed_under_iterate.1.map' j.injective
  have dp : ¬ AlgebraicIndependent K (j ∘ w) := fun i => floor_difference predicate_closed_under_iterate (.of_comp j i)
  obtain ⟨R, hR, derivative_of_twist_at_zero, eval_mul_transfer⟩ : ∃ R, witt_ideal K (j ∘ w) = Ideal.span {R} ∧ R.degreeOf none = minpoly_nat_degree_degree_finrank_bounds K (j ∘ w) ∧
      R.totalDegree ≤ (N + 1) * (c + 2) ^ N := by
    rw [moment_generating_function] at ind dp ⊢
    exact S_implies K L₀ N s _ ξ cut hξ h_trans_basis c n1 (Fin d) a b (fun o => (transcendence_basis_degree_bound o).trans derivation_lift_to_poly) (fourier_transform_sum_b_identity.trans derivation_lift_to_poly) ind dp
  have pair_relation_def : R ≠ 0 := fun z => dp (algebraicIndependent_iff.2 fun P hP => by
    have : P ∈ Ideal.span {R} := hR.le hP
    rwa [z, Ideal.mem_span_singleton, zero_dvd_iff] at this)
  have local_term_lattice_bound : R ∈ witt_ideal K (j ∘ w) := hR.ge (Ideal.mem_span_singleton_self R)
  obtain ⟨M, co, matrix_fderiv, derivation_mul_valuation_bound_valuation_quadratic_form_bounds⟩ := box (B := B) (fun o : Option (Option (Fin d)) => o.elim b a) fun o => by
    cases o with
    | none => exact (fourier_transform_sum_b_identity.trans derivation_lift_to_poly).trans shift_two
    | some o => exact ((transcendence_basis_degree_bound o).trans derivation_lift_to_poly).trans shift_two
  obtain ⟨M', weighted_homog_coeff_homogeneous, h_m'_exists, weighted_homog_result⟩ := box (B := B) (fun _ : Unit => R) fun _ => eval_mul_transfer.trans degree_triple
  have simple_weierstrass_curve : ∀ m ∈ M', m none ≤ minpoly_nat_degree_degree_finrank_bounds K w := fun m hm =>
    ((h_m'_exists m hm).2.elim fun _ h => monomial_le_degreeOf none h).trans (derivative_of_twist_at_zero.trans_le (transcendence_degree_monotone_under_map j predicate_closed_under_iterate))
  have galois_root_adjoin : aeval w R = 0 := (transcendence_degree_comap_rename j w).le local_term_lattice_bound
  rw [moment_generating_function] at ind local_term_lattice_bound
  have e1 : comap_valuation (co none) = b := derivation_mul_valuation_bound_valuation_quadratic_form_bounds none
  have e2 : ∀ o, comap_valuation (co (some o)) = a o := fun o => derivation_mul_valuation_bound_valuation_quadratic_form_bounds (some o)
  have eval_rename_sum_inr_eq_aeval_map : comap_valuation (weighted_homog_coeff_homogeneous ()) = R := weighted_homog_result ()
  refine ⟨L₀, W, inferInstance, inferInstance, inferInstance, inferInstance, ξ, d, w, M, M', co, weighted_homog_coeff_homogeneous (), hd, count_in_set trivial_type_class predicate_closed_under_iterate, hξ,
    fun m hm => (matrix_fderiv m hm).1, fun m hm => (h_m'_exists m hm).1, ?_⟩
  simp only [e1, e2, eval_rename_sum_inr_eq_aeval_map]
  exact ⟨index_three, ind, local_term_lattice_bound, embed_torsion, predicate_closed_under_iterate.1, galois_root_adjoin, pair_relation_def, simple_weierstrass_curve, gt⟩

theorem last_active_index {K L : Type} [Field K] [Field L] [Algebra K L] {N d : ℕ} {X : Set (Fin N → K)} {ξ : Fin N → L}
    (hξ : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (A : Option (Option (Fin d)) → MvPolynomial (Fin N) K) (o : Fin d)
    {R : MvPolynomial (Option (Fin d)) K} (ind : AlgebraicIndependent K fun o => aeval ξ (A (some (some o))) / aeval ξ (A none))
    (hR : aeval (fun o => aeval ξ (A (some o)) / aeval ξ (A none)) R = 0)
    (H : ∀ (W : Type) [Field W] [Algebra K W] (v : Option (Fin d) → W), adjoin K (range v) = ⊤ → AlgebraicIndependent K (v ∘ some) →
      aeval v R = 0 → GT.transcendence_basis_derivation_property K W) : ∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e X := by
  obtain ⟨f, hf⟩ := pad_to_width d (d + 1 + ∑ o, (A o).totalDegree) (by omega)
  have dA : ∀ o, (A o).totalDegree ≤ d + 1 + ∑ o, (A o).totalDegree := fun o =>
    (Finset.single_le_sum (f := fun o => (A o).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans (Nat.le_add_left _ _)
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin d) → L, u = fun o => aeval ξ (A (some o)) / aeval ξ (A none) := ⟨_, rfl⟩
  have e0 : adjoin K (range u) = adjoin K (range fun i => aeval ξ (A (some (f i))) / aeval ξ (A none)) := by
    rw [← hf.range_comp u, hu]
    rfl
  have iterated_covering_nonvanishing : AlgebraicIndependent K (u ∘ some) := by
    rw [hu]
    exact ind
  rw [← hu] at hR
  obtain ⟨v, instance_transfer, fatou_component⟩ := top (k := K) u rfl
  have e1 : (adjoin K (range u)).val ∘ v = u := _root_.funext fatou_component
  refine ⟨_, L, inferInstance, inferInstance, ξ, fun i => A (some (f i)), A none, adjoin K (range u), hξ, fun i => dA _, dA _, e0,
    fun h => ?_, H _ v instance_transfer (.of_comp (adjoin K (range u)).val ?_) ((transcendence_degree_comap_rename (adjoin K (range u)).val v).le ?_)⟩
  · obtain ⟨x, hx⟩ := mem_bot.1 (h.le (subset_adjoin _ _ ⟨some o, rfl⟩))
    exact iterated_covering_nonvanishing.transcendental o (by
      have := isAlgebraic_algebraMap (A := L) x
      rwa [hx] at this)
  · rw [← Function.comp_assoc, e1]
    exact iterated_covering_nonvanishing
  · rw [e1]
    exact hR

set_option maxHeartbeats 400000 in
theorem mid (opaque_result : transcendence_main_conjectures.S.transcendence_basis_embedding_bound) (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (opaque_theorem_in_namespace_Y : transcendence_main_conjectures.Y.specialization_preservation_bounded_degree_implications) (down : derivation_approximation_framework.height_property_simplified_transfer) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (binomial_poly_def : effective_complexity_bounds.ranking_property) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property)
    (vanishing_ideal : effective_complexity_bounds.effective_vanishing_ideal) (cmp : effective_complexity_bounds.property_closed_under_supremum) (h_effective_transcendence : effective_complexity_bounds.effective_transcendence_bounds) (va : transcendence_main_conjectures.valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme) {K ι : Type} [Field K] [Algebra dual_algebraic_closure_Q K]
    [IsAlgClosed K] [Uncountable K] [Fintype ι] {N s c B m g e : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) dual_algebraic_closure_Q)} {κ η : ι → K}
    (hs : card ι + N ≤ s) (hT : ∀ A ∈ T, monomial_product_eval_multilinear_expansion_and_weighted_bounds s A) (hη : effective_complexity_bounds.bounded_degree_ideal_with_card_condition s η) (hκ : effective_complexity_bounds.independent_over_k (U 35 (U 20 (U 9 (U 9 (U 3 g))))) (witt_ideal dual_algebraic_closure_Q η) κ)
    (h : derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e (transcendence_main_conjectures.Y.zero_set_of_polynomials T κ)) (hm : (B + 1) ^ (s + 1) ≤ m) (square_cubic_bound : 9 * ((s + 2) * m + m + s + B) + 9 ≤ g)
    (n : (s + 2) ^ 2 ^ (N + 16) ≤ c ∧ s ≤ c ∧ c ≤ B ∧ (N + 1) * (c + 2) ^ N ≤ B ∧
      9 * (U 9 s * ((U 9 s + 1) ^ s + s) + (U 9 s + 1) ^ s + U 9 s) + 9 ≤ g) : ∃ e, derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e (transcendence_main_conjectures.Y.zero_set_of_polynomials T η) := by
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  have : Countable dual_algebraic_closure_Q := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ dual_algebraic_closure_Q).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  have cut : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate s (transcendence_main_conjectures.Y.zero_set_of_polynomials T κ) := ⟨ev κ '' T, by
    rintro _ ⟨A, a, rfl⟩
    exact (ev_totalDegree_le κ A).trans (hT A a).1, Set.ext fun x => by
      simp only [transcendence_main_conjectures.Y.zero_set_of_polynomials, mem_setOf_eq, forall_mem_image, eval_ev_aeval_sum_elim]⟩
  obtain ⟨L, W, _, _, _, _, ξ, d, w, M, M', co, r, hd, ⟨o⟩, hξ, matrix_fderiv, h_m'_exists, index_three, ind, local_term_lattice_bound, embed_torsion, cons_none_inr_embedding, galois_root_adjoin, pair_relation_def, simple_weierstrass_curve, gt⟩ :=
    first opaque_result S_implies va cut h n.1 n.2.1 n.2.2.1 n.2.2.2.1
  have pr := prime_vanishing_implies_bound binomial_poly_def arbitrary_element_extension vanishing_ideal (g := g) (X := transcendence_main_conjectures.Y.zero_set_of_polynomials T κ) (κ := κ) (η := η) (by simpa using hs) hT n.2.2.2.2
    ((hκ.joint_filter (effective_complexity_bounds.independent_over_k.self η)).prop_antitone_in_c ((U_lower_bound 20 _).trans (U_lower_bound 35 _))) (fun _ => Iff.rfl) hξ
  clear n
  have g1 : g ≤ U 9 (U 9 (U 3 g)) := (U_lower_bound 3 g).trans ((U_lower_bound 9 _).trans (U_lower_bound 9 _))
  have integer_matrix_to_complex : card M ≤ m := (plus_two_bounded_by_l matrix_fderiv).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  have cM' : card M' ≤ m := (plus_two_bounded_by_l h_m'_exists).trans ((Nat.pow_le_pow_right (Nat.succ_pos B) (by simp; omega)).trans hm)
  clear hm
  have dynamical_system : card (Option (Option (Fin d)) × M ⊕ M') ≤ (s + 2) * m + m := by
    rw [Fintype.card_sum, Fintype.card_prod]
    exact add_le_add (Nat.mul_le_mul (by simp; omega) integer_matrix_to_complex) cM'
  generalize (s + 2) * m = q at square_cubic_bound dynamical_system
  obtain ⟨c', joint_filter, le'⟩ := extend_by_default cmp h_effective_transcendence (fun k E _ _ _ _ _ _ => transcendence_main_conjectures.delta_integrality_discriminant.Y.pair_shift k K E)
    (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r) (by omega) (hη.mono (by omega)) hκ
  obtain ⟨L', _, _, index_map_x, h_perm_four, -⟩ := perm_four_tuple (vanishingIdeal K {x | ∀ A ∈ T, aeval (Sum.elim η x) A = 0})
  have neg_varpi_le_xi : ∀ P, aeval index_map_x P = 0 ↔ ∀ x ∈ transcendence_main_conjectures.Y.zero_set_of_polynomials T η, eval x P = 0 := fun P => (SetLike.ext_iff.1 h_perm_four P).trans (by
    simp only [mem_vanishingIdeal_iff, aeval_eq_eval, transcendence_main_conjectures.Y.zero_set_of_polynomials])
  have c0 : card (ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) = card ι + card (Option (Option (Fin d)) × M ⊕ M') := Fintype.card_sum
  have c1 : card (Fin N) = N := Fintype.card_fin N
  have c2 : card (Fin d) = d := Fintype.card_fin d
  obtain ⟨iterated_covering_nonvanishing, hR'⟩ := trace_and_rank_formula binomial_poly_def arbitrary_element_extension (τ := ι ⊕ (Option (Option (Fin d)) × M ⊕ M')) (M := M) (M' := M') (g := g) (T := T)
    (X := transcendence_main_conjectures.Y.zero_set_of_polynomials T κ) (X' := transcendence_main_conjectures.Y.zero_set_of_polynomials T η) (ξ := ξ) (index_map_x := index_map_x)
    (z := Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) (z' := Sum.elim η c')
    Sum.inl (fun o m => Sum.inr (Sum.inl (o, m))) (fun m => Sum.inr (Sum.inr m))
    (fun A h => (hT A h).mono (by omega)) (fun m hm => (matrix_fderiv m hm).trans_lt (by omega))
    (fun m hm => (h_m'_exists m hm).trans_lt (by omega)) (by omega) joint_filter (fun _ => Iff.rfl) hξ (fun _ => Iff.rfl) neg_varpi_le_xi index_three ind local_term_lattice_bound
  refine last_active_index neg_varpi_le_xi (fun o => comap_valuation (Sum.elim η c' ∘ fun m : M => Sum.inr (Sum.inl (o, m)))) o iterated_covering_nonvanishing hR' fun W' _ _ v instance_transfer zmod_to_int_lift evaluate_over_D =>
    transfer_generic_to_witness opaque_theorem_in_namespace_Y down sub (r := r) (r' := Sum.elim η c' ∘ fun m : M' => Sum.inr (Sum.inr m)) embed_torsion instance_transfer cons_none_inr_embedding zmod_to_int_lift (fun P hP => ?_) galois_root_adjoin evaluate_over_D pair_relation_def simple_weierstrass_curve gt
  exact (aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim κ (Sum.elim (fun q : Option (Option (Fin d)) × M => co q.1 q.2) r)) P).symm.trans
    (le' ((aeval_rename (fun m => Sum.inr (Sum.inr m)) (Sum.elim η c') P).trans hP))

theorem final_assembly_of_transcendence_height_properties (opaque_result : transcendence_main_conjectures.S.transcendence_basis_embedding_bound) (S_implies : transcendence_main_conjectures.S.principal_ideal_degree_bound) (opaque_theorem_in_namespace_Y : transcendence_main_conjectures.Y.specialization_preservation_bounded_degree_implications) (down : derivation_approximation_framework.height_property_simplified_transfer) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (binomial_poly_def : effective_complexity_bounds.ranking_property) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property)
    (vanishing_ideal : effective_complexity_bounds.effective_vanishing_ideal) (cmp : effective_complexity_bounds.property_closed_under_supremum) (h_effective_transcendence : effective_complexity_bounds.effective_transcendence_bounds) : transcendence_main_conjectures.Y.prop_transfer_solution_existence := by
  intro va
  refine ⟨fun s => U 35 (U 20 (U 9 (U 9 (U 3 (99 * (tower_bound_product s + 1)))))), bound, ?_⟩
  intro s K ι _ _ _ _ _ N T κ hs hT η hη hκ h
  obtain ⟨e, h⟩ := h
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds, main_hypotheses_chain_one⟩ := tower_bound_ordering s
  have poincare_series_poincare_series_automorphic_2 : N ≤ s := (Nat.le_add_left N _).trans hs
  have h_cubic_analytic_bound : (N + 1) * (case_analysis_map s + 2) ^ N ≤ (s + 1) * (case_analysis_map s + 2) ^ s :=
    Nat.mul_le_mul (Nat.succ_le_succ poincare_series_poincare_series_automorphic_2) (Nat.pow_le_pow_right (Nat.succ_pos _) poincare_series_poincare_series_automorphic_2)
  have product_bound_cubic : (s + 2) ^ 2 ^ (N + 16) ≤ case_analysis_map s :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right poincare_series_poincare_series_automorphic_2 16))
  refine mid opaque_result S_implies opaque_theorem_in_namespace_Y down sub binomial_poly_def arbitrary_element_extension vanishing_ideal cmp h_effective_transcendence va (c := case_analysis_map s) (B := tower_bound_intermediate s) (m := max_valuation s) (g := 99 * (tower_bound_product s + 1)) hs hT hη hκ h
    le_rfl ?_ ⟨product_bound_cubic, n1, ?_, h_cubic_analytic_bound.trans ?_, ?_⟩
  all_goals
    clear h_cubic_analytic_bound product_bound_cubic hκ
    omega

end transcendence_main_conjectures.transcendence_basis_height_assembly.Y
