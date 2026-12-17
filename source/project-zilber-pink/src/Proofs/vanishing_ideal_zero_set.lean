import Proofs.connectedness_defect
import Proofs.polynomial_growth_bounds_4
import Proofs.bounded_equivalence_classes
import Proofs.invariant_set_trichotomy

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Q.H
open MvPolynomial fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex fast_growing_bounds_algebraic.B.separating_model_data Set Pointwise
variable {B : Type} {r N : ℕ} (X : Set B) (φ : B → Fin r → ℂ)
def definable_by_bounded_degree_polynomials (𝒢 : Set (MvPolynomial (Fin r) ℂ)) : Set B := {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0}
def differential_matrix_data (W : Set B) : Set (Fin r → ℂ) := {x | ∃ y ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • φ y}
abbrev vector_entries_in_subring (W : Set B) := vanishingIdeal ℂ (differential_matrix_data φ W)
variable {X φ} {W Z : Set B} {𝒢 𝒢' : Set (MvPolynomial (Fin r) ℂ)} {P f g : MvPolynomial (Fin r) ℂ} {x x' : Fin r → ℂ}
  {p : Ideal (MvPolynomial (Fin r) ℂ)}
theorem mem_vanishing_ideal_iff_eval_zero : P ∈ vector_entries_in_subring φ W ↔ ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0 :=
  ⟨fun h y u s s0 => h _ ⟨y, u, s, s0, rfl⟩, fun h _ ⟨y, u, s, s0, e⟩ => (congrArg (eval · P) e).trans (h y u s s0)⟩
theorem vanishing_ideal_antitone (h : W ⊆ Z) : vector_entries_in_subring φ Z ≤ vector_entries_in_subring φ W := fun _ a => mem_vanishing_ideal_iff_eval_zero.2 fun y u => mem_vanishing_ideal_iff_eval_zero.1 a y (h u)
theorem zero_set_antitone_in_polynomials (h : 𝒢 ⊆ 𝒢') : definable_by_bounded_degree_polynomials X φ 𝒢' ⊆ definable_by_bounded_degree_polynomials X φ 𝒢 := fun _ a => ⟨a.1, fun P b => a.2 P (h b)⟩
theorem subset_of_ideal_containment (x : W ⊆ X) (h : p ≤ vector_entries_in_subring φ W) : W ⊆ definable_by_bounded_degree_polynomials X φ p := fun y u => ⟨x u, fun _ a => mem_vanishing_ideal_iff_eval_zero.1 (h a) y u⟩
theorem special_set_monotone (h : vector_entries_in_subring φ (definable_by_bounded_degree_polynomials X φ 𝒢) ≤ p) : definable_by_bounded_degree_polynomials X φ p ⊆ definable_by_bounded_degree_polynomials X φ 𝒢 := zero_set_antitone_in_polynomials fun P a => h (mem_vanishing_ideal_iff_eval_zero.2 fun _ u => u.2 P a)
theorem zero_set_monotone_in_span (h : p = Ideal.span 𝒢) : definable_by_bounded_degree_polynomials X φ 𝒢 ⊆ definable_by_bounded_degree_polynomials X φ p := subset_of_ideal_containment (sep_subset _ _) (h.le.trans (Ideal.span_le.2 fun P a =>
  mem_vanishing_ideal_iff_eval_zero.2 fun _ u => u.2 P a))
theorem probability_x (n : W.Nonempty) (x : W ⊆ X) (h : ∀ f g, W ⊆ definable_by_bounded_degree_polynomials X φ {f} ∪ definable_by_bounded_degree_polynomials X φ {g} → W ⊆ definable_by_bounded_degree_polynomials X φ {f} ∨ W ⊆ definable_by_bounded_degree_polynomials X φ {g}) : (vector_entries_in_subring φ W).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun a => n.elim fun y u => by simpa using mem_vanishing_ideal_iff_eval_zero.1 a y u 1 one_ne_zero, fun {f g} a =>
    (h f g fun y u => ?_).imp (fun l => mem_vanishing_ideal_iff_eval_zero.2 fun y u => (l u).2 f rfl) fun l => mem_vanishing_ideal_iff_eval_zero.2 fun y u => (l u).2 g rfl⟩
  have k : ∀ (P : MvPolynomial (Fin r) ℂ) s, (aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) P).eval s = eval (s • φ y) P := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => rw [map_add, Polynomial.eval_add, a, b, map_add]
    | mul_X p i a => rw [map_mul, Polynomial.eval_mul, a, map_mul, aeval_X, eval_X, Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm _ s]; rfl
  have z : ∀ f, aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) f = 0 → y ∈ definable_by_bounded_degree_polynomials X φ {f} := fun f e =>
    ⟨x u, fun P a s _ => by rw [← k, a, e, Polynomial.eval_zero]⟩
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (Polynomial.funext fun s => (k _ s).trans
    ((eval_smul_zero_forall (mem_vanishing_ideal_iff_eval_zero.1 a y u) s).trans Polynomial.eval_zero.symm)))).imp (z f) (z g)
theorem injectivity_outside_I (l : 1 ≤ N) (e : Eqv base_scale_factor N () x () x') (h : analytic_path_structure N P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : Fin r → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (Fin r × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (rename_preserves_coeff_bound (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem dimension_preserved_under_zero_set (l : 1 ≤ N) (d : complex_invariance N (· ∈ differential_matrix_data φ X)) (h : ∀ P ∈ 𝒢, analytic_path_structure N P) : complex_invariance N (· ∈ differential_matrix_data φ (definable_by_bounded_degree_polynomials X φ 𝒢)) := by
  rintro _ _ _ x' e ⟨y, u, s, s0, rfl⟩
  obtain ⟨y', u', s', s1, rfl⟩ := d _ _ _ _ e ⟨y, u.1, s, s0, rfl⟩
  refine ⟨y', ⟨u', fun P a t t0 => ?_⟩, s', s1, rfl⟩
  have := (row_update_single P (s' • φ y')).2 (fun n k => (injectivity_outside_I l e ⟨(homogeneousComponent_isHomogeneous n P).totalDegree_le.trans (k.trans (h P a).1),
    fun m => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [(h P a).2 m, tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds l]⟩).1 ((row_update_single P (s • φ y)).1 (fun t t0 => by
        rw [smul_smul]; exact u.2 P a _ (mul_ne_zero t0 s0)) n k)) _ (div_ne_zero t0 s1)
  rwa [smul_smul, div_mul_cancel₀ _ s1] at this
theorem cardinality_of_function_space (σ : Type) [Fintype σ] : to_lex_ordering ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem def_dense_subspace_set (b : growth_param_conditions N) (c : r ≤ N) (d : complex_invariance N (· ∈ differential_matrix_data φ W)) (h : p ∈ insert (vector_entries_in_subring φ W) (vector_entries_in_subring φ W).minimalPrimes) :
    p = Ideal.span {f ∈ p | analytic_path_structure (A 11 N) f} := by
  have : sc_reaches_class (sc_from_ack_two b) (to_lex_ordering ℂ (Fin r → ℂ)) 0 := ⟨((cardinality_of_function_space _).trans (Fintype.card_fin r)).trans_le c⟩
  have := ((holds_free_lattice_evaluation.witt_ideal Unit (Fin r) (A 2 N) (fun a => a.2 ∈ differential_matrix_data φ W) () (gl_scaling_invariance.tower_one_lower_bound b) (count_in_set (sc_from_ack_two b) _ 2) ((Fintype.card_fin r).le.trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c))
    (class_bounded_equivalence.up (j := 2) ((class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) d).comp (Unit × (Fin r → ℂ)) Prod.snd _)).h).2 p h).2 (·.elim)
  rwa [gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence] at this
variable {C : Set B → Prop} (cl : ∀ 𝒢, C (definable_by_bounded_degree_polynomials X φ 𝒢)) (cast_vec_int_to_rat : ∀ V, C V → ∃ 𝒢, V = definable_by_bounded_degree_polynomials X φ 𝒢)
include cl cast_vec_int_to_rat
theorem divisor_x_is_variable (x : Z ⊆ X) (m : p ∈ (vector_entries_in_subring φ Z).minimalPrimes) (n : (definable_by_bounded_degree_polynomials X φ p).Nonempty) : nat_le_mul_class C (definable_by_bounded_degree_polynomials X φ p) := by
  classical
  refine ⟨cl _, n, fun U V a b l => by_contra fun k => ?_⟩
  obtain ⟨𝒜, rfl⟩ := cast_vec_int_to_rat U a
  obtain ⟨ℬ, rfl⟩ := cast_vec_int_to_rat V b
  obtain ⟨f, f1, f2⟩ := not_subset.1 fun h => k (.inl (zero_set_antitone_in_polynomials h))
  obtain ⟨g, g1, g2⟩ := not_subset.1 fun h => k (.inr (zero_set_antitone_in_polynomials h))
  obtain ⟨T, t⟩ : ∃ T : Finset (Ideal _), ∀ q, q ∈ T ↔ q ≠ p ∧ q ∈ (vector_entries_in_subring φ Z).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vector_entries_in_subring φ Z)).toFinset.erase p, fun q => by rw [Finset.mem_erase, Finite.mem_toFinset]⟩
  have : Ideal.span {f * g} ⊓ T.inf id ≤ p := le_trans (fun u h => mem_vanishing_ideal_iff_eval_zero.2 fun y o => by
    have o' := singleton_subset_iff.2 o
    have := probability_x (φ := φ) (singleton_nonempty y) (o'.trans x) fun _ _ => by simp only [singleton_subset_iff]; exact id
    obtain ⟨q, q_bracket_bound, pm_identity⟩ := Ideal.exists_minimalPrimes_le (vanishing_ideal_antitone (φ := φ) o')
    rcases eq_or_ne q p with rfl | e
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h.1
      intro s s0
      rw [map_mul, map_mul]
      exact mul_eq_zero_of_right _ (mul_eq_zero.2 ((l (subset_of_ideal_containment (o'.trans x) pm_identity rfl)).imp (·.2 f f1 s s0) (·.2 g g1 s s0)))
    · exact mem_vanishing_ideal_iff_eval_zero.1 (pm_identity (Finset.inf_le (f := id) ((t q).2 ⟨e, q_bracket_bound⟩) h.2)) y rfl) m.1.2
  rcases m.1.1.inf_le.1 this with h | h
  · exact (m.1.1.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).1 h)).elim f2 g2
  · obtain ⟨q, q_bracket_bound, pm_identity⟩ := m.1.1.inf_le'.1 h
    exact ((t q).1 q_bracket_bound).1 (pm_identity.antisymm (m.2 ((t q).1 q_bracket_bound).2.1 pm_identity))
theorem maximal_element_preserves_predicate {G : Type} [Group G] [MulAction G B] {Λ : Subgroup G} {T j C' S S' K K'} (q : equivariance_data Λ T j C C' S S' K K') (b : growth_param_conditions N) (c : r ≤ N)
    (d : complex_invariance N (· ∈ differential_matrix_data φ X)) (h : ∀ P ∈ 𝒢, analytic_path_structure N P) (i : galois_span Λ (definable_by_bounded_degree_polynomials X φ 𝒢) ⊆ definable_by_bounded_degree_polynomials X φ 𝒢) (w : Maximal (fun Y => nat_le_mul_class C' Y ∧ Y ⊆ definable_by_bounded_degree_polynomials X φ 𝒢) W) :
    complex_invariance (A 11 N) (· ∈ differential_matrix_data φ W) := by
  obtain ⟨Y, a, rfl⟩ := q.swap_sum_components w.1.1
  rintro _ _ _ x' e ⟨_, ⟨γ, g, y, u, rfl⟩, s, s0, rfl⟩
  have o := q.C_compact_preserved_under_action g a
  have l : γ • Y ⊆ definable_by_bounded_degree_polynomials X φ 𝒢 := subset_group_action_span.trans ((orbit_invariant g).le.trans w.1.2)
  have := probability_x (φ := φ) o.2.1 (l.trans (sep_subset _ _)) fun _ _ => o.2.2 _ _ (cl _) (cl _)
  obtain ⟨p, m, k⟩ := Ideal.exists_minimalPrimes_le (vanishing_ideal_antitone (φ := φ) l)
  have t := subset_of_ideal_containment (l.trans (sep_subset _ _)) k
  obtain ⟨y', u', z⟩ := dimension_preserved_under_zero_set (𝒢 := {f ∈ p | analytic_path_structure (A 11 N) f}) (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by decide)) (fast_growing_bounds_algebraic.F.tower_pred_monotone d (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl)) (fun _ => And.right) _ _ _ _ e
    ⟨_, zero_set_antitone_in_polynomials (fun _ => And.left) (t (smul_mem_smul_set u)), s, s0, rfl⟩
  exact ⟨y', w.2 ⟨q.sbo (divisor_x_is_variable cl cast_vec_int_to_rat (sep_subset _ _) m (o.2.1.mono t)), (orbit_monotone_connected_decomposition_group_action (special_set_monotone m.1.2)).trans i⟩ ((orbit_invariant g).ge.trans (orbit_monotone_connected_decomposition_group_action t))
    (subset_group_action_span (zero_set_monotone_in_span (def_dense_subspace_set b c (dimension_preserved_under_zero_set (le_trans (by decide) b) d h) (.inr m)) u')), z⟩

end fast_growing_bounds_algebraic.Q.H
