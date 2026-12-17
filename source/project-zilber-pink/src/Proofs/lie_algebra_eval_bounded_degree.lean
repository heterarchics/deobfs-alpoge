import Proofs.alg_indep_transfer
import Proofs.ackermann_algebraic_closure
import Proofs.valuation_order_ranking

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace fast_growing_bounds_algebraic.K.R
open MvPolynomial Matrix Function tower_exp_and_integral_bounds P
variable {R n : ℕ} {β σ τ : Type} [derivation_basis_structure ℂ β] [Fintype σ] [Fintype τ]
instance {b : growth_param_conditions R} : class_preserves_equivalence valuation_subring_relation (sc_from_ack_two b) := NonnegMulHom.field_base_ranking_condition.sc_from_ack_two b
theorem eval_preserves {a : σ → ℂ} {c : β} (h : triangular_group_structure ℂ n a c) (x) : lie_algebra_data n a (derivation_basis_structure.e (K := ℂ) c x) := by
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  rw [preserved_under_complex_map] at s
  obtain ⟨p, d, q, e⟩ := opt Q
  have e : ∀ t, p.eval₂ (aeval a : _ →ₐ[algebraic_closure_Q_in_C] ℂ) t = ev (a, t) (map (algebraMap algebraic_closure_Q_in_C ℂ) Q) := fun t => (e ℂ a t).trans
    ((congrArg (eval₂ _ · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans (eval_map ..).symm)
  exact ⟨p, d.trans s.1, fun l => ⟨(q l).1.trans s.1, fun m => ((q l).2 m).elim fun m' r => r ▸ s.2 m'⟩, (e _).trans z, fun r => o (by
    rw [← e, Polynomial.eval₂_eq_eval_map]; exact (congrArg _ r).trans Polynomial.eval_zero)⟩
section
variable {B C : Type} [CommRing B] [Algebra algebraic_closure_Q_in_C B] [CommRing C] [Algebra algebraic_closure_Q_in_C C] {a : σ → B} {c : B}
omit [Fintype σ]
theorem monotone_in_Y_symplectic_intertwining (h : lie_algebra_data n a c) (l : n ≤ R) : lie_algebra_data R a c := h.imp fun _ q => ⟨q.1.trans l, fun i => mv_poly_height_bound_mono (q.2.1 i) l, q.2.2⟩
theorem injective_hom_iff {ψ : B →ₐ[algebraic_closure_Q_in_C] C} (i : Injective ψ) : lie_algebra_data n (ψ ∘ a) (ψ c) ↔ lie_algebra_data n a c := exists_congr fun p => by
  rw [(eval_map_commute_homomorphism ψ a p).1, (eval_map_commute_homomorphism ψ a p).2, map_eq_zero_iff ψ i, Polynomial.map_ne_zero_iff i]
end
variable (b : growth_param_conditions R) (s : Fintype.card σ ≤ R)
include b s
theorem unit_avoidance_subset (witt_ideal : lie_ideal_nerette_bound) (t : Fintype.card τ ≤ R) {S : (σ → ℂ) → Prop} (h : complex_invariance R S) {a} (m : S a)
    (l : ∀ w, S w → ∀ P : MvPolynomial σ algebraic_closure_Q_in_C, aeval a P = 0 → aeval w P = 0) {c : τ → ℂ} (u : ∀ x, lie_algebra_data R a (c x)) (P : MvPolynomial (σ ⊕ τ) algebraic_closure_Q_in_C)
    (z : aeval (Sum.elim a c) P = 0) : P ∈ Ideal.span {Q | analytic_path_structure (A 21 R) Q ∧ aeval (Sum.elim a c) Q = 0} := by
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨s⟩
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨t⟩
  choose p d q e o using u
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) h).comp
  have := fun x => (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two b) (eval2_coeff_bounded_algebraic b s (d x) (q x))).comp₂ (g := fun (w : σ → ℂ) (t : ℂ) => (p x).eval₂ (aeval w : _ →ₐ[algebraic_closure_Q_in_C] ℂ) t)
  have D : complex_invariance (A 12 R) fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w.2 ∘ .inl) : _ →ₐ[algebraic_closure_Q_in_C] ℂ) (w.2 (.inr x)) = 0 :=
    bounded_equivalence_monotone (sc_from_ack_two b) 12
  obtain ⟨J, g, le, k⟩ := root_in_subring_closure_with_valuation (Z := {w | S (w ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[algebraic_closure_Q_in_C] ℂ) (w (.inr x)) = 0}) (c := c)
    ⟨m, e⟩ (fun w y => l _ y.1) (fun w y => y.2) o
  have := (((witt_ideal Unit (σ ⊕ τ) _ _ () (A_j_is_valid_bound b 12) (count_in_set (sc_from_ack_two b) _ 12) (count_in_set (sc_from_ack_two b) _ 12) D).2 J (.inr g)).2 nofun).le (k P z)
  refine ideal_membership_descent_algebraic_closure_and_lie_algebra (L := ℂ) (Ideal.span_mono ?_ this)
  rintro f ⟨v, y⟩
  obtain ⟨Q, y', rfl⟩ := lift y
  exact ⟨Q, ⟨mv_poly_height_bound_mono y' (localization_at_prime_derivation_existence_localization 9 12 R).le, (aeval_map_algebraMap ℂ _ Q).symm.trans (le _ v)⟩, rfl⟩
theorem rep {S : (σ → ℂ) × ℂ → Prop} (h : complex_invariance R S) {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (e : ∀ w, S w → w.2 = eval w.1 P) :
    ∃ Q : MvPolynomial σ algebraic_closure_Q_in_C, analytic_path_structure (A 19 R) Q ∧ Q.support ⊆ P.support ∧ ∀ w, S w → w.2 = aeval w.1 Q := by
  classical
  have : sc_reaches_class (sc_from_ack_two b) _ 0 := ⟨s⟩
  have c : sc_reaches_class (sc_from_ack_two b) (Fintype.card P.support) 2 := ⟨(support_card_le_bound d).1.trans (count_in_set (sc_from_ack_two b) _ 2)⟩
  have := fun m x => (⟨(support_card_le_bound d).2 m x⟩ : sc_reaches_class (sc_from_ack_two b) _ 0)
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two b) h).comp
  obtain ⟨κ, u, v⟩ := (fiber_relation_step_up (A_j_is_valid_bound b 2) (function_finite_dimensional_bound c.le) (j := 12) (c := fun m => P.coeff m.1)
    (S := fun κ : P.support → ℂ => ∀ w, S w → w.2 = ∑ m, κ m * ∏ x, w.1 x ^ m.1 x) (approx_relation_monotone_approximation_and_algebraic_transfer (bounded_equivalence_monotone (sc_from_ack_two b) 14) (localization_at_prime_derivation_existence_localization 12 2 R).ge) fun w y => by
      rw [e w y, eval_eq', ← Finset.sum_coe_sort]).1
  have g : ∀ m, (∑ x : P.support, monomial x.1 (κ x)).coeff m = if o : m ∈ P.support then κ ⟨m, o⟩ else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with o
    · rw [Fintype.sum_eq_single (⟨m, o⟩ : P.support) fun x y => if_neg (mt Subtype.ext y), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg fun y : x.1 = m => o (y ▸ x.2)
  have g' : (∑ x : P.support, monomial x.1 (κ x)).support ⊆ P.support := fun m y => by_contra fun o => mem_support_iff.1 y ((g m).trans (dif_neg o))
  obtain ⟨Q, y, z⟩ := lift (n := A 19 R) ⟨R_le_A_j_R _ ((totalDegree_le_of_support_subset g').trans d), fun m => by
    rw [g]; split_ifs with o; exacts [denominator_monotone (v (⟨m, o⟩, ())) (localization_at_prime_derivation_existence_localization 17 2 R).le, zero_bounded_tower_exp_and_integral_bounds (iterate_R_ge_two (A_j_is_valid_bound b 19))]⟩
  refine ⟨Q, y, support_map_of_injective Q (algebraMap algebraic_closure_Q_in_C ℂ).injective ▸ z ▸ g', fun w o => ?_⟩
  rw [u w o, ← aeval_map_algebraMap ℂ, z]
  simp [aeval_monomial, Finsupp.prod_fintype]
theorem filter_characterization_via_valuation (fl : matrix_coefficient_valuation) {μ : Type} (t : Fintype.card τ ≤ R) {M : Matrix μ τ (MvPolynomial σ algebraic_closure_Q_in_C)} (h : ∀ i j, analytic_path_structure R (M i j)) :
    Ab (A 3 R) fun _ V => ∀ L : IntermediateField ℚ ℂ, (∀ z, vanishing_ideal_cone_geometry R z → z ∈ L) → ∀ x, (∀ i a, (((M *ᵥ x) i).coeff a).1 ∈ V ∧
      (((M *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L := fun p hp l V v L c x u => by
  have e : M.map (map (algebraMap algebraic_closure_Q_in_C ℂ)) *ᵥ (map (algebraMap algebraic_closure_Q_in_C ℂ) ∘ x) = fun i => map (algebraMap algebraic_closure_Q_in_C ℂ) ((M *ᵥ x) i) :=
    funext fun i => (RingHom.map_mulVec ..).symm
  obtain ⟨y, f, g⟩ := fl σ μ τ R (M.map (map (algebraMap algebraic_closure_Q_in_C ℂ))) b s t (fun i j => preserved_under_complex_map.2 (h i j)) p hp l V v _ fun i a => by rw [e, coeff_map]; exact (u i a).1
  exact gcd_in_span_bound V (L.toSubfield.comap (algebraMap algebraic_closure_Q_in_C ℂ)) (fun i j a => c _ (algebraic_element_preserved_forward _ ((h i j).2 a))) (fun i a => (u i a).2) g (f.trans e)

end fast_growing_bounds_algebraic.K.R
