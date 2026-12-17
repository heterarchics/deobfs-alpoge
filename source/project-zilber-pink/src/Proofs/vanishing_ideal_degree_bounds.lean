import Proofs.orbit_decomposition_hypotheses
import Proofs.prime_ideal_vanishing_height
import Proofs.rank_bound_monotonicity
import Proofs.sc_iterate_growth

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.H.matrix_eigenvalue_lattice
open MvPolynomial fast_growing_bounds_algebraic fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open fast_growing_bounds_algebraic.K (sc_from_ack_two count_in_set)

theorem zeta_eval_triple {κ : Type} [Fintype κ] {R : ℕ} (b : 1 ≤ R) {q : Ideal (MvPolynomial κ ℂ)} (k : q = Ideal.span {f ∈ q | analytic_path_structure R f}) :
    complex_invariance R fun x : κ → ℂ => ∀ f ∈ q, eval x f = 0 := fun _ x _ x' u h => by
  obtain ⟨ι, j, e⟩ : ∃ ι : κ → derivation_basis_structure.ι ℂ (κ → ℂ), Function.Injective ι ∧ ∀ (a : κ → ℂ) f, ev a (rename ι f) = eval a f :=
    ⟨fun i => (i, ()), fun _ _ => congrArg Prod.fst, fun a f => eval_rename _ _ f⟩
  have : Ideal.span {f ∈ q | analytic_path_structure R f} ≤ RingHom.ker (eval x') := Ideal.span_le.2 fun f ⟨i, p⟩ => by
    have : ev x (rename ι f) = ev x (C 0) ↔ ev x' (rename ι f) = ev x' (C 0) := u _ _ (rank_preserved_under_injective_rename j p) (constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds b))
    rw [e, e, ev, ev, eval_C, eval_C] at this
    exact this.1 (h f i)
  exact fun f i => this (k.le i)
theorem degree_bound_preservation_vanishing_ideal_approximation_3 (witt_ideal : K.lie_ideal_nerette_bound) {κ : Type} [Fintype κ] {R : ℕ} {S T : (κ → ℂ) → Prop} (b : growth_param_conditions R) (c : Fintype.card κ ≤ R) (d : complex_invariance R S) {q}
    (o : q ∈ (vanishingIdeal ℂ {x | S x}).minimalPrimes) (e : ∀ x, T x ↔ S x ∧ ∀ f ∈ q, eval x f = 0) : complex_invariance (A 9 R) T := by
  have k := ((witt_ideal Unit κ R (fun p => S p.2) () b (Nat.zero_le _) c fun _ _ _ _ u => d _ _ _ _ (equiv_preserves_second_component u)).2 q (.inr o)).2 (·.elim)
  have l := bound_A_monotone 9 R
  generalize A 9 R = R' at k l ⊢
  exact fun _ x _ x' u h => (e x').2 ⟨d _ _ _ _ (K.P.equiv_monotone_scale u l) ((e x).1 h).1, zeta_eval_triple (le_trans (K.P.iterate_R_ge_two b) l) k _ _ _ _ u ((e x).1 h).2⟩
theorem swap_sum_components (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (witt_ideal : K.lie_ideal_nerette_bound) : composition_compatibility := fun P κ _ X θ 𝒯 _ _ _ m b c y z d =>
  let ⟨_, o, e⟩ := ultrametric_alg_closed_embedding n1 (proj_second_component P κ X θ 𝒯 m).1 y z
  degree_bound_preservation_vanishing_ideal_approximation_3 witt_ideal b c d o e
theorem coordinate_membership {ι : Type} [Fintype ι] {x : ι → ℂ} {R : ℕ} (b : growth_param_conditions R) (h : good_triples_height.is_compatible_galois_descent_and_valuation_bounds x R R) (i) : vanishing_ideal_cone_geometry (A 9 R) (x i) := by
  obtain ⟨k, _, y, l, e, t⟩ := h
  have p : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  obtain ⟨n, n0, a, P, p0, p1, p2, two_pow_le_ack_three⟩ := small (x := y i) l ((Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (y j))
    (Finset.mem_univ i)).trans (((div_le_iff₀ p).1 t).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) R.cast_nonneg)))
  have g : growth_param_conditions (A 8 R) := b.trans (bound_A_monotone 8 R)
  have u : vanishing_ideal_cone_geometry (A 8 R) ((n : k) * y i) := ⟨P, p0, p1.trans (bound_A_monotone 8 R), fun j => (p2 j).trans (Int.ofNat_le.2 (count_in_set (sc_from_ack_two b) _ 8)), two_pow_le_ack_three⟩
  have v : vanishing_ideal_cone_geometry (A 8 R) ((n : ℤ) : k) := alpha_k_is_integer ((Nat.abs_cast n).trans_le (Int.ofNat_le.2 (a.trans (count_in_set (sc_from_ack_two b) _ 8)))) (le_trans (by decide) g)
  have w := denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (property_preserved_under_inverse v) u (le_trans (by decide) g)) ((iterated_map_bound_bounded_k g).trans_eq (A_composition_law_bounded_growth_height_transcendence 1 8 R))
  rw [Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0)] at w
  exact e i ▸ K.P.algebraic_element_preserved_forward (algebraMap k ℂ) w

end diophantine_approximation_bounds_7.H.matrix_eigenvalue_lattice
