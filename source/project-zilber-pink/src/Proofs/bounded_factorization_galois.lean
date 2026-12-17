import Proofs.galois_stability_bound_framework
import Proofs.number_field_covering_bounds
import Proofs.polynomial_vanishing_approximation
import Proofs.bounded_equivalence_classes
import Proofs.rank_bound_monotonicity

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.automorphic_pair_conclusion
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic MvPolynomial fast_growing_bounds_algebraic.main_structure_graded_algebra_evaluation_complex analytic_homogeneous_polynomial_framework
open K (sc_reaches_class transcendental_witness class_bounded_equivalence sc_from_ack_two bounded_equivalence_monotone count_in_set)
theorem bounded_mv_polynomial_matrix_rank {κ μ : Type} [Fintype κ] [Fintype μ] {b : ℕ} {a : μ → MvPolynomial κ ℂ} (h : ∀ m, analytic_path_structure b (a m)) : hermitian_complex_structure ℂ b (cauchy_approximation a) := fun j =>
  ⟨rename (·, ()) (a j.1), tower_exp_and_integral_bounds.rank_preserved_under_injective_rename (Prod.mk_left_injective ()) (h _), fun y => (eval_rename (·, ()) (fun j => y j.1) _).symm⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem col_dot_symm (alternating_form : K.bounded_equivalence_instance_one) {κ : Type} [Fintype κ] {r l b : ℕ} (B : growth_param_conditions b) (c : Fintype.card κ ≤ b) (r1 : r ≤ b) (l1 : l ≤ b)
    {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : ∀ m, analytic_path_structure b (a m)) {Y : (κ → ℂ) → Prop} (d : complex_invariance b Y) {𝒢 : Set (MvPolynomial κ ℂ)}
    (g : ∀ P ∈ 𝒢, analytic_path_structure b P) : complex_invariance (A 30 b) fun p : Unit × (Fin r → ℂ) => ∃ u, Y u ∧ (∀ (s : ℂ) (P : 𝒢), cauchy_approximation (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ cauchy_approximation a u = s • fun m : Fin r × Fin r => p.2 m.1 * p.2 m.2 ^ l := by
  have := alternating_form.sc_from_ack_two B
  have : sc_reaches_class (sc_from_ack_two B) (Fintype.card κ) 0 := ⟨c⟩
  have : sc_reaches_class (sc_from_ack_two B) r 0 := ⟨r1⟩
  have : sc_reaches_class (sc_from_ack_two B) l 0 := ⟨l1⟩
  have := (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two B) (bounded_mv_polynomial_matrix_rank h)).comp
  have := fun P : 𝒢 => (transcendental_witness.of_exists_and_bound (s := sc_from_ack_two B) (bounded_mv_polynomial_matrix_rank (a := fun _ : Unit => P.1) fun _ => g _ P.2)).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := sc_from_ack_two B) d).comp
  exact bounded_equivalence_monotone (sc_from_ack_two B) 30

theorem holds_bounded_factorization_and_galois_approximation (alternating_form : K.bounded_equivalence_instance_one) (witt_ideal : K.lie_ideal_nerette_bound) (fl : K.bounded_set_finiteness) (bounded_complex_number_property_holds_root_norm_and_integrality : K.bounded_complex_number) : approximation_existence_galois_stability_and_bound_framework := by
  rintro D κ _ r θ θ' Θ k l a b _ h B c r1 l1 pa d ⟨𝒢, g, rfl⟩
  have I := ((witt_ideal Unit (Fin r) _ _ () ((sc_from_ack_two B).f_preserves_bound 30) (count_in_set (sc_from_ack_two B) _ 30) ((Fintype.card_fin r).trans_le (r1.trans (tower_exp_and_integral_bounds.bound_A_monotone 30 b)))
    (col_dot_symm alternating_form B c r1 l1 pa d g)).2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  have e : {x : Fin r → ℂ | ∃ u, u ∈ differential_matrix_data D.X θ ∧ (∀ (s : ℂ) (P : 𝒢), cauchy_approximation (fun _ : Unit => P.1) (s • u) = 0) ∧
      ∃ s : ℂ, ¬s = 0 ∧ cauchy_approximation a u = s • fun m : Fin r × Fin r => x m.1 * x m.2 ^ l} =
      differential_matrix_data {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ := Set.ext fun x => by
    constructor
    · rintro ⟨_, ⟨y, u, t, t0, rfl⟩, z, s, s0, e⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      obtain ⟨j, n⟩ := Function.ne_iff.1 (h.inv y u).1
      have q : ∀ i, s * (x i * x j ^ l) = t ^ k * (s' * (Θ y i * Θ y j ^ l)) := fun i =>
        (congrFun e (i, j)).symm.trans ((theta_series_lie_algebra.hom_preserves_smul (h.hom.2 _) t _).trans (congrArg _ (congrFun e' (i, j))))
      have w : t ^ k * s' * Θ y j ^ l ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ t0) s1) (pow_ne_zero _ n)
      have v : s * x j ^ l ≠ 0 := fun v => mul_ne_zero w n (by linear_combination x j * v - q j)
      refine ⟨y, ⟨u, fun P m s => ?_⟩, _, div_ne_zero w v, funext fun i => ?_⟩
      · have := congrFun (z (s / t) ⟨P, m⟩) ()
        rwa [smul_smul, div_mul_cancel₀ _ t0] at this
      · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v]
        linear_combination q i
    · rintro ⟨y, ⟨u, z⟩, t, t0, rfl⟩
      obtain ⟨s', s1, e'⟩ := h.par y u
      refine ⟨_, ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩, fun s P => funext fun _ => z _ P.2 s, s' / t ^ (l + 1),
        div_ne_zero s1 (pow_ne_zero _ t0), e'.trans (funext fun m => ?_)⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  replace I := (congrArg (fun Z => vanishingIdeal ℂ Z = Ideal.span {f ∈ vanishingIdeal ℂ Z | analytic_path_structure ((sc_from_ack_two B).tower_10_pow_100 39) f}) e).mp I
  obtain ⟨-, -, η, a1, -, -, a3, -⟩ := fl _ {z | vanishing_ideal_cone_geometry ((sc_from_ack_two B).tower_10_pow_100 39) z} ((sc_from_ack_two B).f_preserves_bound 39) fun _ h => h
  have fin_n_vector := fun G : MvPolynomial (Fin r) ℂ => fin_n_vector (c := (sc_from_ack_two B).tower_10_pow_100 40) (G := G) bounded_complex_number_property_holds_root_norm_and_integrality a3 (count_in_set (sc_from_ack_two B) _ 60) (count_in_set (sc_from_ack_two B) _ 60)
  refine ⟨η, frame_e_is_root_of_cubic (tower_exp_and_integral_bounds.denominator_monotone a1 ((sc_from_ack_two B).up (i := 40) (j := 60))), {H | spectral_gap_data (A 60 b) H ∧ ∀ x ∈ differential_matrix_data {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ,
    eval (s • θ y) P = 0} Θ, aeval (fun o => o.elim η x) H = 0}, fun _ h => h.1, Set.ext fun y => and_congr_right fun u =>
      ⟨fun z H m x v => m.2 x ?_, fun z G m s => ?_⟩⟩
  · rw [h.cone y u] at v
    obtain ⟨_, rfl, v⟩ := v
    exact ⟨_, ⟨u, z⟩, v⟩
  have g2 : vanishingIdeal ℂ (differential_matrix_data {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0} Θ) ≤ RingHom.ker (eval (Θ y)) :=
    I.trans_le (Ideal.span_le.2 fun f v => let ⟨H, s, e⟩ := fin_n_vector f v.2
      (e _).1 (z H ⟨s, fun x w => (e x).2 (v.1 x w)⟩ _ ((h.cone y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩)))
  obtain ⟨-, t, j, P, p1, p2, two_pow_le_ack_three⟩ := h.inv y u
  refine one_smul ℂ (s • θ y) ▸ (row_update_single G _).2 (fun n o => ?_) 1 one_ne_zero
  have v := homogeneousComponent_isHomogeneous n G
  have z' : ∀ x ∈ {y ∈ D.X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}, eval (θ x) (homogeneousComponent n G) = 0 :=
    fun x u => (row_update_single G _).1 (fun s _ => u.2 G m s) n o
  generalize homogeneousComponent n G = G at v z'
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (two_pow_le_ack_three x u).2 z
    rw [theta_series_lie_algebra.eval_bind_eval, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (two_pow_le_ack_three x u).1 i, mul_comm], theta_series_lie_algebra.hom_preserves_smul v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have : eval (Θ y) (bind₁ P G * P t) = 0 := g2 (by
    rintro _ ⟨x, u, s, -, rfl⟩
    exact (theta_series_lie_algebra.hom_preserves_smul ((v.aeval P p1).mul (p1 t)) s _).trans (mul_eq_zero_of_right _ ((map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (z' x u))))))
  exact (theta_series_lie_algebra.hom_preserves_smul v s _).trans (mul_eq_zero_of_right _
    ((key y u p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)))
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.automorphic_pair_conclusion
