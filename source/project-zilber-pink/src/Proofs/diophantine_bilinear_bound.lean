import Proofs.matrix_entry_uniform_bounds
import Proofs.rational_span_subset

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
open bilinear_form_shift_operator (map_int_to_rat)
theorem symmetric_relation_swap {n c : ℕ} (H : ∀ (W : nat_le_mul_class n) X, involutive_structure W X → bounded_rational_submodule W ((X + 2) ^ c)) : ∀ (V : nat_le_mul_class n) X, bounded_rational_submodule V X → involutive_structure V ((X + 2) ^ c) := by
  intro V X h
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot_product x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | cast_vec_int_to_rat a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (lift_equiv (W := dot_product w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (cast_vec_int_to_rat a ∈ ⨅ x ∈ V, dot_product x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (lift_equiv (W := dot_product x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
end almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
open almost_complex_lattice_automorphic.bounded_lattice_approximation (embedding_mul_vec)
attribute [local irreducible] fast_growing_bounds_algebraic.A
set_option maxSynthPendingDepth 3
variable {D : data_bundle_almost_complex_lattice_automorphic}
theorem quadratic_form_ratio_bounded {n s : ℕ} {M : sq_matrix n ℝ} (h : ∀ i j, |M i j| ≤ s) (u x : vec_2 n ℝ) : ‖toBilin' M u x‖ ≤ (n * (n * s) : ℕ) * ‖u‖ * ‖x‖ := by
  have a : ∀ (f g : Fin n → ℝ) (a b : ℝ), (∀ i, |f i| ≤ a) → (∀ i, |g i| ≤ b) → |f ⬝ᵥ g| ≤ n * (a * b) := fun f g a b p q =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans_eq (by simp))
  rw [toBilin'_apply', Real.norm_eq_abs]
  exact (a u (M *ᵥ x) ‖u‖ _ (fun i => norm_le_pi_norm u i) fun i => a (M i) x s ‖x‖ (h i) fun j => norm_le_pi_norm x j).trans_eq
    (by push_cast; ring)
open Polynomial in
theorem ramsey_exists_extension (ke : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.bounded_kernel_degree_bound) {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (sz : fast_growing_bounds_algebraic.gl_scaling_invariance.spectral_gap_data D normalized_valuation_ratio_diophantine_approximation_and_valuation) (t₀ : vec_2 D.n ℤ) (ht : ∀ i, |t₀ i| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 35 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ V y (B : ℕ), D.compatible_tau_lie V y → bounded_rational_submodule V B → ∃ (l : ℤ) (w : vec_2 D.n ℤ), 0 < l ∧ cast_vec_int_to_rat w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • cast_vec_int_to_rat t₀ - cast_vec_int_to_rat w) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  have hn := sz.1
  obtain ⟨a, _, ha⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.shifted_value (ke (D.n + 1) (fast_growing_bounds_algebraic.A 1 normalized_valuation_ratio_diophantine_approximation_and_valuation) (fast_growing_bounds_algebraic.gl_scaling_invariance.tower_one_lower_bound f_preserves_bound) (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)) (i := 21)
  obtain ⟨b, _, hb⟩ := ke D.n normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound hn
  replace hb := symmetric_relation_swap hb
  obtain ⟨K, _, hK⟩ : ∃ K ≤ fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ p : Fin D.n × Fin D.n, max (transpose_relation D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs ≤ K :=
    (fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.exists_uniform_bound_on_matrix_entries f_preserves_bound sz).elim fun _ k => ⟨_, le_rfl, fun p => max_le ((k.2 p).trans k.1)
      (fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ht _))))⟩
  have K1 : ∀ i j, |transpose_relation D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H', H⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : nat_le_mul_class (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (dot_product (transpose_relation D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (cast_vec_int_to_rat t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (transpose_relation D.L ℚ *ᵥ x) (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : vec_2 (D.n + 1) ℚ) (r : ℤ) (s : vec_2 D.n ℤ), p ⬝ᵥ cast_vec_int_to_rat (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ cast_vec_int_to_rat s :=
    fun p r s => Fin.sum_univ_succ _
  have star_pair_index : ∀ {n} (u : vec_2 n ℤ), cast_vec_int_to_rat (-u) = -cast_vec_int_to_rat u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : vec_2 (D.n + 1) ℚ) (s : vec_2 D.n ℤ), p ⬝ᵥ cast_vec_int_to_rat (Fin.cons (t₀ ⬝ᵥ transpose_relation D.L ℤ *ᵥ s) (-(transpose_relation D.L ℤ *ᵥ s))) =
      (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ) ⬝ᵥ transpose_relation D.L ℚ *ᵥ cast_vec_int_to_rat s := fun p s => by
    have val_D_L : transpose_relation D.L ℚ *ᵥ cast_vec_int_to_rat s = cast_vec_int_to_rat (transpose_relation D.L ℤ *ᵥ s) := (bounded_lattice_approximation.embedding_mul_vec _ _).symm
    have determinant_nat_abs : ∀ u : vec_2 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = cast_vec_int_to_rat t₀ ⬝ᵥ cast_vec_int_to_rat u := fun u => by simp [dotProduct, cast_vec_int_to_rat]
    rw [e0, val_D_L, determinant_nat_abs, star_pair_index, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have swap_flag := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ transpose_relation D.L ℤ *ᵥ s) (-(transpose_relation D.L ℤ *ᵥ s))) '' {a | cast_vec_int_to_rat a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(transpose_relation D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => extract_witness_from_existential_bounded_field_degree_framework (K1 i) q.2
      exact Fin.cases ((extract_witness_from_existential_bounded_field_degree_framework K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      lift_equiv (W := (dot_product (p 0 • cast_vec_int_to_rat t₀ - p ∘ Fin.succ)).comap (transpose_relation D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, triangular_action_conditions, d⟩, -⟩ := le_H_plus_one_times_pi D V y h
  obtain ⟨u, u1, double_submodule_via_product⟩ := d t₀
  obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ : ∃ p : vec_2 (D.n + 1) ℤ, cast_vec_int_to_rat p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 triangular_action_conditions.ne' : (N : ℚ) ≠ 0) (lift_equiv (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) swap_flag
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (cast_vec_int_to_rat u))).2 ⟨u1, double_submodule_via_product⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [star_pair_index]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 two_pow_le_ack_three)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) two_pow_le_ack_three))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result
attribute [local irreducible] fast_growing_bounds_algebraic.A
set_option maxSynthPendingDepth 3
open Polynomial in
theorem main_claim_60_from_20_analytic_polynomial_approximation : fast_growing_bounds_algebraic.galois_descent_iterated_bounds.nonvanishing_integer_point := fun ke D normalized_valuation_ratio_diophantine_approximation_and_valuation f_preserves_bound sz pt => by
  obtain ⟨t₀, ht, h0⟩ := pt
  replace h0 : ∀ x ∈ D.X, ‖x‖ ≤ -fixed_subfield_def D (int_to_rat_coe (cast_vec_int_to_rat t₀)) x := h0
  have hn := sz.1
  obtain ⟨c₁, _, pj⟩ := ramsey_exists_extension ke f_preserves_bound sz t₀ ht
  obtain ⟨s₀, _, hs⟩ := fast_growing_bounds_algebraic.galois_descent_iterated_bounds.B.exists_uniform_bound_on_matrix_entries f_preserves_bound sz
  obtain ⟨K, _, hA⟩ : ∃ K ≤ fast_growing_bounds_algebraic.A 5 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ u x, ‖toBilin' (transpose_relation D.L ℝ) u x‖ ≤ (K : ℝ) * ‖u‖ * ‖x‖ := ⟨D.n * (D.n * s₀), by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound,
    quadratic_form_ratio_bounded fun i j => by
      rw [show transpose_relation D.L ℝ i j = (transpose_relation D.L ℤ i j : ℤ) by simp [transpose_relation], ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs (i, j)⟩
  have hK := le_refl (K : ℝ)
  obtain ⟨c, H', H⟩ := fast_growing_bounds_algebraic.gl_scaling_invariance.polynomial_eval_growth_bound_lie_algebra_determinant_bounds ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.up ‹_› | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound), fun V y B κ P h sp weight_condition_commute_frobenius ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace weight_condition_commute_frobenius := weight_condition_commute_frobenius.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp weight_condition_commute_frobenius ⊢
  obtain ⟨l, w, p_adic_prime_nonzero, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := pj V y Y h sp
  obtain ⟨m, g, basis_product, g1, -, g2⟩ := ext_galois_basis (fun a => cast_vec_int_to_rat a ∈ V ∧ ∀ i, |a i| ≤ Y) (lift_equiv sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← one_point_weighted_sum_probabilistic_independence_bounds] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) w_of_EE_identity)))
  obtain ⟨ν, n1, shift_two⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • cast_vec_int_to_rat w + ∑ l, (ν l : ℚ) • cast_vec_int_to_rat (g l)) P ≠ 0 := by
    by_contra! z
    have := vanishing_set_decay_bound _ _ weight_condition_commute_frobenius z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : vec_2 D.n ℤ, ∑ l, (ν l : ℚ) • cast_vec_int_to_rat (g l) = cast_vec_int_to_rat s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [cast_vec_int_to_rat, Finset.sum_apply], fun i =>
      (extract_witness_from_existential_bounded_field_degree_framework (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (one_point_weighted_sum_probabilistic_independence_bounds ▸ Nat.mul_le_mul_right _ basis_product))⟩
  have cancellation_mod_three : cast_vec_int_to_rat s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at shift_two
  have e : ∀ (k : ℤ) (u : vec_2 D.n ℤ), cast_vec_int_to_rat (k • u + s) = (k : ℚ) • cast_vec_int_to_rat u + cast_vec_int_to_rat s := fun k u => funext fun i => by simp [cast_vec_int_to_rat]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -fixed_subfield_def D (int_to_rat_coe (cast_vec_int_to_rat (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : int_to_rat_coe (cast_vec_int_to_rat (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • int_to_rat_coe (cast_vec_int_to_rat t₀) + int_to_rat_coe (cast_vec_int_to_rat s) :=
      funext fun i => by simp [int_to_rat_coe, cast_vec_int_to_rat]
    have bound_iterated := hA (int_to_rat_coe (cast_vec_int_to_rat s)) x
    have k_leq_R_bound : ‖int_to_rat_coe (cast_vec_int_to_rat s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, int_to_rat_coe, cast_vec_int_to_rat, Rat.cast_intCast]; exact_mod_cast s2 i
    have card_le_two_pow_T := mul_le_mul_of_nonneg_right (mul_le_mul hK k_leq_R_bound (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have block_matrix_assembly := h0 x hx
    have le_two_pow_T := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast p_adic_prime_nonzero : (1 : ℝ) ≤ l) block_matrix_assembly (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at bound_iterated
    rw [fixed_subfield_def] at le_two_pow_T
    rw [e', fixed_subfield_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (int_to_rat_coe (cast_vec_int_to_rat s) ⬝ᵥ transpose_relation D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, c0_prime_bound⟩ := existence_bounded_trace_element (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ w_of_EE_identity) cancellation_mod_three) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, w_of_WEx_identity x hx, smul_zero]
  · refine ⟨_, x, x1, c0_prime_bound, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (W_cubed_zero i) (Int.natCast_nonneg _)
end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
