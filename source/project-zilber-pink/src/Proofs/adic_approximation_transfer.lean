import Proofs.langlands_determinant_bounds
import Proofs.adic_matrix_approximation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius NumberField
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound)
theorem sequence_property_transfer_adic_matrix_approximation {F : ℕ → ℕ} (g : fast_growing_bounds_algebraic.fast_growing_structure F) (term_soudpy : galois_descent_framework.schwarz_vanishing_approximation) (opaque_theorem_with_five_hypotheses : fast_growing_bounds_algebraic.M.ad_image_span_condition F) : fast_growing_bounds_algebraic.M.p_adic_approximation_property_valuation_frobenius_approximation (fast_growing_bounds_algebraic.iterate_99 F) := by
  intro D M R sd lm sc_inv_lam_pow_c
  have ch := g.prod_pow_units sd.1
  have lv := fun N => (field_property_instance D N).1
  let G := (fun γ : gl_int D.n => γ.1 ^ 1) '' D.tag_of M
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ F (F R) ∧ ∀ (A : Type) [CommRing A] W, (∀ g ∈ one_point_measure_def A '' G, Commute W g) →
      ∀ x, Commute W ((c : A) • ad D.L A x) := by
    refine ⟨(F R).factorial, Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), g.bounded_factorial_instance (F R), fun A _ W h x => ?_⟩
    rw [ad, Finset.smul_sum]
    refine .sum_right _ _ _ fun i _ => ?_
    obtain ⟨s, c, q, r⟩ := opaque_theorem_with_five_hypotheses D M R sd lm sc_inv_lam_pow_c i
    choose! z hz using fun γ (m : γ ∈ s) => show ∃ z : ℤ, (z : ℚ) = (((F R).factorial : ℕ) : ℤ) * c γ by
      obtain ⟨w, e⟩ := Nat.dvd_factorial (c γ).pos ((fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (fast_growing_bounds_algebraic.M.prop_implies_succ (q γ m).2)).2.2.2.2.2.2 _ rfl).1
      exact ⟨w * (c γ).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
    generalize (((F R).factorial : ℕ) : ℤ) = t at hz
    have : t • D.L.c i = ∑ γ ∈ s, z γ • γ.1 := norm_injective (by
      rw [map_zsmul, ← show ad D.L ℚ (Pi.single i 1) = one_point_measure_def ℚ (D.L.c i) by simp [ad, Pi.single_apply], r, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun γ m => by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ t, ← Int.cast_smul_eq_zsmul ℚ (z γ), hz γ m, smul_smul]; rfl)
    rw [smul_comm, Int.cast_smul_eq_zsmul, show t • (D.L.c i).map Int.cast = _ from (map_zsmul (one_point_measure_def A) t _).symm, this, map_sum]
    refine (Commute.sum_right _ _ _ fun γ m => ?_).smul_right _
    rw [map_zsmul]
    exact (h _ ⟨_, ⟨γ, (q γ m).1, pow_one _⟩, rfl⟩).smul_right _
  have c2 := fast_growing_bounds_algebraic.M.determinant_bound_for_integer_matrix g (show fast_growing_bounds_algebraic.growth_param_conditions (F R) from ch.1.trans ch.2.1) (sd.2.1.1.trans ch.2.1) (E := transpose_relation D.L ℤ) (fast_growing_bounds_algebraic.M.det_minor_abs_bound g sd)
  replace c2 : ((transpose_relation D.L ℤ).det * c).natAbs ≤ fast_growing_bounds_algebraic.iterate_99 F R := (Int.natAbs_mul _ _).trans_le ((g.mul (F (F (F R))) c2).trans (by omega))
  have κ : ∀ (A : Type) [CommRing A], (transpose_relation D.L A).det = ((transpose_relation D.L ℤ).det : ℤ) := fun A _ => ((Int.castRingHom A).map_det (transpose_relation D.L ℤ)).symm
  replace c0 : (transpose_relation D.L ℤ).det * c ≠ 0 := mul_ne_zero (fun z => M_nonsingular (R := ℚ) D.mem (by simp [κ ℚ, z])) c0
  refine ⟨_, c2, Int.natAbs_pos.2 c0, fun p v a N₁ i δ u u' hp e1 ⟨t0, _, β, hβ, b, b', bounded_of_succ⟩ _ _ w cast_vec_int_to_rat => ?_⟩
  obtain ⟨Δ, d1⟩ : ∃ Δ, one_point_measure_def ℚ Δ = p ^ i • δ := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (bounded_of_succ a b).1).trans (nsmul_eq_mul _ _).symm⟩
  obtain ⟨Δ', d2⟩ : ∃ Δ, one_point_measure_def ℚ Δ = p ^ i • β := ⟨of fun a b => _, Matrix.ext fun a b =>
    (Rat.coe_int_num_of_den_eq_one (bounded_of_succ b a).2).trans (nsmul_eq_mul _ _).symm⟩
  have k : ∀ (A : Type) [CommRing A] (N : ℕ) (π : sq_matrix D.n A), 0 < N → (N : A) = 0 → (∀ v, Commute π (ad D.L A v)) → Commute π (one_point_measure_def A (u N)) →
      Commute π (one_point_measure_def A Δ') → (∀ γ ∈ D.tag_of M, Commute π (one_point_measure_def A γ.1) ∧ ∃ d d' : gl_int D.n, one_point_measure_def A ((d⁻¹ * γ ^ 1).1 - 1) * π = 0 ∧ int_vec_to_rat d' * δ = δ * int_vec_to_rat d ∧
        one_point_measure_def A (u N * d.1 - d'.1 * u N) * π = 0) → one_point_measure_def A (((transpose_relation D.L ℤ).det * c * (p ^ i) ^ 5) • (p ^ i • u N - Δ)) * π = 0 := fun A _ N π triangular_action_conditions z p1 p2 two_pow_le_ack_three h => by
    have j : ∀ {Δ Δ' δ β}, one_point_measure_def ℚ Δ = p ^ i • δ → one_point_measure_def ℚ Δ' = p ^ i • β → δ * β = (1 : sq_matrix D.n ℚ) → one_point_measure_def A Δ * one_point_measure_def A Δ' = ((p ^ i : ℕ) : A) ^ 2 • 1 :=
      fun {Δ Δ' _ _} a b c => by
        rw [← map_mul, show Δ * Δ' = (p ^ i) ^ 2 • 1 from norm_injective (by rw [map_mul, a, b, smul_mul_smul_comm, c, map_nsmul, map_one, sq]),
          map_nsmul, map_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    have := index_type_constructor (hc A) (unit_property_mod_N w triangular_action_conditions z).2 (unit_property_mod_N w triangular_action_conditions z).1 (j d1 d2 b') (j d2 d1 b) (ext_galois_basis fun x => congrArg _ (norm_injective (by
      rw [map_nsmul, map_mul, map_mul, RingHom.mapMatrix_apply _ (ad _ _ _), RingHom.mapMatrix_apply _ (ad _ _ _), ← good_filter, ← good_filter, ← map_submodule_by_linear,
        ← RingHom.mapMatrix_apply, d2, smul_mul_assoc, hβ.1, smul_mulVec, ad_eq_linear_map (_ • _), map_nsmul, smul_mul_smul_comm, smul_smul]; rfl)))
      p1 p2 two_pow_le_ack_three (by
        rintro _ ⟨_, ⟨γ, m, rfl⟩, rfl⟩
        obtain ⟨c, d, d', e1, e2, g_inverse_lipschitz⟩ := h γ m
        refine ⟨map_pow (one_point_measure_def A) _ _ ▸ c.pow_right 1, one_point_measure_def A d.1, one_point_measure_def A d'.1, ?_, ?_, by rwa [map_sub, map_mul, map_mul, sub_mul, sub_eq_zero] at g_inverse_lipschitz⟩
        · have := congrArg (one_point_measure_def A d.1 * ·) e1
          simp only [← mul_assoc, ← map_mul, mul_sub, Units.val_mul, Units.mul_inv, one_mul, mul_one, mul_zero] at this
          rwa [map_sub, sub_mul, sub_eq_zero, eq_comm] at this
        · rw [← map_mul, ← map_mul, show d'.1 * Δ = Δ * d.1 from norm_injective (by
            rw [map_mul, map_mul, d1, mul_smul_comm, smul_mul_assoc]; exact congrArg _ e2)])
    rw [map_zsmul, map_sub, map_nsmul, smul_mul_assoc, ← Int.cast_smul_eq_zsmul A, ← Nat.cast_smul_eq_nsmul A, ← this, κ A]
    congr 1; simp
  refine ⟨fun N triangular_action_conditions h => ?_, fun h j x x1 c0_prime_bound l => ?_⟩
  · have n1 : N₁ ≠ 0 := fun z => c0 (by simpa [z] using e1)
    have n0 := mul_pos triangular_action_conditions (Nat.pos_of_ne_zero n1)
    obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.one_lt.ne'
    have z : ((N * N₁ : ℕ) : ZMod N') = 0 := by simp [r]
    have := k _ _ 1 n0 z (fun _ => .one_left _) (.one_left _) (.one_left _) fun γ m => ⟨.one_left _, by
      obtain ⟨d, d', e1, e2, ⟨k, Z, g_inverse_lipschitz⟩, -⟩ := h γ m
      refine ⟨d, d', by rw [map_sub, matrix_hom_well_defined_mod_N z ((lv _ _).1 e1.1).2, sub_self, zero_mul], e2, ?_⟩
      rw [pow_zero, mul_one, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at g_inverse_lipschitz
      have := congrArg (one_point_measure_def (ZMod N')) (norm_injective (a₁ := p ^ k • (u _ * d.1 - d'.1 * u _)) (a₂ := (N * N₁) • Z) (by
        rw [map_nsmul, map_nsmul, map_sub, map_mul, map_mul]; exact g_inverse_lipschitz))
      rwa [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N'), ← Nat.cast_smul_eq_nsmul (ZMod N'), z, zero_smul,
        ((ZMod.isUnit_iff_coprime _ _).2 ((hp.coprime_iff_not_dvd.2 q).pow_left k)).smul_eq_zero, ← mul_one (one_point_measure_def _ _)] at this⟩
    rw [mul_one] at this
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using fun x y => show (N : ℤ) ∣ p ^ s * p ^ a * (p ^ i) ^ 5 * (Δ x y - p ^ i * u N x y) by
      have t := mul_dvd_mul_left ((p : ℤ) ^ s) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (eval_grid_pair this x y)).trans
        (mul_dvd_mul_right (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _) _))
      rw [← Nat.cast_pow, ← Nat.cast_mul, ← r, e1, Nat.cast_mul] at t
      refine (mul_dvd_mul_iff_right (Nat.cast_ne_zero.2 n1)).1 ?_
      convert ((mul_dvd_mul_right ((w.galois_equivariant_pair_implies_approx_sequence N _ n0 (dvd_mul_right _ _)).1 x y) N₁).mul_left (-(p ^ s * p ^ a * (p ^ i) ^ 6))).sub t using 1
      simp only [Matrix.sub_apply, Matrix.smul_apply]; simp; ring
    refine ⟨s + a + i * 6, of Z, Matrix.ext fun x y => ?_⟩
    have a1 := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds x y)
    have a2 := eval_grid_pair d1 x y
    simp at a1 a2 ⊢
    rw [← a1, a2]; ring
  obtain ⟨N, ι, _, y, z, triangular_action_conditions, h1, h2⟩ := proj term_soudpy D
  obtain ⟨s, N', q, r⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero (Int.natAbs_ne_zero.2 c0) triangular_action_conditions.ne') p hp.one_lt.ne'
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = j + (s + i * 6) := ⟨_, rfl⟩
  let π : sq_matrix D.n v.V := ∑ k, (⟨_, dense_subfield_structure_def.integral_in_valuation_subring v.V (h1 k).1⟩ : v.V) • one_point_measure_def _ (z k)
  let f := Ideal.Quotient.mk (Ideal.span {(p : v.V) ^ J})
  have m : ∀ {A : Type} [CommRing A] (g : v.V →+* A), (∀ B, g.mapMatrix (one_point_measure_def _ B : sq_matrix D.n _) = one_point_measure_def A B) ∧
      g.mapMatrix π = ∑ k, g ⟨_, dense_subfield_structure_def.integral_in_valuation_subring v.V (h1 k).1⟩ • one_point_measure_def A (z k) := fun g =>
    ⟨fun B => Matrix.ext fun _ _ => by simp, Matrix.ext fun _ _ => by simp [π, Matrix.sum_apply]⟩
  obtain ⟨h2, h3, h4⟩ := h2 _ (m v.V.subtype).2
  have z0 : ((p ^ J : ℕ) : _ ⧸ Ideal.span {(p : v.V) ^ J}) = 0 := by
    rw [← map_natCast f, Nat.cast_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have cm : ∀ B, Commute (v.V.subtype.mapMatrix π) (le_pow_base_bound (one_point_measure_def ℚ B)) → Commute (f.mapMatrix π) (one_point_measure_def _ B) := fun B c => (m f).1 B ▸ Commute.map
    (map_injective Subtype.val_injective (show v.V.subtype.mapMatrix _ = v.V.subtype.mapMatrix _ by
      rw [map_mul, map_mul, (m _).1]; convert c.eq <;> (ext; simp))) _
  have off : ∀ α β B, bounded_prime_predicate v D J α β → one_point_measure_def ℚ B = α - β → one_point_measure_def _ B * f.mapMatrix π = 0 := fun α β B o e => Matrix.ext fun a b => by
    obtain ⟨t, t1, t2⟩ := o ((v.V.subtype.mapMatrix π).col b) (fun a => (π a b).2) (fun y m => funext fun a => eval_grid_pair (h3 y m) a b) a
    rw [← (m f).1, ← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨⟨t, t1⟩, Subtype.ext ?_⟩)
    simpa [← e, mulVec, dotProduct, mul_apply] using t2
  have := k _ _ (f.mapMatrix π) (pow_pos hp.pos J) z0 (fun x => (m f).2 ▸ .sum_left _ _ _ fun k _ => (commute_int_cast_ad (h1 k).2 x).smul_left _)
    ((m f).2 ▸ .sum_left _ _ _ fun k _ => Commute.smul_left (show _ = _ by
      rw [← map_mul, ← map_mul, matrix_hom_well_defined_mod_N z0 (cast_vec_int_to_rat _ (h1 k).2 _ (pow_pos hp.pos J))]) _)
    (cm _ (by rw [d2, show le_pow_base_bound (p ^ i • β) = p ^ i • le_pow_base_bound β from map_nsmul (Rat.castHom ℂ).mapMatrix _ β]; exact (h2 _ _ b hβ).smul_right _)) fun γ a =>
      ⟨cm _ (h2 _ _ (gl_int_to_matrix_R_inv γ).1 ((field_property_instance D M).2 γ ((lv _ _).1 a).1).2.2), by
        obtain ⟨d, d', e1, e2, -, g_inverse_lipschitz⟩ := h J γ a
        rw [one_mul] at g_inverse_lipschitz
        exact ⟨d, d', off _ _ _ e1.2 (by rw [map_sub, map_one]; rfl), e2, off _ _ _ g_inverse_lipschitz (by rw [map_sub, map_mul, map_mul]; rfl)⟩⟩
  rw [← (m f).1, ← map_mul] at this
  choose t ht using fun a b => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (eval_grid_pair this a b))
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using (w.galois_equivariant_pair_implies_approx_sequence (p ^ j) _ (pow_pos hp.pos J) (pow_dvd_pow p (left_kernel_of_one_minus_eps ▸ le_self_add))).1
  have a1 := congrFun (congrArg (fun B => v.V.subtype.mapMatrix B *ᵥ x) (Matrix.ext ht : _ = (p : v.V) ^ J • of t)) l
  rw [map_mul, (m _).1, ← mulVec_mulVec, h4 x c0_prime_bound] at a1
  have a2 : ∀ b, (Δ l b : ℂ) = p ^ i * δ l b := fun b => by simpa using congrArg (Rat.cast : ℚ → ℂ) (eval_grid_pair d1 l b)
  have a3 : ∀ b, (u (p ^ j) l b : ℂ) = p ^ j * Z l b + u (p ^ J) l b := fun b => by
    simpa [sub_eq_iff_eq_add] using congrArg (Int.cast : ℤ → ℂ) (one_point_weighted_sum_probabilistic_independence_bounds l b)
  obtain ⟨ε, a_le_t_minus_invR_times_J_with_Q⟩ := Int.dvd_natAbs.2 (dvd_refl ((transpose_relation D.L ℤ).det * c))
  have ackermann_bound_by_A := congrArg (fun a : ℕ => ((a : ℤ) : ℂ)) r
  simp only [Nat.cast_mul, a_le_t_minus_invR_times_J_with_Q] at ackermann_bound_by_A
  have n0 : (N' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun z => q (z ▸ dvd_zero p)
  refine ⟨∑ b, -(ε * (N' : ℂ)⁻¹ * t l b + Z l b) * x b, sum_mem fun b _ => mul_mem (neg_mem (add_mem (mul_mem (mul_mem (intCast_mem _ _)
    (cell_lifting_data.T.inv_mem' _ (nonunit_iff_valuation_lt_one hp v.lt q).not_lt)) (t l b).2) (intCast_mem _ _))) (x1 b), mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (s + i * 6)
      (Nat.cast_ne_zero.2 hp.ne_zero)) n0) ?_⟩
  rw [← sub_eq_zero, ← mul_zero (-ε : ℂ), ← sub_eq_zero.2 a1]
  simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp [a2, a3] at ackermann_bound_by_A ⊢
  rw [show (p : ℂ) ^ J = p ^ j * p ^ (s + i * 6) by rw [left_kernel_of_one_minus_eps, pow_add]]
  linear_combination (p ^ i) ^ 6 * (u (p ^ J) l b - δ l b) * x b * ackermann_bound_by_A + p ^ (s + i * 6) * p ^ j * ε * t l b * x b * mul_inv_cancel₀ n0

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.X
