import Proofs.p_adic_jacobian_valuation
import Proofs.bounded_field_degree_2
import Proofs.galois_descent_valuation_3
import Proofs.galois_module_integrality
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic TrivSqZeroExt
section
variable {p n l m : ℕ} {H : frobenius_lift_framework.graded_structure n l} {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {a : matrix_inverse_data n m R}
end
theorem teichmuller_lift_extension_property (leaf_2 : loc_global_hypotheses) (typeclass_composition : lift_consistency_property) (fb : teichmuller_lift_step2) (hensel_lift_nilpotent : expressible_by_small_shifted_circuit.extension_property_galois_descent_and_valuation_bounds) (grp : unit_group_and_sato_tate_property_p_adic_valuation_galois_2) (coherence_axiom_holds : strong_equivalence_and_integral_property) : existence_of_extension_property_p_adic_valuation_galois_2 := fun D C g ite_choice => by
  obtain ⟨c1, -, typeclass_composition⟩ := typeclass_composition D C g ite_choice
  obtain ⟨c2, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨abs_le_one_cases, -, hensel_lift_nilpotent⟩ := hensel_lift_nilpotent D C g ite_choice
  obtain ⟨main_result_step_three, -, grp⟩ := grp D C g ite_choice
  obtain ⟨linear_bound_coefficient, -, coherence_axiom_holds⟩ := coherence_axiom_holds D C g ite_choice
  refine ⟨c1 + c2 + abs_le_one_cases + main_result_step_three + linear_bound_coefficient + 1, by omega, fun p hp e eg hc y u ⟨hy, ⟨T, hT, hν⟩, hq⟩ m0 => ?_⟩
  obtain ⟨γ, gamma_inv_map, lie_subalgebra_from_embedding⟩ := (grp p e eg (by omega)).2.2.2.1 _ _ _ m0
  replace typeclass_composition := typeclass_composition p e eg (by omega) 3
  replace hensel_lift_nilpotent := hensel_lift_nilpotent p e eg (by omega) 3
  replace coherence_axiom_holds := (coherence_axiom_holds p e eg (by omega)).2
  subst eg
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₁, h1⟩ := Function.ne_iff.1 (B.model.ne y hy)
  haveI : Nonempty _ := ⟨i₁⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => e.v.ν (C.θ 3 y i)
  have h2 : 0 < e.v.ν (C.θ 3 y i) := (e.v.ν.pos h1).trans_le (hi i₁)
  have h3 : ∀ j, e.v.ν (C.θ 3 y j / C.θ 3 y i) ≤ 1 := fun j => by rw [map_div₀]; exact div_le_one_of_le₀ (hi j) h2.le
  have ch : matrix_degree_bounded.matrix_inverse_data e.w C i y := ⟨hy, e.v.ν.pos_iff.1 h2, fun j => (e.valuation_power_set_bound _).2 (h3 j), T, hT, fun j hj => e.one_2 (by
    rw [frobenius_lift_framework.trace_JAJA, (ciSup_le hi).antisymm (le_ciSup (Finite.bddAbove_range fun i => e.v.ν (C.θ 3 y i)) i),
      ← div_eq_one_iff_eq (pow_pos h2 _).ne', ← map_pow, ← map_div₀, ← Finset.prod_const, ← Finset.prod_div_distrib,
      ← Finset.mul_prod_erase _ _ hj, map_mul] at hν
    exact (h3 j).antisymm (hν.ge.trans (mul_le_of_le_one_right (e.v.ν.nonneg _)
      ((e.valuation_power_set_bound _).1 (prod_mem fun k _ => (e.valuation_power_set_bound _).2 (h3 k))))))⟩
  have fx : ∀ i j, e.v.σ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j := fun i j => sub_eq_zero.1 (e.v.ν.eq_zero.1
    ((le_of_forall_pos_le_add fun ε h => by
      obtain ⟨q, k⟩ := hq i j _ (half_pos h)
      have := e.v.ν.sub_le (e.v.σ (C.θ 3 y i / C.θ 3 y j)) q (C.θ 3 y i / C.θ 3 y j)
      rw [e.v.ν.map_sub q, show ∀ a, e.v.σ a - (q : ℂ) = e.v.σ (a - q) from fun a => by rw [map_sub, map_ratCast], (e.v.fr _).1] at this
      linarith).antisymm (e.v.ν.nonneg _)))
  obtain ⟨a, ha, x, E, on, fr⟩ := e.full_system_cond.valuation_condition 1 i y one_pos ch fun j => e.lower_tail_sup.2 (by
    have := (e.v.fr _).2 (h3 j)
    rw [pow_one]
    rwa [fx, e.v.ν.map_sub] at this)
  obtain ⟨i₀, f, co, -⟩ := e.full_system_cond.fn 3 a ha
  let σ' : e.w.V →+* e.w.V := (e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
    (e.valuation_power_set_bound _).2 ((e.v.fr _).1.trans_le ((e.valuation_power_set_bound _).1 a.2))
  have sum_x_coords : σ'.comp x = x := by
    obtain ⟨y₁, E₁, one_le_I_one⟩ := e.full_system_cond.all a ha (σ'.comp x)
    have k := co _ _ _ on
    have matrix_right_inverse := co _ _ _ one_le_I_one
    obtain ⟨γ₀, p_adic_prime_nonzero, e0⟩ := (B.sep y₁ matrix_right_inverse.1.1 y hy).1 ⟨_, div_ne_zero k.1.2.1 matrix_right_inverse.1.2.1, funext fun j => by
      have : C.θ 3 y₁ j / C.θ 3 y₁ i₀ = C.θ 3 y j / C.θ 3 y i₀ := by rw [← matrix_right_inverse.2, ← fx, ← k.2]; rfl
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, mul_div_cancel₀ _ k.1.2.1]⟩
    refine ((a.p_adic_norm_bound x y E on y).1 ⟨i, ch, ch, fun _ _ _ => by simp⟩).unique ⟨⟨E₁ * matrix_degree_bounded.le_pow_base_bound (int_vec_to_rat γ₀)⁻¹, ((a.fr _ _ _ one_le_I_one).2.2 _ _).2
      ⟨γ₀, p_adic_prime_nonzero, e0, by rw [← K.eq_int_cast_map, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, K.left_inv_2 (K.unit_for p_adic_prime_nonzero), one_integral_extension_automorphism, Matrix.mul_one]⟩⟩, fun r => ?_⟩
      ⟨⟨E, on⟩, fun _ => by simp⟩
    have := Valuation.map_add_lt _ (fr r) (e.lower_tail_sup.2 ((e.v.fr _).2 ((e.valuation_power_set_bound _).1 (x r).2)))
    rw [pow_one, sub_add_sub_cancel', Valuation.map_sub_swap] at this
    exact this
  obtain ⟨h, h4, h5⟩ := e.full_system_cond.eta 3 a ha i₀ f co
  have p0 : (p : IsLocalRing.ResidueField e.w.V) = 0 := (map_natCast (IsLocalRing.residue _) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((e.w.V.valuation_lt_one_iff _).2 e.w.lt))
  obtain ⟨s, hs⟩ := twisted_discriminant ((IsLocalRing.residue _).comp x) a.d a.t a.dt (fun r hr => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    simp [p0]) f h h4 h5
  obtain ⟨ξ, rfl⟩ := hensel_lift_nilpotent a ha x (fun j => f (s j)) ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hs) fun j =>
    ⟨⟨⟨x (f (s j)), (e.hK.2 _).2 fun ε h => ((co _ _ _ on).2 (s j)).symm ▸ (hq _ _ ε h).elim fun q k =>
      ⟨q, SubfieldClass.ratCast_mem _ q, k⟩⟩, (x _).2⟩, rfl⟩
  have valuation_subring_exists : e.sigma_on_W.comp ξ = ξ := RingHom.ext fun r => Subtype.ext (Subtype.ext ((e.hK.1 _).trans
    (congrArg Subtype.val (DFunLike.congr_fun sum_x_coords r))))
  obtain ⟨φ, hφ⟩ := (typeclass_composition a ha).1
  obtain ⟨⟨G, constraint_function, mem_g_inr⟩, coeff_of_eval2_result⟩ := fb ⊤ p e.μ hp.out (by omega) (fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    show |e.H.wt i ⬝ᵥ e.μ| ≤ 1
    rw [abs_le]
    omega) _ _ _ ((typeclass_composition a ha).2 φ hφ).1 _ e.sigma_on_W ξ (leaf_2.2 p e.toLoc).2.1 (leaf_2.2 p e.toLoc).2.2.2.1
  have sc_from_growth : G.map e.sigma_on_W = G := mem_g_inr _ (by have := constraint_function.map e.sigma_on_W rfl; rwa [valuation_subring_exists] at this)
  have u : IsUnit (G.map e.W.subtype) := by
    obtain ⟨k, a, rfl⟩ := (coeff_of_eval2_result G constraint_function).1
    rw [Matrix.map_mul, weight_condition_commute_frobenius, diagonal_map (map_zero _)]
    refine (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => Ne.isUnit ?_)).mul (a.1.1.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have approx_of_leq_R : ∀ k ∈ unit_approximation_set D p 3, ∀ h, h = 1 → shift_le_x (⟨y, k, E⟩ : triplet_structure e) a (e.ι.comp ξ) h := fun k hk h e1 =>
    ⟨ha, ⟨⟨i, ch⟩, hk.1⟩, _, Eq.rfl' _, hk, E, on, by rw [e1, Matrix.one_mul]⟩
  have mk : structure_special_element_closure_congruence (⟨y, 1, E⟩ : triplet_structure e) 1 ((p : e.K) • (G.map e.W.subtype)⁻¹) := ⟨one_mem _, a, ξ,
    approx_of_leq_R 1 K.one_in_modular_set _ (Matrix.map_one _ (map_zero _) (map_one _)), φ, G, hφ, constraint_function, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.smul_mul, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 u).2]⟩
  have wn := (coherence_axiom_holds _ _ _ mk).2.1
  rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at wn
  refine ⟨E, _, γ, lie_subalgebra_from_embedding, rfl, ⟨1, one_mem _, isUnit_one, iff_nonneg.2 blockTriangular_one, mk⟩, ?_, gamma_inv_map, ⟨a, _, _, 1, approx_of_leq_R 1 K.one_in_modular_set _ rfl,
    approx_of_leq_R _ (K.modular_set_mul_closed K.one_in_modular_set gamma_inv_map) _ (Matrix.map_one _ (map_zero _) (map_one _)),
    fun r => (congrArg Subtype.val (DFunLike.congr_fun sum_x_coords r)).symm, y, _, γ, E, m0, lie_subalgebra_from_embedding, ?_⟩, wn⟩
  · rw [Nat.cast_smul_eq_nsmul]
    refine (map_nsmul e.σ.toRingHom.mapMatrix p _).trans (congrArg (p • ·) ((map_inv' u e.σ.toRingHom).trans (congrArg _ ?_)))
    exact congrArg (·.map e.W.subtype) sc_from_growth
  · rw [show γ * (1 : sq_matrix D.n (contraction_like_map p)) = 1 * γ by simp]
    exact Eq.rfl' _
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
