import Proofs.diagonal_unit_approximation
import Proofs.totally_real_embedding
import Proofs.orthogonal_idempotent_eigenvalues
import Proofs.exp_submodule_coordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open W (irreducibility_and_nonzero commutant_of_lie_element)
open NormedSpace (exp)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem common_denominator_for_rationals {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = d * f i :=
  ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
    exact ⟨(f i).num * k, by rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩⟩
theorem over_implies {R : Type} [CommRing R] {q : R} {ε : Rˣ} (h : q ∣ ε - 1) (k : ℤ) : q ∣ (ε ^ k : Rˣ) - 1 := by
  have e : Units.map (Ideal.Quotient.mk (Ideal.span {q})).toMonoidHom ε = 1 :=
    Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h))
  have e2 := congrArg Units.val ((map_zpow _ ε k).trans ((congrArg (· ^ k) e).trans (one_zpow k)))
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e2)
theorem weighted_idempotent_property {π : Fin 5 → sq_matrix D.n ℝ} {h : vec_2 D.n ℝ} (s : ∑ a, π a = 1)
    (p : ∀ a, ad D.L ℝ h * π a = wt a • π a ∧ π a * ad D.L ℝ h = wt a • π a) {T T' : sq_matrix D.n ℝ} (m : T ∈ compose_single D.L ℝ) (i : T' * T = 1) :
    matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (∑ a, π a * (T ^ 2) ^ wt a) := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie D.mem) (commutation_with_y0 m)
  have l1 : c.F (fun t => Real.log (t * t)) ∈ compose_single D.L ℝ := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 fun x => c.iterated_power_tower_bounded_height_finiteness c (φ := id) (fun a _ v e => by
    rw [mulVec_mulVec, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 m, ← mulVec_mulVec, e, mulVec_smul, id]) _
  have choice_q_H_pi_bound : exp (c.F fun t => Real.log (t * t)) = T ^ 2 := (c.exp _).trans ((c.ext (Real.exp ∘ fun t => Real.log (t * t)) (id * id) fun a ha => by exact Real.exp_log (x := a * a) (mul_self_pos.2
    fun z => by
      obtain ⟨v, v0, e⟩ := c.span_covers_top a ha
      exact v0 (by rw [← one_mulVec v, ← i, ← mulVec_mulVec, e, z, zero_smul, mulVec_zero]))).trans (by rw [map_mul, c.id, sq]))
  generalize c.F (fun t => Real.log (t * t)) = l at l1 choice_q_H_pi_bound
  have k : ∀ a, π a * (T ^ 2) ^ wt a = exp (l * ad D.L ℝ h) * π a := fun a => ext_iff_mulVec.2 fun y => by
    have e : ∀ v, π a *ᵥ (wt a • l) *ᵥ v = (l * ad D.L ℝ h) *ᵥ π a *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, (p a).1, mul_smul_comm, mul_smul_comm, pi_a_commutes_with_X s p (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 l1 h)]
    have := transfer_structure_congruence.adjoint_kernel_and_exponential_coordinate_bounds.ex_base_change (V := ⊤) (A := wt a • l) (y := y) (fun _ _ => trivial) trivial (fun v _ => e v) (e y)
    rwa [mulVec_sub, sub_left_inj, Matrix.exp_zsmul, choice_q_H_pi_bound, mulVec_mulVec, mulVec_mulVec] at this
  simp only [k]
  rw [← Finset.mul_sum, s, mul_one, ← ad_embed_eq_mapMatrix l1]
  exact exp_ad_preserves_data_structure D _

theorem approximate_decomposition_existence (s : irreducibility_and_nonzero D) (b : growth_param_conditions D) {a : D.cone_data_approximation_admissibility} (g : H.growth_data_exponential_sum_lattice_energy a) {P : ℕ} (P0 : 0 < P) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → gl_int D.n) (η : ι → sq_matrix D.n ℚ) (c : ι → ℚ), (∀ i, γ i ∈ D.tag_of 3 ∧ 0 ≤ c i ∧ η i ∈ commutant_of_lie_element D ∧
      ∀ j, int_vec_to_rat (γ i ^ P) *ᵥ cast_vec_int_to_rat (a.N j) = η i *ᵥ cast_vec_int_to_rat (a.N j)) ∧ ∑ i, (c i : ℝ) ≤ δ ∧ ∑ i, c i • η i = 1 ∧
        ∀ ω ∈ commutant_of_lie_element D, ∃ r : ι → ℚ, ∑ i, r i • η i = ω := by
  obtain ⟨K, _, _, _, ρ, h1, hρ⟩ := totally_real_number_field_embedding s b
  obtain ⟨π, h, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := braid_vector g
  have cm : ∀ x a, π a * ρ x = ρ x * π a := fun x => pi_a_commutes_with_X p2 pow_four_le_two_pow ((hρ _).2 ⟨x, rfl⟩ h)
  obtain ⟨G, hG⟩ : ∃ G : K → sq_matrix D.n ℚ, ∀ x, G x = ∑ a, π a * ρ ((x ^ 2) ^ wt a) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ x b y, G x * (π b * ρ y) = π b * ρ ((x ^ 2) ^ wt b * y) := fun x b y => by
    rw [hG, Finset.sum_mul, Finset.sum_eq_single b (fun a _ n => by rw [cm, mul_assoc, ← mul_assoc (π a), two_pow_le_ack_three, if_neg n, zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), cm, mul_assoc, ← mul_assoc (π b), two_pow_le_ack_three, if_pos rfl, ← mul_assoc, ← cm, mul_assoc, map_mul]
  have g2 : ∀ x, x ≠ 0 → G x * G x⁻¹ = 1 := fun x n => by
    rw [hG x⁻¹, Finset.mul_sum, ← p2]
    exact Finset.sum_congr rfl fun a _ => by rw [g1, ← mul_zpow, ← mul_pow, mul_inv_cancel₀ n, one_pow, _root_.one_zpow, map_one, mul_one]
  have eta2_over_eta3_cubed : ∀ x (k : ℕ), G x ^ k * π 4 = π 4 * ρ ((x ^ 2) ^ (2 * k)) := fun x k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, g1, show wt 4 = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add, mul_add_one, add_comm]
  let φ : sq_matrix D.n ℚ →+* sq_matrix D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have analytic_zeta_polynomial_dependence_result : ∀ x, x ≠ 0 → matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D (φ (G x)) := fun x n => by
    have inv_apply_2 : ∀ y, (φ.comp ρ) y⁻¹ = ((φ.comp ρ) y)⁻¹ := fun y => by
      rcases eq_or_ne y 0 with rfl | n
      · rw [_root_.inv_zero, map_zero, Matrix.inv_zero]
      · exact (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel₀ n, map_one])).symm
    have := weighted_idempotent_property (π := fun a => φ (π a)) (h := int_to_rat_coe h) (T := (φ.comp ρ) x) (T' := (φ.comp ρ) x⁻¹) (by rw [← map_sum, p2, map_one])
      (fun a => by
        rw [show ad D.L ℝ (int_to_rat_coe h) = φ (ad D.L ℚ h) from ad_real_commutes_with_coe h, ← map_mul, ← map_mul, (pow_four_le_two_pow a).1, (pow_four_le_two_pow a).2, map_zsmul]
        exact ⟨rfl, rfl⟩) (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 ((hρ _).2 ⟨x, rfl⟩))) (by rw [← map_mul, inv_mul_cancel₀ n, map_one])
    simp only [← map_pow, ← map_zpow' _ inv_apply_2] at this
    simp only [hG, map_sum, map_mul]
    exact this
  let ψ : sq_matrix D.n ℤ →+* sq_matrix D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨d, d0, hd⟩ := common_denominator_for_rationals fun p : (Fin 5 × _) × Fin D.n × Fin D.n => (π p.1.1 * ρ (RingOfIntegers.basis K p.1.2)) p.2.1 p.2.2
  have i_two_ge_one : ∀ a (z : 𝓞 K), d • (π a * ρ z) ∈ ψ.range := fun a z => by
    rw [← (RingOfIntegers.basis K).sum_repr z, RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum, Finset.mul_sum, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul, map_zsmul, mul_smul_comm, smul_comm]
    choose A hA using fun p q => hd ((a, i), p, q)
    exact zsmul_mem (RingHom.mem_range.2 ⟨of A, Matrix.ext fun p q => (hA p q).trans (nsmul_eq_mul _ _).symm⟩) _
  have inv_gamma_mul_eq_one : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ B, ψ (1 + (3 : ℤ) • B) = G ε := fun ε e => by
    choose z hz using fun a => over_implies e (2 * wt a)
    obtain ⟨B, hB⟩ := sum_mem fun a (_ : a ∈ Finset.univ) => i_two_ge_one a (z a)
    refine ⟨B, ?_⟩
    rw [map_add, map_one, map_zsmul, hB, hG, ← p2, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : ((ε : K) ^ 2) ^ wt a = 1 + (3 : ℤ) • d • (z a : K) := by
      have := congrArg (algebraMap (𝓞 K) K) (hz a)
      rw [map_sub, map_mul, map_one, map_natCast, sub_eq_iff_eq_add'] at this
      rw [← zpow_ofNat, ← _root_.zpow_mul, ← Units.coe_zpow]
      exact this.trans (by rw [zsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl)
    rw [e1, map_add, map_one, map_zsmul, map_nsmul, mul_add, mul_one, mul_smul_comm, mul_smul_comm]
  have iterate_three_eq_compose : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ γ ∈ D.tag_of 3, int_vec_to_rat γ = G ε := fun ε e => by
    have inj : Function.Injective ψ := Matrix.map_injective Int.cast_injective
    obtain ⟨B, hB⟩ := inv_gamma_mul_eq_one ε e
    obtain ⟨B', hB'⟩ := inv_gamma_mul_eq_one _ (over_implies e (-1))
    rw [Units.coe_zpow, _root_.zpow_neg_one] at hB'
    have r := analytic_zeta_polynomial_dependence_result _ (Units.coe_ne_zero ε)
    rw [← hB, show φ (ψ (1 + (3 : ℤ) • B)) = (1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ) from
      Matrix.ext fun _ _ => Rat.cast_intCast _] at r
    obtain ⟨γ, m, e⟩ := lift_to_set_member (A' := 1 + (3 : ℤ) • B') (inj (by
      rw [map_mul, hB, hB', map_one, g2 _ (Units.coe_ne_zero ε)])) r
    exact ⟨γ, m, (congrArg ψ e).trans hB⟩
  obtain ⟨ε, c, c1, c2, abs_le_one_cases, main_result_step_three⟩ := of_finite_family h1 (mul_pos three_pos d0) (mul_pos two_pos P0) δ0
  choose γ m e using fun w => iterate_three_eq_compose (ε w) (c1 w).1
  have monomial_inverse_map : ∀ r : InfinitePlace K → ℚ, ∑ w, r w • ρ (((ε w : K) ^ 2) ^ (2 * P)) = ρ (∑ w, r w • ((ε w : K) ^ 2) ^ (2 * P)) := fun r => by
    simp only [map_sum, map_rat_smul]
  refine ⟨_, inferInstance, γ, fun w => ρ (((ε w : K) ^ 2) ^ (2 * P)), c, fun w => ⟨m w, (c1 w).2, (hρ _).2 ⟨_, rfl⟩, fun j => ?_⟩, c2,
    by rw [monomial_inverse_map, abs_le_one_cases, map_one], fun ω o => ?_⟩
  · have : int_vec_to_rat (γ w ^ P) = G (ε w) ^ P := by rw [← e]; exact (congrArg ψ (Units.val_pow_eq_pow_val _ _)).trans (map_pow ψ _ _)
    rw [this, ← p1, mulVec_mulVec, mulVec_mulVec, eta2_over_eta3_cubed, cm]
  obtain ⟨x, rfl⟩ := (hρ ω).1 o
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (main_result_step_three.ge (Submodule.mem_top : x ∈ _))
  exact ⟨r, by rw [monomial_inverse_map, hr]⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
