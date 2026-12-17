import Proofs.transfer_structure_congruence
import Proofs.rational_span_characterization
import Proofs.bounded_lattice_approximation_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

theorem sum_bounded_by_pow {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem pow_le_pow_of_le_pow {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

open IntermediateField in
theorem pair_action_identity {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∃ e : ℕ, ∀ d (x : κ → ℂ), matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ e * d := by
  refine ⟨finrank ℚ ℚ⟮ζ⟯, fun d x ⟨L, fL, lie_algebra_map_abbrev, hL⟩ => ⟨Module.finrank_pos.trans_le lie_algebra_map_abbrev, ?_⟩⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ lie_algebra_map_abbrev))⟩

theorem bounded_specialization_main : conditional_implication_transfer_structure_congruence := by
  intro esymm_small_valuation_identity_gaussian_sum_period_domain t0 implies_four_properties S modular_form_norm_estimates ht lt D
  obtain ⟨c₁, modular_form_norm_estimates⟩ := modular_form_norm_estimates D
  obtain ⟨c₂, lt⟩ := lt D
  obtain ⟨c₃, ht⟩ := ht D
  replace implies_four_properties := (implies_four_properties D).2
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ y k, (S.C D).monotone_predicate_le k y → finrank ℚ (D.minimal_sub_object y) < r →
      ∃ N, D.bound_predicate y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun y k hk hr => ?_⟩
      have e := (implies_four_properties y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, sc_inv_lam_pow_c, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := modular_form_norm_estimates y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk sc_inv_lam_pow_c nm n0 nd
        obtain ⟨N₁, c1, bound_iterated⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast bound_iterated).trans
          (pow_le_pow_of_le_pow (by positivity) (sum_bounded_by_pow p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((pow_le_pow_of_le_pow (by positivity)
          (sum_bounded_by_pow p2 (sum_bounded_by_pow p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (finrank ℚ (vec_2 D.n ℚ) + 1)
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨e, fl⟩ := pair_action_identity (κ := Fin ((S.C D).r 3)) hζ
  refine ⟨(e + 2) ^ b, b, fun d y hy hd => ?_⟩
  obtain ⟨d0, k, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, seminorm_vanishes_on_j⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.minimal_sub_object y)))
  refine ⟨N, hN.trans ?_, (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((implies_four_properties y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem nat_exp_growth_bound {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem dot_product_bound_derivation_property_equivalence {n : ℕ} (a b : vec_2 n ℤ) {s : ℤ} (h : ∀ i, |a i| ≤ s) : |a ⬝ᵥ b| ≤ s * ∑ i, |b i| := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)))

theorem monotone_cyclotomic_field_height_bounds (D : data_bundle_almost_complex_lattice_automorphic) (t : vec_2 D.n ℤ) : ∃ B : ℕ, ∀ (v : sq_matrix D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |fixed_subfield_def D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (transpose_relation D.L ℤ i j))
  refine ⟨T ^ 2 * K, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ dot_product_bound_derivation_property_equivalence (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(transpose_relation D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (dot_product_bound_derivation_property_equivalence w _ a)
  refine (dot_product_bound_derivation_property_equivalence w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem opaque_conclusion_main_conditional_theorem : conditional_main_property_b := by
  classical
  intro re monomial_inverse_map lv action_preserves_subspace_and_rank m0 pt t1 t2 sum_bounded_by_next_growth opaque_implication_3 implies_four_properties implies_conjunction_of_properties S D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C monomial_inverse_map using fun P => monomial_inverse_map D P c c0
  choose κ sum_bounded_by_next_growth using fun P P' => sum_bounded_by_next_growth D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := monotone_cyclotomic_field_height_bounds D t
  obtain ⟨κ', implies_conjunction_of_properties⟩ := implies_conjunction_of_properties D
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, C P ≤ A := ⟨PP.sup fun P => ⌈C P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈C P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K + κ', fun y₀ k U₀ X hk₀ h_pos_inv_lam_pow h_subfield_le b0_minus_c_mul_b1_ne_zero h_remaining_17 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have property_N := (((lv D 3).1 γ).1 hγ).1
  have hk := (opaque_implication_3 D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, sc_inv_lam_pow_c⟩ := action_preserves_subspace_and_rank D D _ U₀ y₀ ((lv D 3).2 γ property_N) h_pos_inv_lam_pow.1
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at cm sc_inv_lam_pow_c
  replace sc_inv_lam_pow_c := sc_inv_lam_pow_c h_pos_inv_lam_pow
  have de := bounded_lattice_approximation.map_preserves_dependence property_N h_remaining_17
  have le : U₀.map (int_vec_to_rat γ).mulVecLin ≤ D.minimal_sub_object (multiplicative_action_instance γ y₀) := (Submodule.map_mono h_subfield_le).trans cm.ge
  have theta_specialization : finrank ℚ (D.minimal_sub_object (multiplicative_action_instance γ y₀)) ≤ finrank ℚ (D.minimal_sub_object y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (int_vec_to_rat γ).mulVecLin ≠ ⊥ := fun e => b0_minus_c_mul_b1_ne_zero (le_bot_iff.1 fun a ha => by
    have z : gl_int_to_matrix_R ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.bound_predicate (multiplicative_action_instance γ y₀) N → D.bound_predicate y₀ N := fun N h => by
    have := (((implies_four_properties D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one] at this
  generalize U₀.map (int_vec_to_rat γ).mulVecLin = U at sc_inv_lam_pow_c de le ne
  clear cm
  generalize multiplicative_action_instance γ y₀ = y at hr hk sc_inv_lam_pow_c le theta_specialization back
  obtain ⟨v, boolean_component_weight, predicate_from_base_condition⟩ := monomial_inverse_map P U y X hr sc_inv_lam_pow_c.1 de
  obtain ⟨y₁, w, linear_form_in_ideal⟩ := t1 D t U y X v pt sc_inv_lam_pow_c.1 ⟨de.1, predicate_from_base_condition⟩
  choose Q box_theta_transform hQ using fun P' => sum_bounded_by_next_growth P P' y U X (B * (A * X ^ 2) ^ 2) hr sc_inv_lam_pow_c de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (boolean_component_weight p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := (opaque_implication_3 D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (opaque_implication_3 D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := t2 D _ σ y u U _ y₁ mk sc_inv_lam_pow_c w linear_form_in_ideal
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (a_le_t_minus_invR_times_J_with_Q ▸ tr) r'⟩, _,
      ((m0 D (transfer_from_class (S.C D)) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    fun P' h => (box_theta_transform P').trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h))
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((nat_exp_growth_bound le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((implies_four_properties D).1 U _ y y₁ sc_inv_lam_pow_c le ne w linear_form_in_ideal)).trans_le theta_specialization, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := implies_conjunction_of_properties U y y₁ X N₁ sc_inv_lam_pow_c.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
