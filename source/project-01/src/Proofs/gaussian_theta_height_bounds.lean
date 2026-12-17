module
public import Proofs.nullstellensatz_modular_bound
import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.linear_recurrence_and_polynomial_bounds.primcodable_structure

private theorem aeval_int_to_rat_eq_eval_witt_vector_weight_filtration {σ : Type} (z : σ → ℤ) (p : MvPolynomial σ ℤ) :
    aeval (fun i => (z i : ℚ)) p = (eval z p : ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem map_totalDegree_le_number_field_main_result {σ S : Type} [CommRing S] (f : ℤ →+* S)
    (p : MvPolynomial σ ℤ) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

private theorem multivariate_polynomial_support_card_bound {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hmaps : ∀ m ∈ P.support,
      (fun i => m i) ∈ Fintype.piFinset fun _ : σ => Finset.range (d + 1) := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    by_cases hi : m i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
  calc P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn (fun m => fun i => m i) (fun m hm => hmaps m hm)
          (fun m _ m' _ h => Finsupp.ext fun i => congrFun h i)
    _ = (d + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private theorem coeff_bound_implies_height_bound_gaussian_theta_transformations {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d c n g : ℕ}
    (hcard : Fintype.card σ ≤ n) (total_coeff_degree : P.totalDegree ≤ d) (hc : ∀ a, |P.coeff a| ≤ c)
    (main_theorem_assembly_3 : d ≤ g) (hnorm : c * (d + 1) ^ n ≤ 2 ^ g) : bounded_height_number_field_conditions g P := by
  refine ⟨total_coeff_degree.trans main_theorem_assembly_3, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, c :=
        Finset.sum_le_sum fun a _ => by
          have h := hc a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
    _ = P.support.card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d + 1) ^ n * c := Nat.mul_le_mul_right _
        ((multivariate_polynomial_support_card_bound total_coeff_degree).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    _ ≤ 2 ^ g := by rw [Nat.mul_comm]; exact hnorm

private theorem mul_pow_le_pow_add_gaussian_theta_transformations (m d n : ℕ) : m * (d + 1) ^ n ≤ 2 ^ (m + d * n) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

private theorem height_bound_mul_pow {σ : Type} {g g' k : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (k * g + g') (P ^ k * Q) :=
  (bounded_poly_closure_properties_holds σ σ (k * g) g' (P ^ k) Q).2.2.2.2.2.2.1
    ((bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k) hQ

private theorem mv_poly_height_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

theorem bounded_ideal_membership_from_growth_gaussian_theta_transformations_3 : bounded_ideal_membership_from_growth_gaussian_theta_transformations_2 := by
  intro G₁ G₂ T main_construction_polynomial_degree_height_tower h_bound_22 h_remainder_31 theta_spanning rational_integral_bound ι κ _ _ _ ρ D N hρ total_deg_le_d hdc_2 z hz hDz
  obtain ⟨triple_sum_card_le, h_card_pair_sum, term_uphutc⟩ := hρ
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = quadratic_bound_gaussian_theta_transformations N := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = aux_bound_nwdl (G₁ g₀) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = T s₁ * (N + 1) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = (a + 1) * (s₁ + 1) * (g₀ + 1) + 2 := ⟨_, rfl⟩
  have hsize : composite_bound_formula_gaussian_theta_transformations G₁ G₂ T N = s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    subst hg₀ hs₁ ha hg₂; rfl
  rw [hsize]
  have h_n_le_g : N ≤ g₀ := by rw [hg₀, quadratic_bound_gaussian_theta_transformations]; nlinarith
  have bound_g0 : 2 * N + 1 ≤ g₀ := by rw [hg₀, quadratic_bound_gaussian_theta_transformations]; nlinarith
  have g0_le_g2 : g₀ ≤ g₂ := by
    rw [hg₂]; nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have n_pow_bound : N * (N + 1) ^ N ≤ 2 ^ g₀ :=
    (mul_pow_le_pow_add_gaussian_theta_transformations N N N).trans
      (Nat.pow_le_pow_right two_pos (by rw [hg₀, quadratic_bound_gaussian_theta_transformations]; nlinarith))
  have h_q_6 : G₁ g₀ ≤ s₁ := by
    rw [hs₁, aux_bound_nwdl]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ two_pos)
  have h_s1_bound : s₁ + s₁ * N ≤ g₂ := by
    have h1 : s₁ * (N + 1) ≤ (s₁ + 1) * (g₀ + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ h_n_le_g)
    have h2 : (s₁ + 1) * (g₀ + 1) ≤ (a + 1) * (s₁ + 1) * (g₀ + 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hg₂]; nlinarith
  have h_group_action_le : a * G₁ g₀ + g₀ ≤ g₂ := by
    have := Nat.mul_le_mul_left a h_q_6
    rw [hg₂]
    nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have rho_le_iterate : ∀ j, bounded_height_number_field_conditions g₀ (ρ j) := fun j =>
    coeff_bound_implies_height_bound_gaussian_theta_transformations triple_sum_card_le (term_uphutc j).1 (term_uphutc j).2 h_n_le_g n_pow_bound
  have h_intro_var2 : bounded_height_number_field_conditions g₀ D := coeff_bound_implies_height_bound_gaussian_theta_transformations triple_sum_card_le total_deg_le_d hdc_2 h_n_le_g n_pow_bound
  obtain ⟨𝒟, h_prop_6, h_divisor_exists⟩ := h_bound_22 ι ℚ g₀ (Set.range ρ) D (fun i => (z i : ℚ))
    (triple_sum_card_le.trans h_n_le_g) (by rintro _ ⟨j, rfl⟩; exact rho_le_iterate j) h_intro_var2
    (by rintro _ ⟨j, rfl⟩; rw [aeval_int_to_rat_eq_eval_witt_vector_weight_filtration, hz j, Int.cast_zero])
    (by rw [aeval_int_to_rat_eq_eval_witt_vector_weight_filtration]; exact_mod_cast hDz)
  obtain ⟨V₀, h_v0_prop, h_second_component_12, h_v0_exists⟩ := h_remainder_31 ι 𝒟 (G₁ g₀) h_prop_6
  rw [← hs₁] at h_v0_prop
  have h_homogeneous_in_set : ∀ (S : Type) [Field S] (x : ι → S), (∀ i, aeval x (V₀.eqn i) = 0) →
      aeval x V₀.Δ ≠ 0 → ∀ j, aeval x (ρ j) = 0 := by
    intro S _ x hx hΔ j
    have hrel : common_zeros_of_set (Set.range 𝒟.rel) x := by
      rintro _ ⟨l, rfl⟩
      have hle : Ideal.span (Set.range V₀.eqn) ≤
          RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hx i)
      exact RingHom.mem_ker.mp (hle (by rw [h_v0_exists]; exact Ideal.subset_span ⟨l, rfl⟩))
    exact h_divisor_exists.inside S x hrel (by rwa [← h_second_component_12]) _ ⟨j, rfl⟩
  have h_product_bound_2 : ∀ j, ∃ y : V₀.dependent → MvPolynomial ι ℚ,
      map (Int.castRingHom ℚ) (V₀.Δ ^ a * ρ j) =
        ∑ i, map (Int.castRingHom ℚ) (V₀.eqn i) * y i := by
    intro j
    obtain ⟨c, -, hc⟩ := theta_spanning ι V₀ s₁ h_v0_prop ℚ (map (Int.castRingHom ℚ) (ρ j)) (by
      intro S _ _ x hx hΔ
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
      exact h_homogeneous_in_set S x hx hΔ j)
    set e := T s₁ * ((map (Int.castRingHom ℚ) (ρ j)).totalDegree + 1) with e_def
    have he : e ≤ a := by
      rw [e_def, ha]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((map_totalDegree_le_number_field_main_result _ _).trans (term_uphutc j).1))
    have house_pow_le_pow_house : map (Int.castRingHom ℚ) V₀.Δ ^ a =
        map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * map (Int.castRingHom ℚ) V₀.Δ ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    refine ⟨fun i => map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * c i, ?_⟩
    rw [map_mul, map_pow, house_pow_le_pow_house, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have card_sum_le : Fintype.card ι + Fintype.card Unit + Fintype.card V₀.dependent ≤ g₂ := by
    rw [Fintype.card_unit, Fintype.card_coe]
    have := V₀.dependent.card_le_univ
    omega
  have h_bounded_height_14 : ∀ i, bounded_height_number_field_conditions g₂ (V₀.eqn i) := fun i =>
    coeff_bound_implies_height_bound_gaussian_theta_transformations triple_sum_card_le (h_v0_prop.2.1 i).1 (h_v0_prop.2.1 i).2 (by omega)
      ((mul_pow_le_pow_add_gaussian_theta_transformations s₁ s₁ N).trans (Nat.pow_le_pow_right two_pos h_s1_bound))
  have h_bounded_height_3n : ∀ j, bounded_height_number_field_conditions g₂ (V₀.Δ ^ a * ρ j) := fun j => by
    rw [h_second_component_12]; exact mv_poly_height_mono h_group_action_le (height_bound_mul_pow h_prop_6.field_ext_data_2 (rho_le_iterate j))
  have h_solution_exists : ∀ j, ∃ (M : ℕ) (y : V₀.dependent → MvPolynomial ι ℤ), 0 < M ∧ M ≤ G₂ g₂ ∧
      ∑ i, V₀.eqn i * y i = M • (V₀.Δ ^ a * ρ j) := by
    intro j
    obtain ⟨y, hy⟩ := h_product_bound_2 j
    obtain ⟨M, x, omega1_relation, hM, -, hx⟩ := rational_integral_bound g₂ ι Unit V₀.dependent
      (Matrix.of fun _ i => V₀.eqn i) (fun _ => V₀.Δ ^ a * ρ j)
      ⟨card_sum_le, fun _ i => h_bounded_height_14 i⟩ (fun _ => h_bounded_height_3n j) ⟨y, funext fun _ => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Function.comp_apply]
        exact hy.symm⟩
    refine ⟨M, x, omega1_relation, hM, ?_⟩
    have := congrFun hx ()
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply] using this
  choose M y omega1_relation hM hy using h_solution_exists
  have h_subset_span : (∏ j, M j) * s₁ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    by_cases hG : G₂ g₂ = 0
    · have h1 : ∏ j, M j = 1 := Finset.prod_eq_one fun j _ => by
        have := omega1_relation j; have := hM j; omega
      rw [h1]; omega
    · have h1 : ∏ j, M j ≤ G₂ g₂ ^ N :=
        calc ∏ j, M j ≤ ∏ _j : κ, G₂ g₂ :=
              Finset.prod_le_prod fun j _ => hM j
          _ = G₂ g₂ ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ G₂ g₂ ^ N := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hG) h_card_pair_sum
      calc (∏ j, M j) * s₁ ≤ G₂ g₂ ^ N * 2 ^ s₁ :=
            Nat.mul_le_mul h1 Nat.lt_two_pow_self.le
        _ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := Nat.le_add_left _ _
  have eval_eqn_zero : ∀ i, eval z (V₀.eqn i) = 0 := by
    intro i
    have hle : Ideal.span (Set.range 𝒟.rel) ≤
        RingHom.ker (aeval (fun l => (z l : ℚ)) : MvPolynomial ι ℤ →ₐ[ℤ] ℚ) := by
      rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact RingHom.mem_ker.mpr (h_divisor_exists.zero _ ⟨l, rfl⟩)
    have h := RingHom.mem_ker.mp (hle (by rw [← h_v0_exists]; exact Ideal.subset_span ⟨i, rfl⟩))
    rw [aeval_int_to_rat_eq_eval_witt_vector_weight_filtration] at h
    exact_mod_cast h
  have h_z_bounded : eval z V₀.Δ ≠ 0 := by
    have h := h_divisor_exists.ne_zero
    rw [← h_second_component_12, aeval_int_to_rat_eq_eval_witt_vector_weight_filtration] at h
    exact_mod_cast h
  refine ⟨⟨V₀.dependent, V₀.eqn, C ((∏ j, M j : ℕ) : ℤ) * V₀.Δ,
    V₀.det_divides_delta.trans (dvd_mul_left _ _)⟩, ?_, eval_eqn_zero, ?_, ?_⟩
  · refine ⟨h_v0_prop.1.trans (Nat.le_add_right _ _), fun i => ⟨(h_v0_prop.2.1 i).1.trans
      (Nat.le_add_right _ _), fun m => le_trans ((h_v0_prop.2.1 i).2 m)
        (by exact_mod_cast Nat.le_add_right s₁ _)⟩, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact h_v0_prop.2.2.1.trans (Nat.le_add_right _ _)
    · intro m
      dsimp only
      rw [coeff_C_mul, abs_mul, Nat.abs_cast]
      calc ((∏ j, M j : ℕ) : ℤ) * |V₀.Δ.coeff m| ≤ ((∏ j, M j : ℕ) : ℤ) * (s₁ : ℤ) :=
            mul_le_mul_of_nonneg_left (h_v0_prop.2.2.2 m) (Nat.cast_nonneg _)
        _ ≤ _ := by exact_mod_cast h_subset_span
  · dsimp only
    rw [eval_mul, eval_C]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (omega1_relation j).ne'))
      h_z_bounded
  · intro R _ x hx hΔ
    dsimp only at hx hΔ
    rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hΔ
    obtain ⟨surj_witness, trunc_error_bound_2⟩ := IsUnit.mul_iff.mp hΔ
    have h_mul_vec_zero : ∀ j, IsUnit (M j : R) := fun j =>
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem M (Finset.mem_univ j))) surj_witness
    refine ⟨fun j => ?_, isUnit_of_dvd_unit (map_dvd (aeval x) (by rw [h_second_component_12]; exact h_divisor_exists.dvd)) trunc_error_bound_2⟩
    have h := congrArg (aeval x) (hy j)
    simp only [map_sum, map_mul, map_pow, hx, zero_mul, Finset.sum_const_zero,
      nsmul_eq_mul, map_natCast] at h
    rw [← mul_assoc] at h
    exact ((h_mul_vec_zero j).mul (trunc_error_bound_2.pow a)).mul_right_eq_zero.mp h.symm

end bounded_height_framework_2.gaussian_theta_transformations
