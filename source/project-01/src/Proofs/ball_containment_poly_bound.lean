module
public import Proofs.symmetric_matrix_determinant_height
public import Proofs.fast_growing_iterate_bounds
public import Proofs.partial_deriv_vanishing
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

section approximation_condition_weighted_triple_approximation
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem poly_degree_monotone_algebraic_independence_bounding (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P 0).1 h hP

private theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private theorem coeff_bound_mul_coefficient_bound_shift (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem pow_ball_containment_algebraic_dependence (hP : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g 0 P 0).2.2.2.2.2.2.2.1 hP k

private theorem degree_pderiv (hP : bounded_height_number_field_conditions g P) (i : σ) : bounded_height_number_field_conditions (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 hP i

private theorem height_rename_height_degree_bounds_2 (f : σ → τ) (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem order_bound_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ ι g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem height_bound_partial_derivatives (hP : bounded_height_number_field_conditions g P) (ℓ : List σ) :
    bounded_height_number_field_conditions (2 ^ ℓ.length * g) (ℓ.foldr (fun i R => pderiv i R) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    have := degree_pderiv ih i
    simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using this

end approximation_condition_weighted_triple_approximation

section OneVariable
variable {θ η : Type} [DecidableEq θ] [DecidableEq η]

private theorem pderiv_rename_inl_is_zero (y : η) (c : MvPolynomial θ ℤ) :
    pderiv (Sum.inr y) (rename (Sum.inl : θ → θ ⊕ η) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => simp [Derivation.leibniz, hp, pderiv_X]

private theorem pderiv_eval2_inr_eq_derivative (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (Polynomial.derivative p).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
  | monomial n c =>
    rcases n with _ | n
    · simp [pderiv_rename_inl_is_zero]
    · simp [Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, pderiv_rename_inl_is_zero,
        pderiv_X]
      ring

private theorem pderiv_eval2_wrong_inr_zero {y y' : η} (h : y' ≠ y) (p : Polynomial (MvPolynomial θ ℤ)) :
    pderiv (Sum.inr y') (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, add_zero]
  | monomial n c =>
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_rename_inl_is_zero, pderiv_X, Pi.single_apply, h]

private theorem aeval_eval2_commutes_admissible_structure_main_existence {F : Type} [CommRing F] (x : θ ⊕ η → F) (y : η) (p : Polynomial (MvPolynomial θ ℤ)) :
    aeval x (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) =
      (p.map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c => simp [aeval_rename]

private theorem eval2_inr_bound {s : ℕ} (y : η) {p : Polynomial (MvPolynomial θ ℤ)} (hp : bounded_univariate_poly_of_mv s p) :
    bounded_height_number_field_conditions (3 * s + 1) (p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine poly_degree_monotone_algebraic_independence_bounding ?_ (order_bound_sum _ _ fun i hi => poly_degree_monotone_algebraic_independence_bounding (g := s + i * 1) (g' := 2 * s) ?_
    (coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 Sum.inl (hp.2 i)) (pow_ball_containment_algebraic_dependence (coeff_bound_variable_coefficient_bound_shift _) i)))
  · rw [Finset.card_range]; have := hp.1; omega
  · have := Finset.mem_range.mp hi; have := hp.1; omega

end OneVariable

private theorem exists_nonvanishing_derivative_admissible_structure_main_existence {F : Type} [Field F] [CharZero F] (z : F) :
    ∀ p : Polynomial F, p ≠ 0 → p.eval z = 0 → ∃ k < p.natDegree,
      (Polynomial.derivative^[k] p).eval z = 0 ∧ (Polynomial.derivative^[k + 1] p).eval z ≠ 0 := by
  intro p
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    intro hp hz
    have total_coeff_degree : p.natDegree ≠ 0 := by
      intro h
      rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hz
      exact hp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hz, map_zero])
    by_cases h0 : (Polynomial.derivative p).eval z = 0
    · have kernel_nonzero : Polynomial.derivative p ≠ 0 :=
        fun h => total_coeff_degree (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (Polynomial.derivative p).natDegree < d := hd ▸ Polynomial.natDegree_derivative_lt total_coeff_degree
      obtain ⟨k, hk, h1, h2⟩ := ih _ hlt _ rfl kernel_nonzero h0
      exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply],
        by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨0, Nat.pos_of_ne_zero total_coeff_degree, hz, h0⟩

private theorem main_parametrization_theorem_admissible_structure_main_existence {θ η F : Type} [Fintype θ] [Fintype η] [DecidableEq θ] [DecidableEq η]
    [Field F] [CharZero F] (I : Ideal (MvPolynomial (θ ⊕ η) ℤ)) (s : ℕ)
    (hI : ∀ y, ∃ q : Polynomial (MvPolynomial θ ℤ), q.Monic ∧ bounded_univariate_poly_of_mv s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ I)
    (x : θ ⊕ η → F) (hx : ∀ G ∈ I, aeval x G = 0) :
    ∃ ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ, (∀ i, bounded_height_number_field_conditions (2 ^ s * (3 * s + 1)) (ρ i)) ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.filter fun t => t.isLeft) ρ x := by
  choose q h_nat_degree_bound_3 hq h_q_bound_4 using hI
  have root : ∀ y, ∃ k ≤ s, aeval x ((Polynomial.derivative^[k] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) = 0 ∧
      aeval x ((Polynomial.derivative^[k + 1] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) ≠ 0 := by
    intro y
    have hz : ((q y).map (aeval (x ∘ Sum.inl)).toRingHom).eval (x (Sum.inr y)) = 0 := by
      rw [← aeval_eval2_commutes_admissible_structure_main_existence]; exact hx _ (h_q_bound_4 y)
    obtain ⟨k, hk, h0, h1⟩ := exists_nonvanishing_derivative_admissible_structure_main_existence (x (Sum.inr y)) _ ((h_nat_degree_bound_3 y).map _).ne_zero hz
    refine ⟨k, (hk.le.trans Polynomial.natDegree_map_le).trans (hq y).1, ?_, ?_⟩
    · rw [aeval_eval2_commutes_admissible_structure_main_existence, ← Polynomial.iterate_derivative_map]; exact h0
    · rw [aeval_eval2_commutes_admissible_structure_main_existence, ← Polynomial.iterate_derivative_map]; exact h1
  choose k homomorphism_lift_via_surjection transition_matrix_existence from_membership using root
  have tower_growth_result : ∀ y j, (Polynomial.derivative^[j] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) =
      (pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))) := by
    intro y j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, pderiv_eval2_inr_eq_derivative]
  have hbound : ∀ y j, bounded_height_number_field_conditions (2 ^ j * (3 * s + 1)) ((pderiv (Sum.inr y))^[j] ((q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)))) := by
    intro y j
    induction j with
    | zero => simpa using eval2_inr_bound y (hq y)
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc]
      exact degree_pderiv ih _
  refine ⟨Sum.elim (fun _ => 0) fun y => (Polynomial.derivative^[k y] (q y)).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)), ?_, ?_, ?_⟩
  · rintro (a | y)
    · exact (bounded_poly_closure_properties_holds (θ ⊕ η) (θ ⊕ η) (2 ^ s * (3 * s + 1)) 0 0 0).2.1
    · simp only [Sum.elim_inr]
      rw [tower_growth_result]
      exact poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (homomorphism_lift_via_surjection y))) (hbound y (k y))
  · rintro (a | y) hi
    · simp at hi
    · exact transition_matrix_existence y
  · intro v ratio_le_sum_cross hsum
    funext i
    rcases i with a | y
    · exact ratio_le_sum_cross _ (by simp)
    · have h := hsum (Sum.inr y) (by simp)
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun a _ => by rw [ratio_le_sum_cross (Sum.inl a) (by simp), zero_mul]),
        zero_add, Finset.sum_eq_single y (fun y' _ hy' => by
          simp only [Sum.elim_inr]; rw [pderiv_eval2_wrong_inr_zero hy', map_zero, mul_zero]) (by simp)] at h
      simp only [Sum.elim_inr] at h
      rw [pderiv_eval2_inr_eq_derivative, ← Function.iterate_succ_apply' Polynomial.derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (from_membership y)

private theorem nonzero_eval_on_empty_vars {σ F : Type} [IsEmpty σ] [CommRing F] [CharZero F] (t : σ → F)
    {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval t H ≠ 0 := by
  have e : (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] F) = (Algebra.ofId ℤ F).comp (isEmptyAlgEquiv ℤ σ).toAlgHom :=
    MvPolynomial.algHom_ext fun i => isEmptyElim i
  intro h
  have h2 : algebraMap ℤ F (isEmptyAlgEquiv ℤ σ H) = 0 := (DFunLike.congr_fun e H).symm.trans h
  have h3 : isEmptyAlgEquiv ℤ σ H = 0 := (algebraMap ℤ F).injective_int (h2.trans (map_zero _).symm)
  exact hH ((isEmptyAlgEquiv ℤ σ).injective (h3.trans (map_zero _).symm))

private theorem subset_lemma {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {G : ℕ → ℕ}
    (hG : good_basis_data G) (x : ι → F) (left : ι → Prop) (Q : ℕ → Prop) (hQ : ∀ b b', b ≤ b' → Q b → Q b') (s : ℕ)
    (step : ∀ s', s ≤ s' → ∀ (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), (∀ t ∈ T, left t) →
      (∀ i, bounded_height_number_field_conditions s' (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → has_small_degree_annihilator (G s') (fun t : T => x t) ∨ Q (G s')) :
    ∀ (k : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (b : ℕ), (∀ t ∈ T, left t) → T.card ≤ k → s ≤ b →
      (∀ i, bounded_height_number_field_conditions b (ρ i)) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → Q (G ((G^[99])^[k] b)) := by
  intro k
  induction k with
  | zero =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_alg_indep_apply, -, hH⟩ | hQb
    · obtain rfl : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      haveI : IsEmpty (∅ : Finset ι) := Finset.isEmpty_coe_sort.mpr rfl
      exact absurd hH (nonzero_eval_on_empty_vars _ h_alg_indep_apply)
    · exact hQb
  | succ k ih =>
    intro T ρ b hl hk hb hρ hx
    rcases step b hb T ρ hl hρ hx with ⟨H, h_alg_indep_apply, h_second_component_25, hH⟩ | hQb
    · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : map (algebraMap ℤ F) H ≠ 0 := fun h =>
        h_alg_indep_apply (MvPolynomial.map_injective _ (algebraMap ℤ F).injective_int (h.trans (map_zero _).symm))
      obtain ⟨ℓ, j, hℓ, hx'⟩ := bounded_height_framework_2.V.primcodable_structure.dual_extension_main_theorem.step_indicator_diff_orthogonal_pair_lattice_steps ι ℤ F T ρ x H hx map_commutes_homogeneous_component_linear_forms_and_integrality_conditions hH
      have hb' : b ≤ G^[99] b := hG.iterate_G_ge_b 99 b
      have hnew : bounded_height_number_field_conditions (G^[99] b) (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H)) := by
        refine height_rename_height_degree_bounds_2 _ (poly_degree_monotone_algebraic_independence_bounding ?_ (height_bound_partial_derivatives h_second_component_25 ℓ))
        have h1 : G b ≤ G^[1] b := le_rfl
        have h2 : 2 ^ ℓ.length ≤ G^[2] b :=
          (Nat.pow_le_pow_right two_pos (hℓ.trans h_second_component_25.1)).trans (hG.two_pow_le_V_pow h1)
        exact (hG.valuation_mul_mono h2 (hG.up h1 (by norm_num))).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
      have := ih (T.erase j) _ (G^[99] b) (fun t ht => hl t (Finset.mem_of_mem_erase ht))
        (by rw [Finset.card_erase_of_mem j.2]; omega) (hb.trans hb')
        (fun i => by
          by_cases hij : i = j
          · rw [hij, Function.update_self]; exact hnew
          · rw [Function.update_of_ne hij]; exact poly_degree_monotone_algebraic_independence_bounding hb' (hρ i)) hx'
      rwa [Function.iterate_succ_apply]
    · refine hQ _ _ (hG.1 ?_) hQb
      rw [← Function.iterate_mul]
      exact hG.iterate_G_ge_b _ b

public theorem main_result_admissible_structure_main_existence_3 : prop_chain_2 := by
  intro G G' left_kernel_of_one_minus_eps reduce_polynomial_identity_to_S s g n b 𝒞 𝓗 L L' _ _ _ _ _ y x a₀ E₀ log_height_upper_bound_height_bounds_and_monotonicity h_closed_bound number_field_height_bound_main hcol cone_satisfaction_2
  classical
  have hG := left_kernel_of_one_minus_eps.1
  have st := reduce_polynomial_identity_to_S s g n b 𝒞 𝓗 L L' y x a₀ E₀ log_height_upper_bound_height_bounds_and_monotonicity h_closed_bound number_field_height_bound_main hcol cone_satisfaction_2
  obtain ⟨ρ, hρ, hx⟩ := main_parametrization_theorem_admissible_structure_main_existence 𝒞.I s log_height_upper_bound_height_bounds_and_monotonicity.integral x cone_satisfaction_2.isOpen.1
  have hcard : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ s := by have := log_height_upper_bound_height_bounds_and_monotonicity.main_conjunction_of_bounds; omega
  have hQ : ∀ C C' : ℕ, C ≤ C' → equiv_structure g n C y → equiv_structure g n C' y := fun C C' h hC => by
    unfold equiv_structure at *
    have : (C : ℝ) ≤ C' := by exact_mod_cast h
    linarith
  have key := subset_lemma hG x (fun t => t.isLeft = true) (fun C => equiv_structure g n C y) hQ s
    (fun s' hs' T ρ hl hρ hx => st s' hs' T ρ hl hρ hx) (Fintype.card (𝒞.θ ⊕ 𝒞.η)) _ ρ
    (2 ^ s * (3 * s + 1) + s) (fun t ht => (Finset.mem_filter.mp ht).2) (Finset.card_le_univ _)
    (Nat.le_add_left _ _) (fun i => poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_right _ _) (hρ i)) hx
  refine hQ _ _ ?_ key
  have h0 : 2 ^ s * (3 * s + 1) + s ≤ G^[99] s := by
    have a3 : s + 3 ≤ G^[3] s := hG.iterate_G_sum_bound 3 s
    have bound_on_bind_one_pow_height_bound_parameters : 3 ≤ G^[3] s := by omega
    have galois_division_valuation : 3 * (s + 3) ≤ G^[4] s := hG.valuation_mul_mono bound_on_bind_one_pow_height_bound_parameters a3
    have p1 : 2 ^ s ≤ G^[1] s := hG.two_pow_le_V_pow (i := 0) le_rfl
    have primrec2_const_second : 2 ^ s * (3 * s + 1) ≤ G^[5] s :=
      (Nat.mul_le_mul_left _ (by omega : 3 * s + 1 ≤ 3 * (s + 3))).trans
        (hG.valuation_mul_mono (hG.up p1 (by norm_num)) galois_division_valuation)
    exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings primrec2_const_second (hG.iterate_G_ge_b 5 s)) (by norm_num)
  have hrec := hG.iterate_bound_to_lift (b := s) (n := Fintype.card (𝒞.θ ⊕ 𝒞.η))
    (x := fun j => (G^[99])^[j] (2 ^ s * (3 * s + 1) + s)) (hcard.trans (hG.iterate_G_ge_b 97 s)) h0
    (fun j _ => (Function.iterate_succ_apply' _ _ _).le)
  exact (hG.lift_iterate_monotone (i := 1) (j := 99) (by norm_num) le_rfl).trans (hrec.trans (left_kernel_of_one_minus_eps.2 s))

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
