import Proofs.eight_fold_decomposition_transfer

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace interp_poly_house_bounds

section complex_structure_matrix

variable {R : Type*} [CommRing R] {G δ : ℕ}

noncomputable def option_to_mv_poly (o : Option (Option (Fin G))) : MvPolynomial (Fin G) R :=
  o.elim 1 fun o => o.elim 1 MvPolynomial.X

def fin_to_finsupp_degree_vector (o : Option (Option (Fin G))) : ℕ := o.elim 1 fun _ => 0

noncomputable def eval_2 (w : (Fin δ → Option (Option (Fin G))) → R) : (MvPolynomial (Fin G) R)[X] :=
  ∑ m, Polynomial.C (MvPolynomial.C (w m) * ∏ j, option_to_mv_poly (m j)) * Polynomial.X ^ ∑ j, fin_to_finsupp_degree_vector (m j)

theorem interp_poly_eq_coe {L : field_structure_def} (v : (Fin δ → Option (Option (Fin G))) → L) :
    constraint_vector v = eval_2 fun m => (v m : algebraic_closure_Q_galois_stabilizer_arithmetic) := by
  unfold constraint_vector eval_2
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : ∀ o : Option (Option (Fin G)),
      (o.elim Polynomial.X fun o => o.elim 1 fun i => Polynomial.C (MvPolynomial.X i) :
        (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic)[X]) = Polynomial.C (option_to_mv_poly o) * Polynomial.X ^ fin_to_finsupp_degree_vector o := by
    rintro (_ | _ | i) <;> simp [option_to_mv_poly, fin_to_finsupp_degree_vector]
  simp only [h, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, map_mul, mul_assoc]

theorem alg_hom_congruence {S : Type*} [CommRing S] (φ : R →+* S)
    (w : (Fin δ → Option (Option (Fin G))) → R) :
    (eval_2 w).map (MvPolynomial.map φ) = eval_2 fun m => φ (w m) := by
  have h : ∀ o : Option (Option (Fin G)), MvPolynomial.map φ (option_to_mv_poly o) = option_to_mv_poly o := by
    rintro (_ | _ | i) <;> simp [option_to_mv_poly]
  have h2 : ∀ m : Fin δ → Option (Option (Fin G)),
      MvPolynomial.map φ (MvPolynomial.C (w m) * ∏ j, option_to_mv_poly (m j)) =
        MvPolynomial.C (φ (w m)) * ∏ j, option_to_mv_poly (m j) := by simp [h]
  simp only [eval_2, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, h2]

theorem interp_poly_coeff_formula (w : (Fin δ → Option (Option (Fin G))) → R) (k : ℕ) : (eval_2 w).coeff k =
    ∑ m, if k = ∑ j, fin_to_finsupp_degree_vector (m j) then MvPolynomial.C (w m) * ∏ j, option_to_mv_poly (m j) else 0 := by
  simp only [eval_2, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

theorem eval_poly_result_degree (w : (Fin δ → Option (Option (Fin G))) → R) : (eval_2 w).natDegree ≤ δ := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  calc ∑ j, fin_to_finsupp_degree_vector (m j) ≤ ∑ _j : Fin δ, 1 :=
        Finset.sum_le_sum fun j _ => by rcases m j with _ | _ | _ <;> simp [fin_to_finsupp_degree_vector]
    _ = δ := by simp

theorem interp_poly_coeff_total_degree_le [Nontrivial R] (w : (Fin δ → Option (Option (Fin G))) → R)
    (k : ℕ) :
    ((eval_2 w).coeff k).totalDegree ≤ δ := by
  rw [interp_poly_coeff_formula]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  split_ifs
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (option_to_mv_poly (R := R) (m j)).totalDegree ≤ ∑ _j : Fin δ, 1 :=
        Finset.sum_le_sum fun j _ => by
          rcases m j with _ | _ | i
          · simp [option_to_mv_poly]
          · simp [option_to_mv_poly]
          · simp [option_to_mv_poly, MvPolynomial.totalDegree_X]
      _ = δ := by simp
  · simp

end complex_structure_matrix


section House

variable {K : Type*} [Field K] [NumberField K]

theorem house_one_interp_poly_house_bounds : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1

theorem house_zero_interp_poly_house_bounds : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0

theorem house_neg_interp_poly_house_bounds (x : K) : house (-x) = house x := by simp [house]

theorem house_prod_le_prod_interp_poly_house_bounds {α : Type*} (s : Finset α) (f : α → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_one_interp_poly_house_bounds]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem house_det_bound_interp_poly_house_bounds {k : ℕ} (A : Matrix (Fin k) (Fin k) K) (E : ℝ)
    (hA : ∀ i j, house (A i j) ≤ E) :
    house A.det ≤ k.factorial * E ^ k := by
  rw [Matrix.det_apply]
  refine (house_sum_le_sum_house _ _).trans ?_
  have h : ∀ σ : Equiv.Perm (Fin k), house (Equiv.Perm.sign σ • ∏ i, A (σ i) i) ≤ E ^ k := by
    intro σ
    have h1 : house (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = house (∏ i, A (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, house_neg_interp_poly_house_bounds]
    rw [h1]
    refine (house_prod_le_prod_interp_poly_house_bounds _ _).trans ?_
    calc ∏ i, house (A (σ i) i) ≤ ∏ _i : Fin k, E :=
          Finset.prod_le_prod₀ (fun _ _ => house_nonneg _) fun i _ => hA _ _
      _ = E ^ k := by simp
  calc _ ≤ ∑ _σ : Equiv.Perm (Fin k), E ^ k := Finset.sum_le_sum fun σ _ => h σ
    _ = _ := by simp [Fintype.card_perm]

theorem house_resultant_bound (f g : K[X]) (m n : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hf : ∀ i, house (f.coeff i) ≤ E) (hg : ∀ i, house (g.coeff i) ≤ E) :
    house (f.resultant g m n) ≤ (m + n).factorial * E ^ (m + n) := by
  refine house_det_bound_interp_poly_house_bounds _ E fun i j => ?_
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg, hE, house_zero_interp_poly_house_bounds]

end House

section Degree

variable {S : Type*} [CommRing S] {G : ℕ}

theorem resultant_total_degree_bound (f g : (MvPolynomial (Fin G) S)[X]) (m n B : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ B) (hg : ∀ i, (g.coeff i).totalDegree ≤ B) :
    (f.resultant g m n).totalDegree ≤ (m + n) * B := by
  have hA : ∀ i j, (Polynomial.sylvester f g m n i j).totalDegree ≤ B := by
    intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> simp [hf, hg]
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  rw [Units.smul_def]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (Polynomial.sylvester f g m n (σ i) i).totalDegree ≤ ∑ _i : Fin (m + n), B :=
        Finset.sum_le_sum fun i _ => hA _ _
    _ = (m + n) * B := by simp

end Degree

section Field

theorem integral_normalization_preserves_separability {F : Type*} [Field F] [Infinite F] (P : F[X])
    (hP : P.Separable) (hd : 1 ≤ P.natDegree) : P.integralNormalization.Separable := by
  set c := P.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hd)
  set q : F[X] := Polynomial.C c⁻¹ * Polynomial.X
  have key : P.integralNormalization = Polynomial.C (c ^ (P.natDegree - 1)) * P.comp q := by
    apply Polynomial.funext
    intro y
    have := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd (RingHom.id F) (c⁻¹ * y)
    simp only [RingHom.id_apply, Polynomial.eval₂_id] at this
    rw [mul_inv_cancel_left₀ hc] at this
    rw [this]
    simp [q, c, Polynomial.eval_comp]
  rw [Polynomial.separable_def] at hP ⊢
  have hcop := hP.map (Polynomial.compRingHom q)
  simp only [Polynomial.coe_compRingHom_apply] at hcop
  rw [key, Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_C_mul_X,
    isCoprime_mul_unit_left (Polynomial.isUnit_C.mpr (pow_ne_zero _ hc).isUnit),
    isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr (inv_ne_zero hc).isUnit)]
  exact hcop

end Field

section Relation

variable {L : field_structure_def} [NumberField L] {G δ : ℕ}

noncomputable def ring_of_integers_to_number_field_map (L : field_structure_def) : 𝓞 L →+* algebraic_closure_Q_galois_stabilizer_arithmetic :=
  (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic).comp (algebraMap (𝓞 L) L)

theorem ring_of_integers_map_injective : Function.Injective (ring_of_integers_to_number_field_map L) :=
  (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic).injective.comp (IsFractionRing.injective (𝓞 L) L)

omit [NumberField L] in
theorem map_mv_poly_preserves_property (q : MvPolynomial (Fin G) (𝓞 L)) :
    coeffs_in_field_and_integral L (MvPolynomial.map (ring_of_integers_to_number_field_map L) q) := by
  intro d
  rw [MvPolynomial.coeff_map]
  refine ⟨by simp [ring_of_integers_to_number_field_map], ?_⟩
  exact (RingOfIntegers.isIntegral_coe _).map (IsScalarTower.toAlgHom ℤ L algebraic_closure_Q_galois_stabilizer_arithmetic)

noncomputable def eval_mv_poly_at_integer_point (L : field_structure_def) (u₀ : Fin G → ℤ) :
    MvPolynomial (Fin G) (𝓞 L) →+* L :=
  (algebraMap (𝓞 L) L).comp (MvPolynomial.eval fun j => ((u₀ j : ℤ) : 𝓞 L))

omit [NumberField L] in
theorem eval_commutes_with_map_interp_poly_house_bounds (u₀ : Fin G → ℤ) (q : MvPolynomial (Fin G) (𝓞 L)) :
    ring_hom_from_pq u₀ (MvPolynomial.map (ring_of_integers_to_number_field_map L) q) = algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic (eval_mv_poly_at_integer_point L u₀ q) := by
  have : (ring_hom_from_pq u₀).comp (MvPolynomial.map (ring_of_integers_to_number_field_map L)) = (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic).comp (eval_mv_poly_at_integer_point L u₀) :=
    MvPolynomial.ringHom_ext (fun r => by simp [ring_of_integers_to_number_field_map, eval_mv_poly_at_integer_point]) (fun i => by simp [eval_mv_poly_at_integer_point])
  exact congr($this q)

theorem house_bound_eval_coeff (u₀ : Fin G → ℤ)
    (w : (Fin δ → Option (Option (Fin G))) → 𝓞 L) (H N : ℝ) (hN : 1 ≤ N)
    (hu : ∀ j, |(u₀ j : ℝ)| ≤ N)
    (hw : ∀ m, house (algebraMap (𝓞 L) L (w m)) ≤ Real.exp H) (k : ℕ) :
    house (eval_mv_poly_at_integer_point L u₀ ((eval_2 w).coeff k)) ≤ ((G : ℝ) + 2) ^ δ * Real.exp H * N ^ δ := by
  rw [interp_poly_coeff_formula, map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  have hfac : ∀ o : Option (Option (Fin G)), house (eval_mv_poly_at_integer_point L u₀ (option_to_mv_poly o)) ≤ N := by
    rintro (_ | _ | i)
    · simpa [option_to_mv_poly, house_one_interp_poly_house_bounds] using hN
    · simpa [option_to_mv_poly, house_one_interp_poly_house_bounds] using hN
    · simpa [option_to_mv_poly, eval_mv_poly_at_integer_point] using hu i
  have log_height_bound_2 : ∀ m : Fin δ → Option (Option (Fin G)), house (eval_mv_poly_at_integer_point L u₀
      (if k = ∑ j, fin_to_finsupp_degree_vector (m j) then MvPolynomial.C (w m) * ∏ j, option_to_mv_poly (m j) else 0)) ≤
        Real.exp H * N ^ δ := by
    intro m
    split_ifs
    · rw [map_mul, map_prod]
      refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _) (Real.exp_pos _).le)
      · simpa [eval_mv_poly_at_integer_point] using hw m
      · refine (house_prod_le_prod_interp_poly_house_bounds _ _).trans ?_
        calc ∏ j, house (eval_mv_poly_at_integer_point L u₀ (option_to_mv_poly (m j))) ≤ ∏ _j : Fin δ, N :=
              Finset.prod_le_prod₀ (fun _ _ => house_nonneg _) fun j _ => hfac _
          _ = N ^ δ := by simp
    · rw [map_zero, house_zero_interp_poly_house_bounds]
      positivity
  calc _ ≤ ∑ _m : Fin δ → Option (Option (Fin G)), Real.exp H * N ^ δ :=
        Finset.sum_le_sum fun m _ => log_height_bound_2 m
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

theorem house_bound_integral_normalization_coeff (u₀ : Fin G → ℤ)
    (P : (MvPolynomial (Fin G) (𝓞 L))[X]) (B : ℝ) (hB : 1 ≤ B)
    (hP : ∀ k, house (eval_mv_poly_at_integer_point L u₀ (P.coeff k)) ≤ B) (hd : 1 ≤ P.natDegree)
    (nat_degree_le_delta : P.natDegree ≤ δ) (k : ℕ) :
    house (eval_mv_poly_at_integer_point L u₀ (P.integralNormalization.coeff k)) ≤ B ^ δ := by
  rw [Polynomial.integralNormalization_coeff]
  split_ifs with h
  · rw [map_one, house_one_interp_poly_house_bounds]
    exact one_le_pow₀ hB
  · rw [map_mul, map_pow]
    refine (house_mul_le _ _).trans ?_
    refine (mul_le_mul (hP k)
      ((house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) (hP _) _))
      (house_nonneg _) (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hB (by omega)

theorem house_bound_derivative_coeff (u₀ : Fin G → ℤ) (Φ : (MvPolynomial (Fin G) (𝓞 L))[X])
    (B : ℝ) (hB : 0 ≤ B) (hΦ : ∀ k, house (eval_mv_poly_at_integer_point L u₀ (Φ.coeff k)) ≤ B) (nat_degree_le_delta : Φ.natDegree ≤ δ)
    (k : ℕ) : house (eval_mv_poly_at_integer_point L u₀ ((Polynomial.derivative Φ).coeff k)) ≤ δ * B := by
  rw [Polynomial.coeff_derivative, map_mul]
  by_cases hk : k + 1 ≤ Φ.natDegree
  · have : eval_mv_poly_at_integer_point L u₀ ((k : MvPolynomial (Fin G) (𝓞 L)) + 1) = ((k + 1 : ℕ) : L) := by simp
    rw [this, mul_comm, house_nat_mul]
    exact mul_le_mul (by exact_mod_cast hk.trans nat_degree_le_delta) (hΦ _) (house_nonneg _) (by positivity)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul, house_zero_interp_poly_house_bounds]
    positivity

theorem total_degree_integral_normalization_bound {S : Type*} [CommRing S]
    (P : (MvPolynomial (Fin G) S)[X]) (hP : ∀ k, (P.coeff k).totalDegree ≤ δ)
    (nat_degree_le_delta : P.natDegree ≤ δ) (k : ℕ) :
    (P.integralNormalization.coeff k).totalDegree ≤ δ + δ * δ := by
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  · simp
  · refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hP k) ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul (by omega) (hP _)

theorem derivative_coeff_total_degree_bound_gaussian_theta_transformations {S : Type*} [CommRing S] (Φ : (MvPolynomial (Fin G) S)[X])
    (B : ℕ) (hΦ : ∀ k, (Φ.coeff k).totalDegree ≤ B) (k : ℕ) :
    ((Polynomial.derivative Φ).coeff k).totalDegree ≤ B := by
  rw [Polynomial.coeff_derivative]
  have : Φ.coeff (k + 1) * ((k : MvPolynomial (Fin G) S) + 1) = (k + 1 : ℕ) • Φ.coeff (k + 1) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [this]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (hΦ _)

end Relation

section Point

variable {L : field_structure_def} [NumberField L] {G : ℕ}

theorem resultant_nonzero_for_separable (P : (MvPolynomial (Fin G) (𝓞 L))[X])
    (hP : separable_nonconstant_poly (P.map (MvPolynomial.map (ring_of_integers_to_number_field_map L)))) :
    P.integralNormalization.resultant (Polynomial.derivative P.integralNormalization) ≠ 0 := by
  set F := FractionRing (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic)
  set ψ : MvPolynomial (Fin G) (𝓞 L) →+* F :=
    (algebraMap (MvPolynomial (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic) F).comp (MvPolynomial.map (ring_of_integers_to_number_field_map L))
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective _ F).comp (MvPolynomial.map_injective _ ring_of_integers_map_injective)
  have : Infinite F :=
    Infinite.of_injective _
      ((IsFractionRing.injective _ F).comp (MvPolynomial.C_injective (Fin G) algebraic_closure_Q_galois_stabilizer_arithmetic))
  obtain ⟨hd, hsep⟩ := hP
  rw [Polynomial.map_map] at hsep
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ ring_of_integers_map_injective)] at hd
  have hl : ψ P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ hψ).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hd))
  have e : ψ (P.integralNormalization.resultant (Polynomial.derivative P.integralNormalization)) =
      (P.map ψ).integralNormalization.resultant
        (Polynomial.derivative (P.map ψ).integralNormalization) := by
    rw [Polynomial.integralNormalization_map _ _ hl, Polynomial.derivative_map,
      Polynomial.natDegree_map_eq_of_injective hψ, Polynomial.natDegree_map_eq_of_injective hψ,
      Polynomial.resultant_map_map]
  have h_integral_sep := integral_normalization_preserves_separability _ hsep
    (by rwa [Polynomial.natDegree_map_eq_of_injective hψ])
  intro h0
  rw [h0, map_zero] at e
  exact Polynomial.resultant_ne_zero _ _ ((Polynomial.separable_def _).mp h_integral_sep) e.symm

omit [NumberField L] in
theorem bounded_point_existence (Q : MvPolynomial (Fin G) (𝓞 L)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : Q.totalDegree ≤ D) : ∃ u₀ : Fin G → ℤ, (∀ j, 0 ≤ u₀ j ∧ u₀ j ≤ D) ∧
      MvPolynomial.eval (fun j => ((u₀ j : ℤ) : 𝓞 L)) Q ≠ 0 := by
  classical
  set S : Finset (𝓞 L) := (Finset.range (D + 1)).image fun k : ℕ => (k : 𝓞 L)
  have hS : S.card = D + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have log_height_upper_bound_height_bounds_and_monotonicity := MvPolynomial.schwartz_zippel_totalDegree hQ S
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Fintype.piFinset fun _ => S, MvPolynomial.eval x Q ≠ 0 := by
    by_contra! h
    rw [Finset.filter_true_of_mem h, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at log_height_upper_bound_height_bounds_and_monotonicity
    push_cast at log_height_upper_bound_height_bounds_and_monotonicity
    have hpos : (0 : ℚ≥0) < ((D : ℚ≥0) + 1) ^ G := by positivity
    rw [div_self hpos.ne', le_div_iff₀ (by positivity), one_mul] at log_height_upper_bound_height_bounds_and_monotonicity
    have : (D : ℚ≥0) + 1 ≤ (D : ℚ≥0) := log_height_upper_bound_height_bounds_and_monotonicity.trans (by exact_mod_cast hD)
    exact absurd this (not_le.mpr (lt_add_one _))
  have hxS : ∀ j, ∃ k : ℕ, k ≤ D ∧ (k : 𝓞 L) = x j := by
    intro j
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx j)
    exact ⟨k, by rw [Finset.mem_range] at hk; omega, e⟩
  choose k hk hkx using hxS
  refine ⟨fun j => k j,
    fun j => ⟨by positivity, show ((k j : ℕ) : ℤ) ≤ D by exact_mod_cast hk j⟩, ?_⟩
  have : (fun j => (((k j : ℕ) : ℤ) : 𝓞 L)) = x := funext fun j => by simp [hkx]
  rw [this]
  exact hx0

end Point

theorem exp_sum_inequality (t δ G : ℕ) (hδ : δ ≤ t) (hG : G ≤ t) (H N : ℝ) (hH : 0 ≤ H) (hN1 : 1 ≤ N)
    (hN : N ≤ ((t : ℝ) + 2) ^ 5) :
    ((2 * δ).factorial : ℝ) * ((δ + 1) * (((G : ℝ) + 2) ^ δ * Real.exp H * N ^ δ) ^ δ) ^ (2 * δ) ≤
      Real.exp (((t : ℝ) + 2) ^ 6 * (1 + H)) := by
  set M : ℝ := (t : ℝ) + 2 with hM
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hM1 : 1 ≤ M := by linarith
  set a := Real.exp M with ha
  have analytic_at_m : M ≤ a := by linarith [Real.add_one_le_exp M]
  have imaginary_part_inequality : 1 ≤ a := hM1.trans analytic_at_m
  set b := Real.exp H with hb
  have hb1 : 1 ≤ b := Real.one_le_exp hH
  have h_delta_le_t : (δ : ℝ) ≤ t := by exact_mod_cast hδ
  have h_aeval_ne_zero : (G : ℝ) ≤ t := by exact_mod_cast hG
  have h1 : ((2 * δ).factorial : ℝ) ≤ a ^ (4 * t) := by
    have hf : (2 * δ).factorial ≤ (2 * δ) ^ (2 * δ) := Nat.factorial_le_pow _
    have h2 : ((2 * δ : ℕ) : ℝ) ≤ M ^ 2 := by push_cast; nlinarith
    calc ((2 * δ).factorial : ℝ) ≤ ((2 * δ : ℕ) : ℝ) ^ (2 * δ) := by exact_mod_cast hf
      _ ≤ (M ^ 2) ^ (2 * δ) := pow_le_pow_left₀ (by positivity) h2 _
      _ ≤ (a ^ 2) ^ (2 * δ) :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) analytic_at_m _) _
      _ ≤ (a ^ 2) ^ (2 * t) := pow_le_pow_right₀ (one_le_pow₀ imaginary_part_inequality) (by omega)
      _ = a ^ (4 * t) := by rw [← pow_mul]; ring_nf
  have term_wlvqbu : ((G : ℝ) + 2) ^ δ ≤ a ^ t :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ imaginary_part_inequality hδ)
  have h_power_bound_2 : N ^ δ ≤ a ^ (5 * t) := by
    calc N ^ δ ≤ (a ^ 5) ^ δ :=
          pow_le_pow_left₀ (by linarith) (hN.trans (pow_le_pow_left₀ (by linarith) analytic_at_m _)) _
      _ ≤ (a ^ 5) ^ t := pow_le_pow_right₀ (one_le_pow₀ imaginary_part_inequality) hδ
      _ = a ^ (5 * t) := by rw [← pow_mul, mul_comm]
  have hB1 : 1 ≤ ((G : ℝ) + 2) ^ δ * b * N ^ δ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hb1)
      (one_le_pow₀ hN1)
  have hB : ((G : ℝ) + 2) ^ δ * b * N ^ δ ≤ a ^ t * b * a ^ (5 * t) := by gcongr
  have h_power_ineq_2 : (((G : ℝ) + 2) ^ δ * b * N ^ δ) ^ δ ≤ (a ^ t * b * a ^ (5 * t)) ^ t :=
    (pow_le_pow_left₀ (by linarith) hB _).trans (pow_le_pow_right₀ (hB1.trans hB) hδ)
  have fourier_parity : 1 ≤ ((δ : ℝ) + 1) * (((G : ℝ) + 2) ^ δ * b * N ^ δ) ^ δ :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hB1)
  have hE : ((δ : ℝ) + 1) * (((G : ℝ) + 2) ^ δ * b * N ^ δ) ^ δ ≤
      a * (a ^ t * b * a ^ (5 * t)) ^ t :=
    mul_le_mul (by linarith) h_power_ineq_2 (by positivity) (by positivity)
  have implies_euclidean_plane : (((δ : ℝ) + 1) * (((G : ℝ) + 2) ^ δ * b * N ^ δ) ^ δ) ^ (2 * δ) ≤
      (a * (a ^ t * b * a ^ (5 * t)) ^ t) ^ (2 * t) :=
    (pow_le_pow_left₀ (by linarith) hE _).trans (pow_le_pow_right₀ (fourier_parity.trans hE) (by omega))
  calc _ ≤ a ^ (4 * t) * (a * (a ^ t * b * a ^ (5 * t)) ^ t) ^ (2 * t) :=
        mul_le_mul h1 implies_euclidean_plane (by positivity) (by positivity)
    _ = a ^ (6 * t + 12 * t ^ 3) * b ^ (2 * t ^ 2) := by ring
    _ = Real.exp ((6 * t + 12 * t ^ 3 : ℕ) * M + (2 * t ^ 2 : ℕ) * H) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    _ ≤ Real.exp (M ^ 6 * (1 + H)) := by
        refine Real.exp_le_exp.mpr ?_
        have e1 : ((6 * t + 12 * t ^ 3 : ℕ) : ℝ) * M ≤ M ^ 6 := by
          have : 0 ≤ M ^ 6 - ((6 * t + 12 * t ^ 3 : ℕ) : ℝ) * M := by
            rw [hM]; push_cast; ring_nf; positivity
          linarith
        have e2 : ((2 * t ^ 2 : ℕ) : ℝ) ≤ M ^ 6 := by
          have : 0 ≤ M ^ 6 - ((2 * t ^ 2 : ℕ) : ℝ) := by
            rw [hM]; push_cast; ring_nf; positivity
          linarith
        nlinarith


end interp_poly_house_bounds

end matrix_quadratic_forms_2.field_jacobian_criterion_main
