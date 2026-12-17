module
public import Proofs.integral_element_height_bound

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework
namespace house_and_aeval_bounds
open NumberField Polynomial

theorem aeval_eq_sum_coeff {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]

variable {F : Type} [Field F] [NumberField F]

theorem basis_repr_of_aeval (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [aeval_eq_sum_coeff θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

theorem aeval_injective_below_degree (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := basis_repr_of_aeval d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem monic_minpoly_divides (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at total_coeff_degree; omega
  rw [← modByMonic_eq_zero_iff_dvd h_nat_degree_bound]
  refine aeval_injective_below_degree d θ b hb _ (total_coeff_degree ▸ natDegree_modByMonic_lt R h_nat_degree_bound hf1) ?_
  have e : R %ₘ f + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ (R %ₘ f) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm

theorem aeval_coercion_commutes_house_and_aeval_bounds (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm

theorem oeF_injective {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h

theorem oeF_linear_indep_lifts (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => oeF_injective h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1

theorem minpoly_eq_monic_annihilator (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d) (hf : aeval θ f = 0) :
    minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), total_coeff_degree]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (h_nat_degree_bound.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := aeval_eq_sum_coeff θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this

theorem aeval_mod_eq_aeval {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ (p %ₘ f) = aeval θ p := by
  have e : p %ₘ f + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]

def power_basis_of_linear_independent_powers (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (factorial_smul_divided_power : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, factorial_smul_divided_power⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp

theorem power_basis_of_linear_independent_powers_basis_eq_powers (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (factorial_smul_divided_power : 0 < d) (a : Fin d) : (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).basis a = θ ^ (a : ℕ) :=
  (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).basis_eq_pow a

theorem discriminant_formula_via_norm_derivative (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (factorial_smul_divided_power : 0 < d) (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).basis =
      (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).gen = θ := rfl
  rw [hg, minpoly_eq_monic_annihilator d θ hind f h_nat_degree_bound total_coeff_degree hf, derivative_map, aeval_map_algebraMap]

theorem discriminant_times_element_in_integer_span (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (factorial_smul_divided_power : 0 < d) (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (power_basis_of_linear_independent_powers d (θ : F) hind hd factorial_smul_divided_power).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have in_tsch_eval : aeval (θ : F) f = 0 := by rw [← aeval_coercion_commutes_house_and_aeval_bounds, hf]; rfl
  have hg : IsIntegral ℤ (power_basis_of_linear_independent_powers d (θ : F) hind hd factorial_smul_divided_power).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at total_coeff_degree; omega
  have hlt : (p %ₘ f).natDegree < d := total_coeff_degree ▸ natDegree_modByMonic_lt p h_nat_degree_bound hf1
  refine ⟨fun a => (p %ₘ f).coeff a, ?_⟩
  rw [← aeval_eq_sum_coeff θ d _ hlt]
  apply oeF_injective
  rw [aeval_coercion_commutes_house_and_aeval_bounds, aeval_mod_eq_aeval (θ : F) f in_tsch_eval p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (power_basis_of_linear_independent_powers d (θ : F) hind hd factorial_smul_divided_power).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp

def multiplication_matrix_mod_f_house_and_aeval_bounds (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i

theorem bezout_identity_for_norm_derivative (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (factorial_smul_divided_power : 0 < d) (f : ℤ[X]) (h_nat_degree_bound : f.Monic) (total_coeff_degree : f.natDegree = d)
    (hf : aeval θ f = 0) :
    ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧
      ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := power_basis_of_linear_independent_powers_basis_eq_powers d θ hind hd factorial_smul_divided_power
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at total_coeff_degree; omega
  have hM : Algebra.leftMulMatrix (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).basis (aeval θ (derivative f)) =
      (multiplication_matrix_mod_f_house_and_aeval_bounds d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ (((derivative f * X ^ (j : ℕ)) %ₘ f).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ ((derivative f * X ^ (j : ℕ)) %ₘ f) := by
      rw [aeval_mod_eq_aeval θ f hf, map_mul, map_pow, aeval_X]
    have hlt : ((derivative f * X ^ (j : ℕ)) %ₘ f).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) h_nat_degree_bound hf1
      omega
    rw [e]
    refine (basis_repr_of_aeval d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).basis (aeval θ (derivative f)))
        ((multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have det_bound_divisibility : (((multiplication_matrix_mod_f_house_and_aeval_bounds d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (power_basis_of_linear_independent_powers d θ hind hd factorial_smul_divided_power).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (multiplication_matrix_mod_f_house_and_aeval_bounds d f)
  have bounded_dep_constant : (multiplication_matrix_mod_f_house_and_aeval_bounds d f).det = (-1) ^ d * (multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly).comp (derivative f) +
      C ((multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly
    have : aeval θ (derivative f * (divX (multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly).comp (derivative f) +
        C ((multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := monic_minpoly_divides d θ _ hb f h_nat_degree_bound total_coeff_degree factorial_smul_divided_power hf _ hR
  refine ⟨(multiplication_matrix_mod_f_house_and_aeval_bounds d f).det, det_bound_divisibility, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (multiplication_matrix_mod_f_house_and_aeval_bounds d f).charpoly).comp (derivative f)), ?_⟩
  rw [bounded_dep_constant, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg

theorem house_mul_le_mul_house_function_and_theta_polynomials (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem house_nonneg_house_function_and_theta_polynomials (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem house_subadditive_house_and_aeval_bounds_2 {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s, house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem house_one_le_one_house_function_and_theta_polynomials : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem house_pow_le_pow_house (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using house_one_le_one_house_function_and_theta_polynomials
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (house_mul_le_mul_house_function_and_theta_polynomials _ _).trans (mul_le_mul_of_nonneg_right ih (house_nonneg_house_function_and_theta_polynomials _))

theorem house_derivative_bound_house_and_aeval_bounds (d : ℕ) (θ : F) (f : ℤ[X]) (total_coeff_degree : f.natDegree = d) (factorial_smul_divided_power : 0 < d) (M : ℝ) (omega1_relation : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (one_le_h : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_coeff θ d _ hlt]
  refine (house_subadditive_house_and_aeval_bounds_2 _ _).trans ?_
  have log_height_bound : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (house_mul_le_mul_house_function_and_theta_polynomials _ _).trans ?_
    apply mul_le_mul _ _ (house_nonneg_house_function_and_theta_polynomials _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) omega1_relation
    · refine (house_pow_le_pow_house _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (house_nonneg_house_function_and_theta_polynomials _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ one_le_h (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) :=
        Finset.sum_le_sum fun a _ => log_height_bound a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp

theorem norm_bounded_by_house_pow_dim (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem coeff_bound_via_house (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (exists_orthogonal_nilpotent_element : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [exists_orthogonal_nilpotent_element, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)

theorem log_bound_for_integer (d : ℕ) (factorial_smul_divided_power : 0 < d) (N : ℤ) (H X : ℝ) (one_le_h : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :
    negation_vector N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast factorial_smul_divided_power
  have moller_character_formula : (d : ℝ) ≠ 0 := by positivity
  have h_alg_indep_apply : H ≠ 0 := by positivity
  have omega1_relation : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ h_alg_indep_apply) (by norm_num)
  have h_det_eq : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero omega1_relation moller_character_formula
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ h_alg_indep_apply
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero h_det_eq hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ one_le_h
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have ratio_bilinear_derivation_difference : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ one_le_h
    have bounded_rational_projection_from_linear_map : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have bounded_height_and_index_main_implication : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le bounded_rational_projection_from_linear_map hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le bounded_height_and_index_main_implication ratio_bilinear_derivation_difference)
  unfold negation_vector
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul moller_character_formula hX1, Real.log_mul h_det_eq hP, Real.log_mul omega1_relation moller_character_formula,
      Real.log_mul (pow_ne_zero _ h_alg_indep_apply) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub factorial_smul_divided_power]; simp
  rw [hc] at h2
  have h_log_nonneg_7 : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have linear_le_tower : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have l_pos : 0 ≤ Real.log H := Real.log_nonneg one_le_h
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) linear_le_tower
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have choice_I2_lower_bound : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤
      (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have choice_alpha_exponential_bound := mul_le_mul_of_nonneg_left choice_I2_lower_bound (show (0 : ℝ) ≤ d by positivity)
  have choice_lower_bound : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have choice_K_times_bound_choice_cardinality_bounds_2 := mul_le_mul_of_nonneg_right choice_lower_bound (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith

end house_and_aeval_bounds

open house_and_aeval_bounds Polynomial NumberField in
theorem exists_common_denominator_finset : discriminant_and_integral_basis := by
  intro F _ _ d θ f hd h_nat_degree_bound total_coeff_degree bounded_integral_power_and_root hind hH
  have factorial_smul_divided_power : 0 < d := hd ▸ Module.finrank_pos
  have linear_indep_lifts := oeF_linear_indep_lifts d θ hind
  have in_tsch_eval : aeval (θ : F) f = 0 := by rw [← aeval_coercion_commutes_house_and_aeval_bounds, bounded_integral_power_and_root]; rfl
  have exists_orthogonal_nilpotent_element := minpoly_eq_monic_annihilator d (θ : F) linear_indep_lifts f h_nat_degree_bound total_coeff_degree in_tsch_eval
  obtain ⟨N, hN, A, B, hAB⟩ := bezout_identity_for_norm_derivative d (θ : F) linear_indep_lifts hd factorial_smul_divided_power f h_nat_degree_bound total_coeff_degree in_tsch_eval
  have ih_result_2 : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [aeval_coercion_commutes_house_and_aeval_bounds, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have abs_sign_eq_one : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro valuation_bound_submodule_2
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, valuation_bound_submodule_2]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := aeval_injective_below_degree d (θ : F) _ (power_basis_of_linear_independent_powers_basis_eq_powers d (θ : F) linear_indep_lifts hd factorial_smul_divided_power) _ hlt hY
    have hc := congrArg (fun p => Polynomial.coeff p (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← total_coeff_degree]; exact h_nat_degree_bound
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub factorial_smul_divided_power]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := discriminant_lower_bound_number_field F
    have one_le_h : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := coeff_bound_via_house d (θ : F) hd f exists_orthogonal_nilpotent_element
    have h_coeff_bound := house_derivative_bound_house_and_aeval_bounds d (θ : F) f total_coeff_degree factorial_smul_divided_power _ (by positivity) hc _ one_le_h (le_max_right _ _)
    have hnorm := norm_bounded_by_house_pow_dim (aeval θ (derivative f))
    rw [aeval_coercion_commutes_house_and_aeval_bounds, hd, ← ih_result_2] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (house_nonneg_house_function_and_theta_polynomials _) h_coeff_bound _)
    have hb := log_bound_for_integer d factorial_smul_divided_power N _ _ one_le_h hX hH hN'
    have e : negation_vector ((-1) ^ (d * (d - 1) / 2) * N) = negation_vector N := by
      unfold negation_vector
      rw [Int.cast_mul, abs_mul, abs_sign_eq_one, one_mul]
    rw [e]
    exact hb
  · refine discriminant_times_element_in_integer_span d θ linear_indep_lifts hd factorial_smul_divided_power f h_nat_degree_bound total_coeff_degree bounded_integral_power_and_root _ ?_
    rw [discriminant_formula_via_norm_derivative d (θ : F) linear_indep_lifts hd factorial_smul_divided_power f h_nat_degree_bound total_coeff_degree in_tsch_eval, ← hN]
    push_cast
    ring

end bounded_height_framework
