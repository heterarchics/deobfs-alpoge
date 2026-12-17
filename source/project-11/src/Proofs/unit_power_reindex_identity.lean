import Proofs.witt_vector_filtration_5

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open entropy_decomposition_determinant Polynomial

section Algebra

variable {S : Type} [CommRing S]

private theorem cancel_unit_product {d w b t β b' : S} {K : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (h : d * w ^ K * b * t * β = w ^ K * b * t * b') :
    d * β = b' :=
  hD.mul_left_cancel (by linear_combination d * h)

private theorem shift_unit_power {d w b t u Z c P : S} {K j : ℕ} (j_not_in_k : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w j_not_in_k
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
      (d * b * t * c * P * u ^ j) * hK)

private theorem shift_unit_power_left {d w b' b t u Z c P : S} {K j : ℕ} (j_not_in_k : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * b) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * b) * t * Z = d * w ^ (K - j) * b' * t * c * P) :
    b * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w j_not_in_k
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination b * h - (d * b' * b * t * c * P * w ^ (K - j)) * hq +
      (d * b' * b * t * c * P * u ^ j) * hK)

private theorem cancel_to_unit_power {d w b t u Z g : S} {K e : ℕ} (h_all_e_in_k2 : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_all_e_in_k2
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

private theorem unit_product_identity_valuation_filtration_witt_vectors {d w b t u Z : S} {K N m : ℕ}
    (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

private theorem rearrange_power_product_identity {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private theorem split_unit_power {g w u : S} {e j N : ℕ} (hu : u * w = 1)
    (hN : e + j = N) : g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

private theorem sum_mul_inv_reindex (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m =
      ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s (Finset.mem_range_succ_iff.mp hk)
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

end Algebra

variable {γ σ ν : Type}

def rename_option_variable (γ σ ν : Type) :
    MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

def eval_at_none (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (rename_option_variable γ σ ν) (MvPolynomial.X (.inr (.inr none)))

private theorem eval_comp_rename_valuation_filtration_witt_vectors {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) :
    (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x).comp (rename_option_variable γ σ ν) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, rename_option_variable])
    (fun i => by rcases i with g | l <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, rename_option_variable])

private theorem eval_eval_at_none {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (eval_at_none a) =
      (a.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [eval_at_none, hom_eval₂, eval_comp_rename_valuation_filtration_witt_vectors, eval_map]
  simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

private theorem eval_rename_eq {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) (q : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (rename_option_variable γ σ ν q) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.map id some) q :=
  RingHom.congr_fun (eval_comp_rename_valuation_filtration_witt_vectors c x) q

variable {ζ φ : Type} (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def derivative_W_eval : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := eval_at_none (derivative 𝒜.W)

def degree_bound_valuation_filtration_witt_vectors : ℕ := 𝒜.W.natDegree + M + 1

def hasse_coeff (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * eval_at_none (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    eval_at_none 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def auxiliary_polynomial_valuation_filtration_witt_vectors : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (hasse_coeff 𝒜 j * derivative_W_eval 𝒜 ^ (j : ℕ)) * X) τ

def resultant_like : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((auxiliary_polynomial_valuation_filtration_witt_vectors 𝒜 τ).natDegree + 1),
    (auxiliary_polynomial_valuation_filtration_witt_vectors 𝒜 τ).coeff k *
      (derivative_W_eval 𝒜 ^ 𝒜.W.natDegree) ^ ((auxiliary_polynomial_valuation_filtration_witt_vectors 𝒜 τ).natDegree - k)

private theorem resultant_inversion_identity {S : Type} [CommRing S] (c : γ → S)
    (x : σ ⊕ Option ν → S) {u : S} (hu : u * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (derivative_W_eval 𝒜) = 1) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (resultant_like 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_valuation_filtration_witt_vectors 𝒜 τ).natDegree =
      MvPolynomial.aeval
          (fun j => mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (hasse_coeff 𝒜 j * derivative_W_eval 𝒜 ^ (j : ℕ)) *
        u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (derivative_W_eval 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [resultant_like, map_sum, Finset.sum_mul]
  simp only [map_mul, map_pow]
  rw [← Finset.sum_mul, sum_mul_inv_reindex _ _ _ _ hs, ← eval₂_eq_sum_range,
    auxiliary_polynomial_valuation_filtration_witt_vectors, ← coe_eval₂RingHom, MvPolynomial.map_aeval]
  congr 1
  ext <;> simp [eval₂_pow]

variable [Fintype φ] [DecidableEq φ]

def product_beta : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, eval_at_none (𝒜.β f)

def discriminant_expression : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  rename_option_variable γ σ ν 𝒜.D * derivative_W_eval 𝒜 ^ degree_bound_valuation_filtration_witt_vectors 𝒜 M * product_beta 𝒜 * resultant_like 𝒜 τ

def cofactor_by_case (f : φ) :
    witt_index_type 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => rename_option_variable γ σ ν 𝒜.D * derivative_W_eval 𝒜 ^ (degree_bound_valuation_filtration_witt_vectors 𝒜 M - (𝒜.W.natDegree - j)) *
      product_beta 𝒜 * resultant_like 𝒜 τ * hasse_coeff 𝒜 j
  | .inr (.inl (some i, j)) => derivative_W_eval 𝒜 ^ (degree_bound_valuation_filtration_witt_vectors 𝒜 M - j) * product_beta 𝒜 *
      resultant_like 𝒜 τ * eval_at_none (hasseDeriv j (𝒜.z f i)) * (-eval_at_none 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => rename_option_variable γ σ ν 𝒜.D * derivative_W_eval 𝒜 ^ (degree_bound_valuation_filtration_witt_vectors 𝒜 M - j) *
      (∏ g ∈ Finset.univ.erase f, eval_at_none (𝒜.β g)) * resultant_like 𝒜 τ *
      eval_at_none (hasseDeriv j (𝒜.β f)) * (-eval_at_none 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => rename_option_variable γ σ ν 𝒜.D * derivative_W_eval 𝒜 ^ degree_bound_valuation_filtration_witt_vectors 𝒜 M *
      product_beta 𝒜 * (derivative_W_eval 𝒜 ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_valuation_filtration_witt_vectors 𝒜 τ).natDegree

def auxiliary_polynomial_data_instance : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ Option ν) (witt_index_type 𝒜.W.natDegree M ζ) φ where
  D := discriminant_expression 𝒜 M τ
  W := X
  z f w := C (cofactor_by_case 𝒜 M τ f w)
  β f := C (derivative_W_eval 𝒜 ^ degree_bound_valuation_filtration_witt_vectors 𝒜 M * product_beta 𝒜 * resultant_like 𝒜 τ *
    eval_at_none (𝒜.β f))
  monic := monic_X

theorem trivial_satisfaction_of_relation : witt_auxiliary_structure 𝒜 M τ (auxiliary_polynomial_data_instance 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (discriminant_expression 𝒜 M τ)) := hD
    simp only [discriminant_expression, map_mul, map_pow] at hD'
    have h_is_unit_left := isUnit_of_mul_isUnit_left hD'
    have diagonal_neg_x := isUnit_of_mul_isUnit_left h_is_unit_left
    have hb := isUnit_of_mul_isUnit_right h_is_unit_left
    have hw := (isUnit_pow_iff (by unfold degree_bound_valuation_filtration_witt_vectors; omega : degree_bound_valuation_filtration_witt_vectors 𝒜 M ≠ 0)).mp
      (isUnit_of_mul_isUnit_right diagonal_neg_x)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have homogeneous_form_eval_diophantine_approximation_main_2 (a) : (a.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (eval_at_none a) := (eval_eval_at_none c x a).symm
    have hχ (q) :
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (x ∘ Sum.map id some) q = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (rename_option_variable γ σ ν q) :=
      (eval_rename_eq c x q).symm
    refine ⟨u, by rw [derivative_map, homogeneous_form_eval_diophantine_approximation_main_2]; exact hu, by
      rw [hχ]; exact isUnit_of_mul_isUnit_left diagonal_neg_x, fun f => ?_⟩
    have hsplit : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (product_beta 𝒜) =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (∏ g ∈ Finset.univ.erase f, eval_at_none (𝒜.β g)) *
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (eval_at_none (𝒜.β f)) := by
      rw [product_beta, ← Finset.prod_erase_mul _ _ (Finset.mem_univ f), map_mul]
    have hbf : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (eval_at_none (𝒜.β f))) :=
      isUnit_of_mul_isUnit_right (hsplit ▸ hb)
    refine ⟨by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hbf, fun β hβ => ?_, fun Z morphism_evaluation_at_points => ?_⟩
    · have h : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (discriminant_expression 𝒜 M τ) * β = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x
          (derivative_W_eval 𝒜 ^ degree_bound_valuation_filtration_witt_vectors 𝒜 M * product_beta 𝒜 * resultant_like 𝒜 τ *
            eval_at_none (𝒜.β f)) := hβ.trans (eval₂_C _ _)
      simp only [discriminant_expression, map_mul, map_pow] at h
      rw [hχ, homogeneous_form_eval_diophantine_approximation_main_2]
      exact cancel_unit_product hD' h
    have h (w) : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (discriminant_expression 𝒜 M τ) * Z w =
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (cofactor_by_case 𝒜 M τ f w) := (morphism_evaluation_at_points w).trans (eval₂_C _ _)
    have hY (j : Fin 𝒜.W.natDegree) :
        Z (.inl j) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (hasse_coeff 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      have hj := h (.inl j)
      simp only [cofactor_by_case, discriminant_expression, map_mul, map_pow] at hj
      exact cancel_to_unit_power (by unfold degree_bound_valuation_filtration_witt_vectors; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · rw [hY j]
      simp only [hasseDeriv_map, homogeneous_form_eval_diophantine_approximation_main_2, hasse_coeff, map_mul, map_pow, map_neg, map_one]
      exact rearrange_power_product_identity (by omega)
    · have hj := h (.inr (.inl (some i, j)))
      simp only [cofactor_by_case, discriminant_expression, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, homogeneous_form_eval_diophantine_approximation_main_2, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact shift_unit_power (by unfold degree_bound_valuation_filtration_witt_vectors; omega) hD' hu hj
    · have hj := h (.inr (.inl (none, j)))
      simp only [cofactor_by_case, discriminant_expression, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj hD'
      simp only [hasseDeriv_map, homogeneous_form_eval_diophantine_approximation_main_2]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact shift_unit_power_left (by unfold degree_bound_valuation_filtration_witt_vectors; omega) hD' hu hj
    · have hj := h (.inr (.inr ()))
      simp only [cofactor_by_case, discriminant_expression, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (resultant_like 𝒜 τ) *
            (u ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_valuation_filtration_witt_vectors 𝒜 τ).natDegree := by
        rw [resultant_inversion_identity 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        rw [hY j, map_mul, map_pow]
        exact split_unit_power hu (by omega)
      rw [hτ]
      exact unit_product_identity_valuation_filtration_witt_vectors hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    change mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (discriminant_expression 𝒜 M τ) ≠ 0
    have hw : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (derivative_W_eval 𝒜) ≠ 0 := by
      rwa [derivative_W_eval, eval_eval_at_none, ← derivative_map]
    have aeval_sum_elim_eq : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (eval_at_none 𝒜.W) = 0 := by rwa [eval_eval_at_none]
    set u := (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (derivative_W_eval 𝒜))⁻¹
    have hu : u * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (derivative_W_eval 𝒜) = 1 := inv_mul_cancel₀ hw
    have hY (j : Fin 𝒜.W.natDegree) :
        mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (hasse_coeff 𝒜 j * derivative_W_eval 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
          if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      have h_power_eq := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by rw [← pow_succ, hj]
        have hq : (u * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (derivative_W_eval          𝒜)) ^ ((j : ℕ) + 1) = 1 := by
          rw [hu, one_pow]
        have hd : eval_at_none (derivative 𝒜.W) = derivative_W_eval 𝒜 := rfl
        simp only [hasse_coeff, h1, Nat.sub_self,        pow_zero, pow_one, hasseDeriv_one, hd, map_mul,
          map_pow, map_neg, map_one, mul_one]
        linear_combination
          (-(mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (derivative_W_eval 𝒜) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous       c x (derivative_W_eval 𝒜) ^ (j : ℕ))) *
              hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [hasse_coeff, map_mul, map_pow, aeval_sum_elim_eq,   zero_pow h1, mul_zero, zero_mul]
    have ht : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (resultant_like 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := resultant_inversion_identity 𝒜 τ c x hu
      simp only [h0, zero_mul, hY] at h2
      exact hτ h2.symm
    have hb : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (product_beta 𝒜) ≠ 0 := by
      rw [product_beta, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [eval_eval_at_none]; exact hβ f
    have hd : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (rename_option_variable γ σ ν 𝒜.D) ≠ 0 := by
      rwa [eval_rename_eq]
    simp only [discriminant_expression, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

theorem existence_of_satisfying_object {γ σ ν ζ φ : Type} [Finite φ] (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) : ∃ ℬ, witt_auxiliary_structure 𝒜 M τ ℬ := by
  classical
  have := Fintype.ofFinite φ
  exact ⟨auxiliary_polynomial_data_instance 𝒜 M τ, trivial_satisfaction_of_relation 𝒜 M τ⟩

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
