module
public import Proofs.witt_filtration_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.implicit_function_data_main_multivariable_approximation
open entropy_decomposition_determinant bounded_height_framework.V Polynomial

namespace polynomial_unit_cancellation

section Algebra
variable {S : Type} [CommRing S]

theorem unit_cancellation_polynomial_unit_cancellation {d w b t β arbitrary_element_extension : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * arbitrary_element_extension) : d * β = arbitrary_element_extension :=
  hD.mul_left_cancel (by linear_combination d * h)

theorem power_shift_cancellation {d w b t u Z c P : S} {K j : ℕ} (j_not_in_k : j ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w j_not_in_k
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq + (d * b * t * c * P * u ^ j) * hK)

theorem extended_power_shift_cancellation {d w b' arbitrary_element_extension t u Z c P : S} {K j : ℕ} (j_not_in_k : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * arbitrary_element_extension) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * arbitrary_element_extension) * t * Z = d * w ^ (K - j) * b' * t * c * P) : arbitrary_element_extension * Z = c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w j_not_in_k
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination arbitrary_element_extension * h - (d * b' * arbitrary_element_extension * t * c * P * w ^ (K - j)) * hq + (d * b' * arbitrary_element_extension * t * c * P * u ^ j) * hK)

theorem simplified_power_shift {d w b t u Z g : S} {K e : ℕ} (h_all_e_in_k2 : e ≤ K) (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w h_all_e_in_k2
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)

theorem inverse_power_identity {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t)) (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)

theorem power_rearrangement {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem power_conversion {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq

theorem sum_power_reversal (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1), a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2

theorem ring_hom_comm_aeval {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) = MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ

end Algebra

def subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom

variable {γ σ ν : Type}

def polynomial_specialization_2 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν) (MvPolynomial.X (.inr (.inr none)))

theorem composition_rename_compatibility {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (ring_hom_from_pq c x).comp (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν) = ring_hom_from_pq c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [ring_hom_from_pq, subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra])
    (fun i => by rcases i with g | l <;> simp [ring_hom_from_pq, subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra])

theorem eval_rename_composition_polynomial_unit_cancellation {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    ring_hom_from_pq c x (polynomial_specialization_2 a) = (a.map (ring_hom_from_pq c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [polynomial_specialization_2, hom_eval₂, composition_rename_compatibility, eval_map]
  congr 1
  simp [ring_hom_from_pq]

theorem eval_rename_constant {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    poly_eval_via_split_hom c x 0 (C a) = ring_hom_from_pq c x a :=
  eval₂_C _ _

variable {ζ φ : Type} (𝒜 : implicit_function_data_main_multivariable_approximation γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)

def renamed_derivative : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := polynomial_specialization_2 (derivative 𝒜.W)

def finsupp_of_fin_function : ℕ := 𝒜.W.natDegree + M + 1

def hasse_coefficient (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * polynomial_specialization_2 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    polynomial_specialization_2 𝒜.W ^ (𝒜.W.natDegree - j - 1)

def auxiliary_polynomial_polynomial_unit_cancellation : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)) * X) τ

def homogenized_polynomial_polynomial_unit_cancellation : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree + 1),
    (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).coeff k * (renamed_derivative 𝒜 ^ 𝒜.W.natDegree) ^ ((auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree - k)

theorem eval_homogenized_identity {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * ring_hom_from_pq c x (renamed_derivative 𝒜) = 1) :
    ring_hom_from_pq c x (homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => ring_hom_from_pq c x (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * ring_hom_from_pq c x (renamed_derivative 𝒜) ^ 𝒜.W.natDegree = 1 := by rw [← mul_pow, hu, one_pow]
  have h1 := ring_hom_comm_aeval (eval₂RingHom (ring_hom_from_pq c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc ring_hom_from_pq c x (homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree + 1),
          ring_hom_from_pq c x ((auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [homogenized_polynomial_polynomial_unit_cancellation, map_sum]
        simp only [map_mul, map_pow]
        exact sum_power_reversal _ _ _ _ hs
    _ = (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).eval₂ (ring_hom_from_pq c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [auxiliary_polynomial_polynomial_unit_cancellation, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]

variable [Fintype φ]

def product_of_beta : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, polynomial_specialization_2 (𝒜.β f)

def dl_power_product_def : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν 𝒜.D * renamed_derivative 𝒜 ^ finsupp_of_fin_function 𝒜 M * product_of_beta 𝒜 * homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ

def le_of_le_default (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν 𝒜.D * renamed_derivative 𝒜 ^ (finsupp_of_fin_function 𝒜 M - (𝒜.W.natDegree - j)) * product_of_beta 𝒜 * homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ *
      hasse_coefficient 𝒜 j
  | .inr (.inl (some i, j)) => renamed_derivative 𝒜 ^ (finsupp_of_fin_function 𝒜 M - j) * product_of_beta 𝒜 * homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ *
      polynomial_specialization_2 (hasseDeriv j (𝒜.z f i)) * (-polynomial_specialization_2 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν 𝒜.D * renamed_derivative 𝒜 ^ (finsupp_of_fin_function 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, polynomial_specialization_2 (𝒜.β g)) * homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ *
      polynomial_specialization_2 (hasseDeriv j (𝒜.β f)) * (-polynomial_specialization_2 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν 𝒜.D * renamed_derivative 𝒜 ^ finsupp_of_fin_function 𝒜 M * product_of_beta 𝒜 *
      (renamed_derivative 𝒜 ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree

def pair_def : implicit_function_data_main_multivariable_approximation γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := dl_power_product_def 𝒜 M τ
  W := X
  z f w := C (le_of_le_default 𝒜 M τ f w)
  β f := C (renamed_derivative 𝒜 ^ finsupp_of_fin_function 𝒜 M * product_of_beta 𝒜 * homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ * polynomial_specialization_2 (𝒜.β f))
  monic := monic_X

theorem weierstrass_preparation_trivial : hasse_deriv_lift_condition 𝒜 M τ (pair_def 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (ring_hom_from_pq c x (dl_power_product_def 𝒜 M τ)) := hD
    simp only [dl_power_product_def, map_mul, map_pow] at hD'
    have h_is_unit_left := isUnit_of_mul_isUnit_left hD'
    have diagonal_neg_x := isUnit_of_mul_isUnit_left h_is_unit_left
    have hb := isUnit_of_mul_isUnit_right h_is_unit_left
    have hd := isUnit_of_mul_isUnit_left diagonal_neg_x
    have hw := (isUnit_pow_iff (by unfold finsupp_of_fin_function; omega : finsupp_of_fin_function 𝒜 M ≠ 0)).mp (isUnit_of_mul_isUnit_right diagonal_neg_x)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have aeval_height_bound_height_valuation_bounds : ∀ a, (a.map (ring_hom_from_pq c (x ∘ Sum.map id some))).eval (x (.inr none)) = ring_hom_from_pq c x (polynomial_specialization_2 a) :=
      fun a => (eval_rename_composition_polynomial_unit_cancellation c x a).symm
    have hχ : ∀ q, ring_hom_from_pq c (x ∘ Sum.map id some) q = ring_hom_from_pq c x (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν q) :=
      fun q => (RingHom.congr_fun (composition_rename_compatibility c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, aeval_height_bound_height_valuation_bounds]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (ring_hom_from_pq c x (polynomial_specialization_2 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => polynomial_specialization_2 (𝒜.β g)) (Finset.mem_univ f))) hb
    refine ⟨by rw [aeval_height_bound_height_valuation_bounds]; exact hbf, fun β hβ => ?_, fun Z morphism_evaluation_at_points => ?_⟩
    · have h : ring_hom_from_pq c x (dl_power_product_def 𝒜 M τ) * β =
          poly_eval_via_split_hom c x 0 (C (renamed_derivative 𝒜 ^ finsupp_of_fin_function 𝒜 M * product_of_beta 𝒜 * homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ * polynomial_specialization_2 (𝒜.β f))) := hβ
      rw [eval_rename_constant] at h
      simp only [dl_power_product_def, map_mul, map_pow] at h
      rw [hχ, aeval_height_bound_height_valuation_bounds]
      exact unit_cancellation_polynomial_unit_cancellation hD' h
    have h : ∀ w, ring_hom_from_pq c x (dl_power_product_def 𝒜 M τ) * Z w = ring_hom_from_pq c x (le_of_le_default 𝒜 M τ f w) := fun w => by
      have h' : ring_hom_from_pq c x (dl_power_product_def 𝒜 M τ) * Z w = poly_eval_via_split_hom c x 0 (C (le_of_le_default 𝒜 M τ f w)) := morphism_evaluation_at_points w
      rwa [eval_rename_constant] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = ring_hom_from_pq c x (hasse_coefficient 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [le_of_le_default, dl_power_product_def, map_mul, map_pow] at hj
      exact simplified_power_shift (by unfold finsupp_of_fin_function; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have h_power_eq_3 := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, aeval_height_bound_height_valuation_bounds, hasse_coefficient, map_mul, map_pow, map_neg, map_one]
      exact power_rearrangement (by omega)
    · have h_j_invariant_2 := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [le_of_le_default, dl_power_product_def, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, aeval_height_bound_height_valuation_bounds, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact power_shift_cancellation (by unfold finsupp_of_fin_function; omega) hD' hu hj
    · have h_j_invariant_2 := j.isLt
      have hsplit : ring_hom_from_pq c x (product_of_beta 𝒜) =
          ring_hom_from_pq c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, polynomial_specialization_2 (𝒜.β g)) *
            ring_hom_from_pq c x (polynomial_specialization_2 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [product_of_beta, ← Finset.prod_erase_mul Finset.univ (fun g => polynomial_specialization_2 (𝒜.β g)) (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [le_of_le_default, dl_power_product_def, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have local_cont_diff_congruence := hD'
      rw [hsplit] at local_cont_diff_congruence
      simp only [hasseDeriv_map, aeval_height_bound_height_valuation_bounds]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact extended_power_shift_cancellation (by unfold finsupp_of_fin_function; omega) local_cont_diff_congruence hu hj
    · have hj := h (.inr (.inr ()))
      simp only [le_of_le_default, dl_power_product_def, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          ring_hom_from_pq c x (homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (auxiliary_polynomial_polynomial_unit_cancellation 𝒜 τ).natDegree := by
        rw [eval_homogenized_identity 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have h_power_eq_3 := j.isLt
        rw [hY j, map_mul, map_pow]
        exact power_conversion hu (by omega)
      rw [hτ]
      exact inverse_power_identity hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show ring_hom_from_pq c x (dl_power_product_def 𝒜 M τ) ≠ 0
    have hw : ring_hom_from_pq c x (renamed_derivative 𝒜) ≠ 0 := by
      rw [renamed_derivative, eval_rename_composition_polynomial_unit_cancellation, ← derivative_map]
      exact hW'
    have aeval_sum_elim_eq : ring_hom_from_pq c x (polynomial_specialization_2 𝒜.W) = 0 := by
      rw [eval_rename_composition_polynomial_unit_cancellation]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * ring_hom_from_pq c x (renamed_derivative 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have moller_column_decomposition : polynomial_specialization_2 (derivative 𝒜.W) = renamed_derivative 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, ring_hom_from_pq c x (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have h_power_eq_3 := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * ring_hom_from_pq c x (renamed_derivative 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [hasse_coefficient, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, moller_column_decomposition, map_mul, map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(ring_hom_from_pq c x (renamed_derivative 𝒜) * ring_hom_from_pq c x (renamed_derivative 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [hasse_coefficient, map_mul, map_pow, aeval_sum_elim_eq, zero_pow h1, mul_zero, zero_mul]
    have ht : ring_hom_from_pq c x (homogenized_polynomial_polynomial_unit_cancellation 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := eval_homogenized_identity 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => ring_hom_from_pq c x (hasse_coefficient 𝒜 j * renamed_derivative 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : ring_hom_from_pq c x (product_of_beta 𝒜) ≠ 0 := by
      rw [product_of_beta, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [eval_rename_composition_polynomial_unit_cancellation]; exact hβ f
    have hd : ring_hom_from_pq c x (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, composition_rename_compatibility]
      exact hD0
    simp only [dl_power_product_def, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht

end polynomial_unit_cancellation

theorem ax_existence_lifted_data_witt_vector_valuation_filtration_2 : infinite_place_bounds := fun _ _ _ _ _ _ _ 𝒜 M τ => ⟨polynomial_unit_cancellation.pair_def 𝒜 M τ, polynomial_unit_cancellation.weierstrass_preparation_trivial 𝒜 M τ⟩

end bounded_height_framework.V.implicit_function_data_main_multivariable_approximation
