import Proofs.weighted_valuation_polynomial
import Auxiliary.witt_vector_teichmuller
import Proofs.filtered_witt_vector_poly

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial valuation_weight_filtration

theorem witt_vector_map_commutes_with_construction (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (number_field_height_closure.witt_vector_from_head_and_tail p x₀ y) = number_field_height_closure.witt_vector_from_head_and_tail p (g x₀)
        (fun j => g (y j)) := by
  ext (_ | j)
  · simp [number_field_height_closure.witt_vector_from_head_and_tail]
  · simp only [WittVector.map_coeff, number_field_height_closure.witt_vector_from_head_and_tail, WittVector.coeff_mk]
    split_ifs <;> simp

variable (p : ℕ) [Fact p.Prime]

private def witt_vector_row_product {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ)
    (i₀ i : Fin s) : WittVector p A :=
  number_field_height_closure.witt_vector_from_head_and_tail p 1 (fun j => y (i₀, j)) ^ n *
    (if i = i₀ then 1 else number_field_height_closure.witt_vector_from_head_and_tail p 1 fun j => y (i, j))

private theorem witt_vector_map_commutes_with_coeff {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (witt_vector_row_product p y n i₀ i) = witt_vector_row_product p (fun v => g (y v)) n i₀ i := by
  unfold witt_vector_row_product
  split_ifs <;> simp [witt_vector_map_commutes_with_construction]

private def ghost_component_polynomial (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s)
    (v : Fin s × Fin m) : number_field_height_closure.mv_polynomial_indexed R s m :=
  (witt_vector_row_product p (X : Fin s × Fin m → number_field_height_closure.mv_polynomial_indexed R s m) (e v.1 % (p : ℤ) ^ m).toNat
      i₀ v.1).coeff (v.2 + 1)

private theorem ghost_component_eq_aeval (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ)
    (i₀ : Fin s) :
    number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ = aeval (ghost_component_polynomial p R m e i₀) :=
  rfl

omit [Fact p.Prime] in
private theorem frobenius_coefficient_property {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    coeff_in_filter_shifted (valuation_from_weight (R := R) (number_field_height_closure.secondary_exponent p (s := s) (m := m))) 0 m
      (number_field_height_closure.witt_vector_from_head_and_tail p (A := number_field_height_closure.mv_polynomial_indexed R s m) 1
        fun j => X (i, j)) := by
  rintro (_ | j) _
  · simpa [number_field_height_closure.witt_vector_from_head_and_tail] using
      (valuation_from_weight (R := R) (number_field_height_closure.secondary_exponent p (s := s) (m := m))).one
  · simp only [number_field_height_closure.witt_vector_from_head_and_tail, WittVector.coeff_mk]
    split_ifs with h
    · refine valuation_monotone_multivariate_polynomial_homogeneous _ (le_of_eq ?_)
        (variable_in_weight_bound (R := R) (number_field_height_closure.secondary_exponent p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [number_field_height_closure.secondary_exponent]
      push_cast
      ring
    · exact zero_mem _

private theorem coeff_in_ideal_membership {R : Type} [CommRing R] {s m : ℕ}
    [CharP (number_field_height_closure.mv_polynomial_indexed R s m) p] (n : ℕ) (i₀ : Fin s) (v : Fin s × Fin m) :
    (witt_vector_row_product p (X : Fin s × Fin m → number_field_height_closure.mv_polynomial_indexed R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      weighted_degree_subgroup (number_field_height_closure.secondary_exponent p) (number_field_height_closure.secondary_exponent p v : ℤ) := by
  have hm := valuation_monotone_multivariate_polynomial_homogeneous (R := R) (number_field_height_closure.secondary_exponent p (s := s) (m := m))
  have h1 : coeff_in_filter_shifted (valuation_from_weight (R := R) (number_field_height_closure.secondary_exponent p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else number_field_height_closure.witt_vector_from_head_and_tail p (A := number_field_height_closure.mv_polynomial_indexed R s m) 1
          fun j => X (v.1, j)) := by
    split_ifs
    · exact coeff_in_filter_scaled.toR hm coeff_in_filter_scaled.one_2
    · exact frobenius_coefficient_property p v.1
  have h : coeff_in_filter_shifted (valuation_from_weight (R := R) (number_field_height_closure.secondary_exponent p (s := s) (m := m))) 0 m
      (witt_vector_row_product p (X : Fin s × Fin m → number_field_height_closure.mv_polynomial_indexed R s m) n i₀ v.1) := by
    rw [witt_vector_row_product]
    simpa only [add_zero] using coeff_in_filter_shifted.mul hm (coeff_in_filter_shifted.pow hm (frobenius_coefficient_property p i₀) n) h1
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [number_field_height_closure.secondary_exponent]
  push_cast
  ring

theorem ghost_component_triple_property (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : number_field_height_closure.mv_polynomial_indexed R s m) :
    (∀ N, mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) N Q →
        mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) N (number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ Q)) ∧
      (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) →
        ∀ b, (number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ Q).coeff b ∈ V) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A),
        eval₂ f v' (number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ Q) =
          eval₂ f (fun v => ((number_field_height_closure.witt_vector_from_head_and_tail p 1 (fun j => v' (i₀, j)) ^
              (e v.1 % (p : ℤ) ^ m).toNat *
            (if v.1 = i₀ then 1 else number_field_height_closure.witt_vector_from_head_and_tail p 1
                fun j => v' (v.1, j)) : WittVector p A)).coeff
              ((v.2 : ℕ) + 1)) Q := by
  classical
  refine ⟨fun N hQ => ?_, fun V hQ b => ?_, fun A _ f v' => ?_⟩
  · rcases subsingleton_or_nontrivial R with hR | hR
    · intro b hb
      exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
    have : CharP (number_field_height_closure.mv_polynomial_indexed R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (number_field_height_closure.mv_polynomial_indexed R s m)).injective p
    rw [← nat_weight_membership_equiv] at hQ ⊢
    rw [ghost_component_eq_aeval]
    exact aeval_preserves_weight_bound_multivariate_polynomial_homogeneous _ _ _ (fun v => coeff_in_ideal_membership p _ i₀ v) hQ
  · have hφ (v : Fin s × Fin m) :
        ghost_component_polynomial p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
      ⟨ghost_component_polynomial p K m e i₀ v, by
        rw [ghost_component_polynomial, ghost_component_polynomial, ← WittVector.map_coeff, witt_vector_map_commutes_with_coeff]
        simp [map_X]⟩
    rw [ghost_component_eq_aeval, Q.as_sum, map_sum, coeff_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
    obtain ⟨P, hP⟩ := prod_mem (fun v _ => pow_mem (hφ v) _ :
      ∀ v ∈ c.support, ghost_component_polynomial p R m e i₀ v ^ c v ∈ _)
    rw [Finsupp.prod, ← hP, coeff_map, mul_comm, ← Algebra.smul_def]
    exact V.smul_mem _ (hQ c)
  · have hk : (eval₂Hom f v').comp (algebraMap R (number_field_height_closure.mv_polynomial_indexed R s m)) = f :=
      RingHom.ext fun r => by simp
    change eval₂Hom f v' (number_field_height_closure.frobenius_lift_algebra_endomorphism p R m e i₀ Q) = _
    rw [ghost_component_eq_aeval, aeval_def, eval₂_comp_left, hk]
    congr 1
    funext v
    rw [Function.comp_apply, ghost_component_polynomial, ← WittVector.map_coeff, witt_vector_map_commutes_with_coeff]
    simp [witt_vector_row_product]

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
