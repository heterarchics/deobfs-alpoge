module
public import Proofs.witt_vector_word_props
public import Proofs.torus_zeta_congruence
public import Proofs.integral_tor_communication
public import Proofs.equiv_group_action_support
public import Proofs.asymptotic_relation_properties
public import Proofs.witt_teichmuller_lift
public import Proofs.level_set_submodule
public import Proofs.witt_conjugation_wedge
public import Proofs.gaussian_weighted_products
public import Proofs.finsupp_char_coeff
public import Proofs.step_function_symmetry

@[expose] public section

open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds spectral_character_approximation.witt_vector_p_adic_framework
namespace witt_ideal_teichmuller_lift

section Witt
variable {A : Type} [CommRing A]

private def alg_hom_lift (A : Type) [CommRing A] : integer_monoid_algebra A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem alg_hom_lift_of (t : A) : alg_hom_lift A (single_element t) = t := by simp [alg_hom_lift, single_element]

private theorem add_hom_ext_of {B : Type} [AddCommGroup B] (f g : integer_monoid_algebra A →+ B) (h : ∀ t, f (single_element t) = g (single_element t))
    (χ : integer_monoid_algebra A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def ideal_quotient_comp (A : Type) [CommRing A] : A →+ integer_monoid_algebra A ⧸ witt_ideal A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (single_element t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact teichmuller_in_witt_vectors s t

private theorem lift_eq_zero_mem_ideal {χ : integer_monoid_algebra A} (h : alg_hom_lift A χ = 0) : χ ∈ witt_ideal A := by
  have key : Ideal.Quotient.mk (witt_ideal A) χ = ideal_quotient_comp A (alg_hom_lift A χ) :=
    add_hom_ext_of (Ideal.Quotient.mk (witt_ideal A) : integer_monoid_algebra A →+ integer_monoid_algebra A ⧸ witt_ideal A)
      ((ideal_quotient_comp A).comp (alg_hom_lift A : integer_monoid_algebra A →+ A)) (fun t => by
        change Ideal.Quotient.mk (witt_ideal A) (single_element t) = ideal_quotient_comp A (alg_hom_lift A (single_element t))
        rw [alg_hom_lift_of]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem p_mem_ideal : (p : integer_monoid_algebra A) ∈ witt_ideal A :=
  lift_eq_zero_mem_ideal (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_sq_le_ideal_mul_span_p : witt_ideal A ≤ witt_ideal A * witt_ideal A ⊔ Ideal.span {(p : integer_monoid_algebra A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (single_element a) (single_element b)
  obtain ⟨v, boolean_component_weight⟩ := exists_add_pow_prime_eq hp (additivity_defect a b) (single_element (a + b))
  have hsum : additivity_defect a b + single_element (a + b) = single_element a + single_element b := by rw [additivity_defect, sub_add_cancel]
  have key : additivity_defect (frobenius A p a) (frobenius A p b) =
      additivity_defect a b ^ p + p * (additivity_defect a b * single_element (a + b) * v - single_element a * single_element b * u) := by
    rw [additivity_defect, ← map_add]
    simp only [frobenius_def, teichmuller_map_pow]
    rw [hsum] at boolean_component_weight
    linear_combination boolean_component_weight - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (teichmuller_in_witt_vectors a b) p)

private theorem ideal_le_self_pow_sup_span (n : ℕ) : witt_ideal A ≤ witt_ideal A ^ n ⊔ Ideal.span {(p : integer_monoid_algebra A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_sq_le_ideal_mul_span_p p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem vershkin_coeff_zero (χ : integer_monoid_algebra A) : (average_gap p A χ).coeff 0 = alg_hom_lift A χ :=
  add_hom_ext_of ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (average_gap p A : integer_monoid_algebra A →+ WittVector p A)) (alg_hom_lift A : integer_monoid_algebra A →+ A) (fun t => by
      change (average_gap p A (single_element t)).coeff 0 = alg_hom_lift A (single_element t)
      rw [teichmuller_frobenius_identity_module_map_teichmuller, alg_hom_lift_of, WittVector.teichmuller_coeff_zero]) χ

private theorem vershkin_pow_divides {n : ℕ} {χ : integer_monoid_algebra A} (h : χ ∈ witt_ideal A ^ n) :
    (p : WittVector p A) ^ n ∣ average_gap p A χ := by
  have h₁ : (witt_ideal A).map (average_gap p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, vershkin_coeff_zero]
    simp [additivity_defect, alg_hom_lift_of]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem vershkin_divides_pow {n : ℕ} {χ : integer_monoid_algebra A} (h : (p : WittVector p A) ^ n ∣ average_gap p A χ) :
    χ ∈ witt_ideal A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ witt_ideal A := by
      refine lift_eq_zero_mem_ideal ?_
      rw [← vershkin_coeff_zero p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_self_pow_sup_span p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (vershkin_pow_divides p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : average_gap p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (p_mem_ideal p)

end Witt

end witt_ideal_teichmuller_lift
end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
