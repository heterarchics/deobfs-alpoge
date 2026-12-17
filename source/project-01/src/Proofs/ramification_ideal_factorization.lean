module
public import Proofs.different_ramification_bound

public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField

private lemma ideal_factorization_at_exact_power {A : Type*} [CommRing A] [IsDedekindDomain A]
    {w : Ideal A} {j : ℕ} {a : A} (ha : a ∈ w ^ j) (ha' : a ∉ w ^ (j + 1)) :
    ∃ J : Ideal A, ¬ J ≤ w ∧ Ideal.span {a} = w ^ j * J := by
  have hdvd : w ^ j ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hdvd
  refine ⟨J, fun j_eq_formula => ha' ?_, left_kernel_of_one_minus_eps⟩
  have hle : Ideal.span {a} ≤ w ^ (j + 1) := by
    rw [left_kernel_of_one_minus_eps, pow_succ]
    exact Ideal.mul_mono_right j_eq_formula
  exact (Ideal.span_singleton_le_iff_mem _).mp hle

theorem ramification_factorization_existence_gaussian_theta_transformations_3 : ramification_factorization_existence_gaussian_theta_transformations_2 := by
  intro F L _ _ _ _ _ P _ hP j m hm hm'
  set w := P.under (𝓞 F)
  have hw0 : w ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have hw1 : w ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  obtain ⟨a, ha, ha'⟩ :=
    SetLike.exists_of_lt (Ideal.pow_right_strictAnti w hw0 hw1 (Nat.lt_succ_self j))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha' (Ideal.zero_mem _)
  obtain ⟨J, j_eq_formula, left_kernel_of_one_minus_eps⟩ := ideal_factorization_at_exact_power ha ha'
  obtain ⟨I₀, hI₀⟩ := hm
  have h_not_le_p : ¬ I₀ ≤ P := by
    intro h
    apply hm'
    rw [hI₀, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
  have hJP : ¬ J.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P := by
    intro h
    exact j_eq_formula (Ideal.map_le_iff_le_comap.mp h)
  refine ⟨a, ha0, ha, I₀ * J.map (algebraMap (𝓞 F) (𝓞 L)), ?_, ?_⟩
  · intro h
    rcases (Ideal.IsPrime.mul_le inferInstance).mp h with h | h
    · exact h_not_le_p h
    · exact hJP h
  · have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) left_kernel_of_one_minus_eps
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, hI₀, mul_assoc] at this
    exact this

end bounded_height_framework_2.gaussian_theta_transformations
