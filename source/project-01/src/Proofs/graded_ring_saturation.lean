import Proofs.ideal_saturation_main_2

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ideal_saturation_main_theorems

namespace graded_ring_homogeneous_components
variable {N : ℕ} {L : Type} [Field L]
theorem comp {a : exponential_map_posdef N L} {i : ℕ} (ha : a.IsHomogeneous i) (j : ℕ) (b : exponential_map_posdef N L) : homogeneousComponent (i + j) (a * b) = a * homogeneousComponent j b := by
  rw [← sum_homogeneousComponent b, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [homogeneousComponent_of_mem (ha.mul (homogeneousComponent_isHomogeneous m b)), homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous m b)]
  simp
theorem nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz {J : Ideal (exponential_map_posdef N L)} (h : ∀ i, ∃ e : ℕ, X i ^ e ∈ J) {l : exponential_map_posdef N L} (hl : l.IsHomogeneous 1) : ∃ n : ℕ, l ^ n ∈ J := by
  have : ∑ i, X i * pderiv i l ∈ J.radical := sum_mem fun i _ => Ideal.mul_mem_right _ _ (h i)
  rwa [hl.sum_X_mul_pderiv, one_smul] at this
end graded_ring_homogeneous_components

theorem linear_form_saturation_implies_uniform_ideal_saturation_main_theorems_2 : linear_form_saturation_implies_uniform_ideal_saturation_main_theorems_3 := by
  intro N e₀ L _ I l l' hl hl' hI H
  have s : ∀ k ≥ e₀, ∀ f : exponential_map_posdef N L, f.IsHomogeneous k → truncation_cone_approximation I f → f ∈ I := fun k hk f hf hs => by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, l ^ n * f ∈ I := graded_ring_homogeneous_components.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz (J := Submodule.comap (LinearMap.toSpanSingleton _ _ f) I) hs hl
    induction n with
    | zero => simpa using hn
    | succ n ih => exact ih ((H _ (by omega) _ ((hl.pow n).mul hf)).1 (by rwa [← mul_assoc, ← pow_succ']))
  refine fun k hk => ⟨s k hk, fun e g hg hc => ?_⟩
  have quadratic_form_value_digit_decomposition_quadratic_forms : ∀ i, (X i ^ e : exponential_map_posdef N L).IsHomogeneous e := fun i => isHomogeneous_X_pow i e
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : Ideal (exponential_map_posdef N L), ∀ h, h ∈ J ↔ ∃ a, ∀ i, h * g i - X i ^ e * a ∈ I :=
    ⟨⟨⟨⟨{h | ∃ a, ∀ i, h * g i - X i ^ e * a ∈ I}, fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun i => by convert I.add_mem (p i) (q i) using 1; ring⟩⟩, 0, fun i => by simp⟩,
      fun c h ⟨a, p⟩ => ⟨c * a, fun i => by convert I.mul_mem_left c (p i) using 1; rw [smul_eq_mul]; ring⟩⟩, fun _ => Iff.rfl⟩
  have hom : ∀ t (h : exponential_map_posdef N L), h.IsHomogeneous t → h ∈ J → ∃ a : exponential_map_posdef N L, a.IsHomogeneous (t + k) ∧ ∀ i, h * g i - X i ^ e * a ∈ I := fun t h hh m => by
    obtain ⟨a, p⟩ := (left_kernel_of_one_minus_eps h).1 m
    refine ⟨_, homogeneousComponent_isHomogeneous (t + k) a, fun i => ?_⟩
    have := hI _ (p i) (e + (t + k))
    rwa [map_sub, graded_ring_homogeneous_components.comp (quadratic_form_value_digit_decomposition_quadratic_forms i), homogeneousComponent_of_mem (hh.mul (hg i)), if_pos (add_left_comm _ _ _)] at this
  have step : ∀ t (h : exponential_map_posdef N L), h.IsHomogeneous t → l * h ∈ J → l' * h ∈ J → h ∈ J := fun t h hh m m' => by
    obtain ⟨a, ha, p⟩ := hom _ _ (hl.mul hh) m
    obtain ⟨b, hb, q⟩ := hom _ _ (hl'.mul hh) m'
    have r := s _ (by omega) _ ((hl'.mul ha).sub (hl.mul hb)) fun i => ⟨e, by
      convert I.sub_mem (I.mul_mem_left l (q i)) (I.mul_mem_left l' (p i)) using 1; ring⟩
    obtain ⟨u, hu, v, ratio_le_sum_cross, w⟩ := Submodule.mem_sup.1 ((H _ (by omega) a ha).2 (by
      rw [← sub_add_cancel (l' * a) (l * b)]
      exact Submodule.add_mem_sup r (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ratio_le_sum_cross
    have z := hI u hu (1 + (t + k))
    rw [eq_sub_of_add_eq w, map_sub, graded_ring_homogeneous_components.comp hl, homogeneousComponent_of_mem ha, if_pos (add_assoc _ _ _).symm] at z
    refine (left_kernel_of_one_minus_eps h).2 ⟨homogeneousComponent (t + k) c, fun i => (H (t + (e + k)) (by omega) _ ((hh.mul (hg i)).sub
      (add_left_comm e t k ▸ (quadratic_form_value_digit_decomposition_quadratic_forms i).mul (homogeneousComponent_isHomogeneous (t + k) c)))).1 ?_⟩
    convert I.add_mem (p i) (I.mul_mem_left (X i ^ e) z) using 1
    ring
  have h_mem_27 : ∀ i, ∃ e : ℕ, X i ^ e ∈ J := fun i => ⟨e, (left_kernel_of_one_minus_eps _).2 ⟨g i, fun j => s _ (by omega) _ (((quadratic_form_value_digit_decomposition_quadratic_forms i).mul (hg j)).sub ((quadratic_form_value_digit_decomposition_quadratic_forms j).mul (hg i))) (hc j i)⟩⟩
  obtain ⟨n, hn⟩ := graded_ring_homogeneous_components.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz h_mem_27 hl
  obtain ⟨n', hn'⟩ := graded_ring_homogeneous_components.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz h_mem_27 hl'
  have all : ∀ r p q, p + q + r = n + n' → l ^ p * l' ^ q ∈ J := fun r => by
    induction r with
    | zero =>
      intro p q h
      rcases le_or_gt n p with a | a
      · exact J.mul_mem_right _ (J.pow_mem_of_pow_mem hn a)
      · exact J.mul_mem_left _ (J.pow_mem_of_pow_mem hn' (by omega))
    | succ r ih =>
      intro p q h
      exact step _ _ ((hl.pow p).mul (hl'.pow q)) (by convert ih (p + 1) q (by omega) using 1; ring) (by convert ih p (q + 1) (by omega) using 1; ring)
  obtain ⟨f, hf, p⟩ := hom 0 1 (isHomogeneous_one _ _) (by simpa using all (n + n') 0 0 (by omega))
  exact ⟨f, zero_add k ▸ hf, fun i _ => ⟨0, by simpa using p i⟩⟩

end ideal_saturation_main_theorems
