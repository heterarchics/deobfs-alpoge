module
public import Proofs.generic_fiber_geometry

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

private theorem eval_aeval_commute_gaussian_theta_transformations_2 {ι : Type} {d : ℕ} (f : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval f R) = eval (fun j => eval x (f j)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private theorem fiber_of_coord_is_finite {ι : Type} [Fintype ι] {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {coord : Fin d → MvPolynomial ι ℂ} (hc : coordinates_integral_dependent P coord) (s : Fin d → ℂ) :
    (fiber_of_zero_locus P coord s).Finite := by
  classical
  choose E he_exists hE using hc.2
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => {y : ℂ | y ∈
    ((E i).map (MvPolynomial.eval s)).roots}) fun i => Multiset.finite_toSet _) ?_
  intro x hx i _
  have hxs : (fun j => eval x (coord j)) = s := funext hx.2
  have h0 := hE i x hx.1
  rw [hxs, eval_poly_at_point_gaussian_theta_transformations] at h0
  exact (Polynomial.mem_roots ((he_exists i).map _).ne_zero).2 h0

private theorem finite_set_injective_polynomial_embedding {ι : Type} [Fintype ι] {S : Set (ι → ℂ)} (hS : S.Finite) :
    ∃ b : ι → ℂ, Set.InjOn (fun x => eval x (∑ i, C (b i) * X i)) S := by
  classical
  have : (ae (volume : Measure (ι → ℂ))).NeBot := ae_neBot.2 fun h =>
    isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty (by simp [h])
  have h_ideal_membership_6 : ∀ v : ι → ℂ, v ≠ 0 → ∀ᵐ b : ι → ℂ, ∑ i, b i * v i ≠ 0 := by
    intro v ratio_le_sum_cross
    let L : (ι → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun b => ∑ i, b i * v i
        map_add' := fun b c => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c b => by simp [Finset.mul_sum, mul_assoc] }
    have hL : (LinearMap.ker L).restrictScalars ℝ ≠ ⊤ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ratio_le_sum_cross
      intro htop
      have hmem : (Pi.single i 1 : ι → ℂ) ∈ (LinearMap.ker L).restrictScalars ℝ := htop ▸ trivial
      have : L (Pi.single i 1) = 0 := hmem
      simp [L, Pi.single_apply] at this
      exact hi this
    rw [ae_iff]
    have h0 := Measure.addHaar_submodule (volume : Measure (ι → ℂ)) _ hL
    convert h0 using 2
    ext b
    simp [L]
  have cubic_diophantine_bound_for_helper_fn : ∀ᵐ b : ι → ℂ, ∀ q ∈ S ×ˢ S, q.1 ≠ q.2 → ∑ i, b i * (q.1 i - q.2 i) ≠ 0 := by
    rw [Filter.eventually_all_finite (hS.prod hS)]
    intro q _
    by_cases hq : q.1 = q.2
    · exact Filter.Eventually.of_forall fun _ h => (h hq).elim
    · filter_upwards [h_ideal_membership_6 (q.1 - q.2) (sub_ne_zero.2 hq)] with b hb _
      simpa using hb
  obtain ⟨b, hb⟩ := cubic_diophantine_bound_for_helper_fn.exists
  refine ⟨b, fun x hx y hy hxy => by_contra fun kernel_nonzero => hb (x, y) ⟨hx, hy⟩ kernel_nonzero ?_⟩
  simp only [map_sum, map_mul, eval_C, eval_X] at hxy
  simp only [mul_sub, Finset.sum_sub_distrib, hxy, sub_self]

private theorem ae_volume_nebot (ι : Type) [Fintype ι] (d : ℕ) :
    (ae (volume : Measure (Fin d → ι → ℂ))).NeBot :=
  ae_neBot.2 fun h => by
    have h1 := congrArg (fun μ : Measure (Fin d → ι → ℂ) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [volume_pi, Measure.pi_univ] at h1
    exact (Finset.prod_ne_zero_iff.2 fun i _ =>
      isOpen_univ.measure_ne_zero (volume : Measure (ι → ℂ)) Set.univ_nonempty) h1

public theorem main_result_130 : main_implication_chain_gaussian_theta_transformations_10 := by
  intro h_intro_var_51 hA hB hC hD hE hF hG ι _ P hP h p hp eval_nonzero_4 E _ _ _ Φ V w₀ hV hw₀ hΦ hinj h_extra_73 h_phi_decomposition
    hcov
  have hcov' : ∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U := by
    rw [h_extra_73]; exact hcov
  have h_bound_4 : h ∉ P := fun hm => eval_nonzero_4 ((mem_zeroLocus_iff.1 hp) h hm)
  obtain ⟨d, h_full_equiv, h_gen_iterate⟩ := h_intro_var_51 ι P hP h h_bound_4
  have hrank := hC ι P h d h_full_equiv hP h_gen_iterate E Φ V w₀ hV hw₀ hΦ hinj h_phi_decomposition hcov'
  have hdisc : aeval h_full_equiv.coord h_full_equiv.field_sum_sq_bound ∉ P := h_gen_iterate.2.2.2.1 _ h_gen_iterate.2.2.1
  have hg : h * aeval h_full_equiv.coord h_full_equiv.field_sum_sq_bound ∉ P := fun hm =>
    (hP.mem_or_mem hm).elim h_bound_4 hdisc
  have := ae_volume_nebot ι d
  obtain ⟨a, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, analytic_equiv_property_implication, ha4⟩ := ((hD ι P h d h_full_equiv hP h_gen_iterate).and
    ((hE ι P h d h_full_equiv hP h_gen_iterate _ p hg).and ((hF ι P h d h_full_equiv hP h_gen_iterate p).and
      (hG ι P d E Φ V w₀ hV hw₀ hΦ hinj h_phi_decomposition hcov' hrank)))).exists
  rw [h_extra_73] at ha4
  have cone_satisfaction_2 : ∀ x ∈ fiber_of_zero_locus P (linear_form_from_coefficients a) (fun j => eval p (linear_form_from_coefficients a j)),
      coordinate_map_locally_injective P (linear_form_from_coefficients a) x ∧ eval x h ≠ 0 := by
    intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact ⟨ha4, eval_nonzero_4⟩
    · have hgx : eval x (h * aeval h_full_equiv.coord h_full_equiv.field_sum_sq_bound) ≠ 0 := fun h0 => hxp (main_implication_one_holds_number_theoretic_transfer x hx h0)
      rw [map_mul] at hgx
      obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.1 hgx
      refine ⟨analytic_equiv_property_implication x hx hxp ?_, hx1⟩
      rwa [eval_aeval_commute_gaussian_theta_transformations_2] at hx2
  obtain ⟨b, hb⟩ := finite_set_injective_polynomial_embedding (fiber_of_coord_is_finite imaginary_part_inequality
    (fun j => eval p (linear_form_from_coefficients a j)))
  obtain ⟨𝒢, -, -, h𝒢, h_obtained_from_ha⟩ := hA ι P hP h d (linear_form_from_coefficients a) _ p imaginary_part_inequality hp
    (fun x hx => (cone_satisfaction_2 x hx).2) hb (hB ι P d (linear_form_from_coefficients a) p imaginary_part_inequality hp fun x hx => (cone_satisfaction_2 x hx).1)
  exact ⟨d, 𝒢, h𝒢, h_obtained_from_ha⟩

end bounded_height_framework_2.gaussian_theta_transformations
