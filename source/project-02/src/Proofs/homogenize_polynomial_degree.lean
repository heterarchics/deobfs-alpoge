import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace homogenization

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

def double_variable_polynomial_map {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i ∈ Finset.range (e + 1), X 0 ^ (e - i) * homogeneousComponent i g

theorem homogenize_to_degree_e_is_homogeneous {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    (double_variable_polynomial_map e g).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 1)) (e - i)).mul
    (homogeneousComponent_isHomogeneous i g)
  rwa [Nat.sub_add_cancel hi'] at this

theorem sum_homogeneous_components_eq_self_homogenization {n e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    ∑ i ∈ Finset.range (e + 1), homogeneousComponent i g = g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at *
    omega
  · intro i _ hi
    apply homogeneousComponent_eq_zero
    simp only [Finset.mem_range] at hi
    omega

theorem aeval_double_variable_splitting_identity {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (y : Fin (n + 1) → A)
    (hy : y 0 = 1) {e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    aeval y (double_variable_polynomial_map e g) = aeval y g := by
  conv_rhs => rw [← sum_homogeneous_components_eq_self_homogenization g he]
  simp [double_variable_polynomial_map, map_sum, hy]

theorem chart_hom_existence {K : Type} [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K)
    (h : MvPolynomial (Fin (X.M + 1)) ℂ) (hh : aeval X.x h ≠ 0) :
    ∃ y, is_special_point_height_valuation_transfer X y ∧ y 0 = 1 ∧ aeval y h ≠ 0 := by
  classical
  set P : Ideal (MvPolynomial (Fin (X.M + 1)) ℂ) := RingHom.ker (aeval (R := ℂ) X.x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : h ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact fun hm => hh (RingHom.mem_ker.mp hm)
  simp only [mem_vanishingIdeal_iff, not_forall] at hP
  obtain ⟨y, hy, hyh⟩ := hP
  have h0 : y 0 = 1 := by
    have hm : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin (X.M + 1)) ℂ) ∈ P := by
      rw [RingHom.mem_ker]
      simp [bounded_height_framework.V.extended_scheme_height_properties.auxiliary_polynomial_system_height_bound_transcendence.x_zero]
    have := hy _ hm
    simp only [map_sub, aeval_X, map_one] at this
    exact sub_eq_zero.mp this
  refine ⟨y, ⟨fun hz => ?_, fun G e _ hG => hy G (RingHom.mem_ker.mpr hG)⟩, h0, hyh⟩
  have := congrFun hz 0
  simp [h0] at this

end homogenization

theorem homogenization : homogeneous_vanishing_and_dense_evaluation := by
  intro K _ _ X
  classical
  refine ⟨fun G e _ cubic_diophantine_bound_for_helper_fn => ?_, fun T => ?_⟩
  · by_contra kernel_nonzero
    obtain ⟨y, hy, -, h_g_exists_2⟩ := bounded_height_framework.schanuel_main.homogenization.chart_hom_existence X G kernel_nonzero
    exact h_g_exists_2 (cubic_diophantine_bound_for_helper_fn y hy)
  · have rep : ∀ r : K, ∃ g h : MvPolynomial (Fin (X.M + 1)) ℂ,
        MvPolynomial.aeval X.x h ≠ 0 ∧
          r = MvPolynomial.aeval X.x g / MvPolynomial.aeval X.x h := by
      intro r
      obtain ⟨a, s, ha, hs, hs0, rfl⟩ := elements_are_fractions X 0 r
      have hx : (fun i => X.x i / X.x 0) = X.x := by
        funext i
        rw [X.x_zero, div_one]
      rw [bounded_height_framework.V.extended_scheme_height_properties.auxiliary_polynomial_system_height_bound_transcendence.local_deriv_bound, hx, Algebra.adjoin_range_eq_range_aeval] at ha hs
      obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).mp ha
      obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).mp hs
      exact ⟨g, h, hs0, rfl⟩
    choose g h hh hr using rep
    have H_product_rule : MvPolynomial.aeval X.x (∏ r ∈ T, h r) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ => hh r
    obtain ⟨y, hy, hy0, hyh⟩ := bounded_height_framework.schanuel_main.homogenization.chart_hom_existence X _ H_product_rule
    rw [map_prod] at hyh
    refine ⟨y, hy, fun r two_r_t_eq_rho => ?_⟩
    have hyr : MvPolynomial.aeval y (h r) ≠ 0 := Finset.prod_ne_zero_iff.mp hyh r two_r_t_eq_rho
    set e := max (g r).totalDegree (h r).totalDegree
    have hg : (g r).totalDegree ≤ e := le_max_left _ _
    have hh' : (h r).totalDegree ≤ e := le_max_right _ _
    refine ⟨_, bounded_height_framework.schanuel_main.homogenization.double_variable_polynomial_map e (g r),
      bounded_height_framework.schanuel_main.homogenization.double_variable_polynomial_map e (h r), e,
      bounded_height_framework.schanuel_main.homogenization.homogenize_to_degree_e_is_homogeneous e _,
      bounded_height_framework.schanuel_main.homogenization.homogenize_to_degree_e_is_homogeneous e _, ?_, ?_, rfl⟩
    · rwa [bounded_height_framework.schanuel_main.homogenization.aeval_double_variable_splitting_identity y hy0 _ hh']
    · rw [bounded_height_framework.schanuel_main.homogenization.aeval_double_variable_splitting_identity X.x X.x_zero _ hg,
        bounded_height_framework.schanuel_main.homogenization.aeval_double_variable_splitting_identity X.x X.x_zero _ hh']
      exact hr r

end bounded_height_framework.schanuel_main
