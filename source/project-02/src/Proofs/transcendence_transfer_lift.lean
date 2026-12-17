import Proofs.hypothesis_implication_chain_2
import Proofs.exponential_growth_bound
import Proofs.ex_iterate_growth_bounds
import Proofs.bounded_coefficient_sum
import Proofs.aeval_surjectivity_transfer
import Proofs.coprime_valuation_curve_bounds
import Proofs.hahn_series_base_change_3

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle integral_covering_and_lifting.hahn_series_coefficient_bounds
open HahnSeries (single)

variable {g : ℕ}

section Maps

variable {A A' : Type} [CommRing A] [CommRing A']

private theorem map_commutes_with_evaluation (C : step_function_structure_matrix_step_filtration_foundations A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).snd_via_image (ρ ∘ b) = (C.snd_via_image b).map ρ := by
  ext n
  simp [step_function_structure_matrix_step_filtration_foundations.snd_via_image, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem automorphism_commutes_with_map_hahn_series_coefficient_bounds (height_with_iff : main_structure_prop) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : leading_term_at_k a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : graded_automorphism 1 Φ)
    (phi_x_none_eq : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : graded_automorphism 1 Ψ)
    (h_psi_y : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', diagonalize_cover_result, hcomm⟩ := (((height_with_iff.jacobian_groupoid_props A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at diagonalize_cover_result
  have h_nat_degree_bound_3 : leading_term_at_k a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, phi_x_none_eq, BaseChange.hahn_series_map_single, map_one]
  have := (height_with_iff.root A' a (y.map ρ) ha hu' h_nat_degree_bound_3).unique ⟨hΨ, h_psi_y⟩ ⟨diagonalize_cover_result, h1⟩
  intro z
  rw [this, hcomm]

private theorem two_g_is_unit_hahn_series_coefficient_bounds (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem aeval_rename_commutes_with_ring_hom {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

end Maps

private theorem tower_bound_pair (g : ℕ) :
    small g ^ (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) ≤ 2 ^ tower_exponential_bound_integral_covering_and_lifting g ∧
      (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) * (small g + 1) ≤ tower_exponential_bound_integral_covering_and_lifting g := by
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set A := ex s with hA
  have sq : ∀ n : ℕ, (n + 2) ^ 2 ≤ ex n := fun n => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB : s * (s + 1) + 1 ≤ A := by
    have := sq s
    nlinarith
  have aeval_homogeneous_scaling_span_integrality_transcendence : small g ≤ A := by
    refine (ex_growth_and_finite_set_bounds.small_le_ex_iterated_three g).trans ?_
    have : ex^[3] g ≤ ex^[20 * (5 * g + 2) + 9] g := ex_growth_and_finite_set_bounds.iterate_ex_monotone_ex_growth_and_finite_set_bounds (by omega) g
    rwa [show 20 * (5 * g + 2) + 9 = 1 + (20 * (5 * g + 2) + 8) by omega, Function.iterate_add_apply] at this
  have exp_cancel : ex A < tower_exponential_bound_integral_covering_and_lifting g := by
    have e : ex A = ex^[20 * (5 * g + 2) + 10] g := by
      rw [hA, hs, show 20 * (5 * g + 2) + 10 = 20 * (5 * g + 2) + 8 + 1 + 1 by omega,
        Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8 + 1) g, Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8) g]
    rw [e]
    exact ex_iterate_growth_bounds.iterate_ex_bounded_by_target_ex_iterate_growth_bounds (by omega)
  constructor
  · calc small g ^ (s * (s + 1) + 1) ≤ A ^ A :=
          (Nat.pow_le_pow_left aeval_homogeneous_scaling_span_integrality_transcendence _).trans (Nat.pow_le_pow_right (by have := sq s; nlinarith) hB)
      _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ex A := rfl
      _ ≤ tower_exponential_bound_integral_covering_and_lifting g := exp_cancel.le
      _ ≤ 2 ^ tower_exponential_bound_integral_covering_and_lifting g := Nat.lt_two_pow_self.le
  · calc (s * (s + 1) + 1) * (small g + 1) ≤ A * (A + 1) := Nat.mul_le_mul hB (by omega)
      _ ≤ (A + 2) ^ 2 := by nlinarith
      _ ≤ ex A := sq A
      _ ≤ tower_exponential_bound_integral_covering_and_lifting g := exp_cancel.le

theorem transcendence_transfer_theorem : lift_preserves_property_d_prop := by
  intro main_hypothesis_bundle_assembled g N S co hg hS co_intertwining hrange
  obtain ⟨U, _, t, orbit_closure_and_subspace_codimension, ht, h_unit_cofactor, h_poly_bound, hsurj, huniv, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := main_hypothesis_bundle_assembled.def_X g N S co hg hS hrange
  have height_with_iff := main_hypothesis_bundle_assembled.cells.height_with_iff
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let box_bound_combined := orbit_closure_and_subspace_codimension.map ιB
  have hCB : box_bound_combined.good_hypotheses := BaseChange.map_preserves_surjectivity ιB h_unit_cofactor
  have h_teichmuller_zero : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have h_finite_support : leading_term_at_k (2 * g) (box_bound_combined.snd_via_image (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    valuation_bounds_and_coprime_identities.valuation_bound_of_C_eval hCB le_rfl _
  obtain ⟨root_existence, ⟨h_hom_nonzero, h_root_result⟩, -⟩ := height_with_iff.root _ (2 * g) (box_bound_combined.snd_via_image X) (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg h_teichmuller_zero) h_finite_support
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (orbit_closure_and_subspace_codimension.pad_with_one co p)) (Sum.elim X fun _ => ιB t)
  have surjective_aeval : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine aeval_surjectivity.surjective_aeval_reindex γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (aeval_surjectivity.surjective_aeval_extend_vars (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  obtain ⟨w_measure, error_nonzero, bdd_above_cond, norm_result⟩ := main_hypothesis_bundle_assembled.norm.1 _ _ γ₀ surjective_aeval
  have bounded_integral_power_and_root := (ex_growth_and_finite_set_bounds.main_growth_seminorm_bound main_hypothesis_bundle_assembled.build_step_result main_hypothesis_bundle_assembled.root orbit_closure_and_subspace_codimension hg h_unit_cofactor t ht co homogeneous_poly_eval_bound_galois_valuation_analytic_structure ιB X w_measure root_existence error_nonzero
    (bdd_above_cond (Sum.inr (Sum.inr 0))) (fun p => bdd_above_cond (Sum.inl p)) (fun h => bdd_above_cond (Sum.inr (Sum.inl h))) h_hom_nonzero h_root_result S).1
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set B := s * (s + 1) + 1 with b_def
  have hP : ∀ l j : ℕ, ∃ P : MvPolynomial (Fin N ⊕ Fin (2 * g) ⊕ Fin 1) ℤ, bounded_height_number_field_structure B P ∧
      (l ≤ 4 * g + 1 → aeval γ₀ P = (root_existence (box_bound_combined.f l)).coeff (-(j : ℤ))) := by
    intro l j
    by_cases hl : l ≤ 4 * g + 1
    · have hB := bounded_integral_power_and_root l hl
      by_cases hj : j ≤ s
      · obtain ⟨P, hPb, hPe⟩ := norm_result ((root_existence (box_bound_combined.f l)).coeff (-(j : ℤ))) (s * (s + 1)) (by
          have h2 := hB.2 (s - j)
          rw [show ((s - j : ℕ) : ℤ) - s = -(j : ℤ) by omega] at h2
          exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
        exact ⟨P, hPb, fun _ => hPe⟩
      · refine ⟨0, bounded_coefficient_sum.zero_polynomial_satisfies_property _, fun _ => ?_⟩
        rw [map_zero, hB.1 _ (by omega)]
    · exact ⟨0, bounded_coefficient_sum.zero_polynomial_satisfies_property _, fun h => absurd h hl⟩
  choose P hPb hPe using hP
  let e : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Option (Fin N ⊕ Fin (2 * g)) :=
    Sum.elim (fun p => some (Sum.inl p)) (Sum.elim (fun h => some (Sum.inr h)) fun _ => none)
  have he : Function.Injective e := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e] at hh ⊢
    · exact hh
    · exact hh
    · exact Subsingleton.elim i i'
  choose T h_t_upper hT using fun l j =>
    main_hypothesis_bundle_assembled.norm.2 (Fin N ⊕ Fin (2 * g)) (small g) B (rename e (P l j)) (bounded_coefficient_sum.height_rename_injective_number_field_approximation_and_witt_vectors he (hPb l j))
  obtain ⟨house_pow_le_pow_house, hsize⟩ := tower_bound_pair g
  refine ⟨B, T, house_pow_le_pow_house, fun l j => bounded_coefficient_sum.poly_degree_monotone_algebraic_independence_bounding hsize (h_t_upper l j), ?_⟩
  intro L R _ _ _ ρ C b Φ hC hΦ phi_x_none_eq l hl j
  obtain ⟨h_proportionality, -, hc_le_n, strong_kernel_prop⟩ := hC
  have aeval_homogeneous_scaling_span_integrality_transcendence : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨ρ₀, rfl⟩ := huniv L C aeval_homogeneous_scaling_span_integrality_transcendence h_proportionality hc_le_n strong_kernel_prop
  let κ : MvPolynomial (Fin (2 * g)) U →+* R := eval₂Hom (ρ.comp ρ₀) b
  have kappa_comp_x_eq : κ ∘ X = b := funext fun h => eval₂Hom_X' _ _ h
  have eval2_hom_comp : ∀ x, κ (ιB x) = ρ (ρ₀ x) := fun x => eval₂Hom_C _ _ x
  have h_rewrite_3 : box_bound_combined.map κ = (orbit_closure_and_subspace_codimension.map ρ₀).map ρ := by
    show step_function_structure_matrix_step_filtration_foundations.mk _ _ = step_function_structure_matrix_step_filtration_foundations.mk _ _
    congr 1
    funext i
    ext n
    simp [box_bound_combined, step_function_structure_matrix_step_filtration_foundations.map, HahnSeries.map_coeff, eval2_hom_comp]
  have bilinear_form_neg_left : (box_bound_combined.snd_via_image X).map κ = ((orbit_closure_and_subspace_codimension.map ρ₀).map ρ).snd_via_image b := by
    rw [← map_commutes_with_evaluation box_bound_combined κ X, kappa_comp_x_eq, h_rewrite_3]
  have hcomm := automorphism_commutes_with_map_hahn_series_coefficient_bounds height_with_iff κ (by omega) (two_g_is_unit_hahn_series_coefficient_bounds hg h_teichmuller_zero) h_finite_support h_hom_nonzero h_root_result hΦ (by rw [bilinear_form_neg_left]; exact phi_x_none_eq)
  have hf : ((orbit_closure_and_subspace_codimension.map ρ₀).map ρ).f l = (box_bound_combined.f l).map κ := by rw [← h_rewrite_3]; rfl
  have log_bound_7 : (small g : R) * ρ (ρ₀ t) = 1 := by
    rw [← map_natCast ρ, ← map_natCast ρ₀, ← map_mul, ← map_mul, ht, map_one, map_one]
  rw [hT l j R _ _ log_bound_7, hf, hcomm, HahnSeries.map_coeff, ← hPe l j hl]
  congr 1
  refine aeval_rename_commutes_with_ring_hom γ₀ e _ κ ?_ (P l j)
  rintro (p | h | i)
  · exact eval2_hom_comp _
  · exact eval₂Hom_X' _ _ h
  · exact eval2_hom_comp _

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.zeta_function_structure
