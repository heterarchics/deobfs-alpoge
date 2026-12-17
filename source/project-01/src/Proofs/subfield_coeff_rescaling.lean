import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

open MvPolynomial

namespace approximation_growth_bounds.proper_valuation_subring
open matrix_quadratic_form_bounds.F

lemma coeff_mul_in_subfield {κ : Type} {K : Subfield ℂ} {P Q : MvPolynomial κ ℂ}
    (hP : ∀ m, P.coeff m ∈ K) (hQ : ∀ m, Q.coeff m ∈ K) (m : κ →₀ ℕ) : (P * Q).coeff m ∈ K := by
  classical
  rw [coeff_mul]
  exact sum_mem fun _ _ => mul_mem (hP _) (hQ _)

lemma coeff_prod_in_subfield {κ ι : Type} {K : Subfield ℂ} (s : Finset ι)
    (f : ι → MvPolynomial κ ℂ) (hf : ∀ i ∈ s, ∀ m, (f i).coeff m ∈ K) (m : κ →₀ ℕ) :
    (∏ i ∈ s, f i).coeff m ∈ K := by
  classical
  exact Finset.prod_induction f (fun P => ∀ m, P.coeff m ∈ K)
    (fun _ _ ha hb => coeff_mul_in_subfield ha hb)
    (fun n => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]) hf m

lemma var_coeff_in_subfield {κ : Type} (K : Subfield ℂ) (i : κ) (m : κ →₀ ℕ) :
    (X i : MvPolynomial κ ℂ).coeff m ∈ K := by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [one_mem _, zero_mem _]

lemma eval_homogeneous_scaling_matrix_quadratic_forms_3 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (a : ℂ) (y : κ → ℂ) :
    eval (fun i => a * y i) P = a ^ k * eval y P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : ∑ i ∈ d.support, d i = k := by
    rw [← hP (Finsupp.mem_support_iff.mp hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hdk]
  ring

lemma eval_vanishing_invariant_under_shift {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A}
    {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (hc₀ : θ τ c₀ ≠ 0) :
    eval (ratio_in_field θ c₀ τ) P = 0 ↔ eval (θ τ) P = 0 := by
  have h : ratio_in_field θ c₀ τ = fun c => (θ τ c₀)⁻¹ * θ τ c := by
    funext c
    simp [ratio_in_field, div_eq_inv_mul]
  rw [h, eval_homogeneous_scaling_matrix_quadratic_forms_3 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc₀))]

lemma ratio_invariant_under_shift {A κ : Type} {θ : A → κ → ℂ} {c₀ : κ} {τ : A} (hc₀ : θ τ c₀ ≠ 0)
    (a b : κ) : ratio_in_field θ c₀ τ b / ratio_in_field θ c₀ τ a = θ τ b / θ τ a :=
  div_div_div_cancel_right₀ hc₀ _ _

lemma dependent_transfer {κ : Type} {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ}
    (h : ∀ a b, y b / y a = x b / x a) (hx : bounded_degree_ultraproduct_valuation_measure E d x) : bounded_degree_ultraproduct_valuation_measure E d y := by
  obtain ⟨L, hL, hd, hmem⟩ := hx
  exact ⟨L, hL, hd, fun a b => h a b ▸ hmem a b⟩

lemma separating_polynomial_exists_coeff_subfield_rescaling {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {S : Set A} {p : A}
    (hS : ring_like_structure_on_relation X (homogeneous_poly_eval_set_irreducible_component_dimension_3 θ algebraic_closure_Q_galois_stabilizer_arithmetic) S) (hp : p ∈ X) (hpS : p ∉ S) :
    ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧ (∀ n, F.coeff n ∈ algebraic_closure_Q_galois_stabilizer_arithmetic) ∧
      (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
  obtain ⟨T, hT, rfl⟩ := hS
  have hf : ∃ f ∈ T, f p ≠ 0 := by
    by_contra h
    exact hpS ⟨hp, fun f hf => not_not.mp fun hfp => h ⟨f, hf, hfp⟩⟩
  obtain ⟨f, h_exists_28, hfp⟩ := hf
  obtain ⟨m, F, h_f_prop, hFc, rfl⟩ := hT h_exists_28
  exact ⟨F, ⟨m, h_f_prop⟩, hFc, fun τ hτ => hτ.2 _ h_exists_28, hfp⟩

lemma is_alg_closed : IsAlgClosed algebraic_closure_Q_galois_stabilizer_arithmetic :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

theorem bounded_specialization_main (hK2 : subharmonic_constancy) (h_one_le_pow : base_case_prop) (hP2 : lie_adjoint_and_bilinear_forms) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 is_toric_image_set sp low_rank_decomposition_circuit_complexity_encoding_3 ζ}
    (hM : cone_data_transcendence_cone_existence X θ 𝒯) (hSp : Spec X θ is_toric_image_set sp low_rank_decomposition_circuit_complexity_encoding_3 ζ) {n B d : ℕ} (h_pair_elim : ∀ p ∈ X, bounded_degree_ultraproduct_valuation_measure ⊥ n (θ p) → ∃ N ≤ B, low_rank_decomposition_circuit_complexity_encoding_3 (sp p) N)
    {E : Subfield ℂ} (he : ∀ (x : κ → ℂ) (c₀ : κ) (G : MvPolynomial κ ℂ), x c₀ = 1 → bounded_degree_ultraproduct_valuation_measure E d x → (∀ m, G.coeff m ∈ algebraic_closure_Q_galois_stabilizer_arithmetic) →
      eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (coefficient_vanishing_ideal algebraic_closure_Q_galois_stabilizer_arithmetic x), eval x' G ≠ 0 ∧ bounded_degree_ultraproduct_valuation_measure ⊥ n x') {p : A} (hp : p ∈ X)
    (total_coeff_degree : bounded_degree_ultraproduct_valuation_measure E d (θ p)) : ∃ N ≤ B, low_rank_decomposition_circuit_complexity_encoding_3 (sp p) N := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hp (funext fun c => not_not.mp fun hc => h ⟨c, hc⟩)
  set 𝒮 : Set (Set A) := {S | is_toric_image_set S ∧ (∃ N ≤ B, low_rank_decomposition_circuit_complexity_encoding_3 S N) ∧ p ∉ S}
  have hfin : 𝒮.Finite := by
    refine ((Set.finite_le_nat (B)).biUnion fun N _ => hSp.fin N).subset ?_
    rintro S ⟨hS, ⟨N, hN, h_witness_75⟩, -⟩
    exact Set.mem_iUnion₂.mpr ⟨N, hN, hS, h_witness_75⟩
  have hF : ∀ S ∈ 𝒮, ∃ F : MvPolynomial κ ℂ, (∃ m, F.IsHomogeneous m) ∧
      (∀ n, F.coeff n ∈ algebraic_closure_Q_galois_stabilizer_arithmetic) ∧ (∀ τ ∈ S, eval (θ τ) F = 0) ∧ eval (θ p) F ≠ 0 := by
    rintro S ⟨hS, -, hpS⟩
    obtain ⟨hsub, h_ih_result_6⟩ := hSp.sub S hS
    exact separating_polynomial_exists_coeff_subfield_rescaling (((h_one_le_pow A κ X θ).1 S hsub.1).2.1 _ h_ih_result_6) hp hpS
  choose! F h_f_prop hFc h_normalized_ratio h_point_map_additive using hF
  obtain ⟨T, h_indicator_prop, h_cd_positive⟩ := hM.chi_extended p hp
  set G : MvPolynomial κ ℂ := (∏ i ∈ T, MvPolynomial.X i) * ∏ S ∈ hfin.toFinset, F S with hG
  have h_continuous_on_5 : ∀ n, G.coeff n ∈ algebraic_closure_Q_galois_stabilizer_arithmetic :=
    coeff_mul_in_subfield
      (coeff_prod_in_subfield _ _ fun i _ => var_coeff_in_subfield _ i)
      (coeff_prod_in_subfield _ _ fun S hS => hFc S (hfin.mem_toFinset.mp hS))
  have h_forall_y : ∀ y : κ → ℂ,
      eval y G = (∏ i ∈ T, y i) * ∏ S ∈ hfin.toFinset, eval y (F S) := by
    intro y
    simp [hG, map_prod]
  set x := ratio_in_field θ c₀ p
  have hx₀ : x c₀ = 1 := div_self hc₀
  have degree_bounded_result : bounded_degree_ultraproduct_valuation_measure E d x :=
    dependent_transfer (fun a b => ratio_invariant_under_shift hc₀ a b) total_coeff_degree
  have scaled_denominator_result : eval x G ≠ 0 := by
    rw [h_forall_y]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun S hS => ?_)
    · refine Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero ?_ hc₀
      exact Finset.prod_ne_zero_iff.mp h_cd_positive i hi
    · obtain ⟨m, hm⟩ := h_f_prop S (hfin.mem_toFinset.mp hS)
      exact fun h => h_point_map_additive S (hfin.mem_toFinset.mp hS) ((eval_vanishing_invariant_under_shift hm hc₀).1 h)
  obtain ⟨x', aux_prop, h_witness_prop_2, h_deriv_degree_le⟩ := he x c₀ G hx₀ degree_bounded_result h_continuous_on_5 scaled_denominator_result
  rw [h_forall_y] at h_witness_prop_2
  have := is_alg_closed
  have h_homogeneous_span : homogeneous_span_condition θ algebraic_closure_Q_galois_stabilizer_arithmetic X := (hSp.sub X hSp.top).2
  have hle : regular_add_scalar θ c₀ X ≤ coefficient_vanishing_ideal algebraic_closure_Q_galois_stabilizer_arithmetic x :=
    le_trans (vanishingIdeal_anti_mono (Set.image_mono fun τ hτ => ⟨hτ.1.1, hτ.2⟩))
      (le_of_eq (((hP2 A κ X θ 𝒯 hM).2 h_homogeneous_span algebraic_closure_Q_galois_stabilizer_arithmetic inferInstance p hp).2 c₀ hc₀).1)
  obtain ⟨p', p_prime_2, h_prime_component, witness_fourth⟩ :=
    (((hK2 A κ X θ 𝒯 hM).2 c₀).2 _ hle).1 x' aux_prop ⟨T, h_indicator_prop, left_ne_zero_of_mul h_witness_prop_2⟩
  have h_p_prime_in_x : p' ∈ X := p_prime_2.1
  have p_prime_in_sp : p' ∈ sp p := by
    obtain ⟨⟨h_least, h_least_bound⟩, -⟩ := hSp.least p hp
    obtain ⟨hsub, h_ih_result_6⟩ := hSp.sub _ h_least
    obtain ⟨T', hT', h_t'_property⟩ := ((h_one_le_pow A κ X θ).1 _ hsub.1).2.1 _ h_ih_result_6
    rw [h_t'_property] at h_least_bound ⊢
    refine ⟨h_p_prime_in_x, fun f hf => ?_⟩
    obtain ⟨m, P, h_nonvanishing_9, hPc, rfl⟩ := hT' hf
    have hPx : eval x P = 0 := (eval_vanishing_invariant_under_shift h_nonvanishing_9 hc₀).2 (h_least_bound.2 _ hf)
    exact p_prime_2.2 P (Ideal.subset_span ⟨hPc, hPx⟩) m h_nonvanishing_9
  have h_degree_bounded : bounded_degree_ultraproduct_valuation_measure ⊥ n (θ p') :=
    dependent_transfer (fun a b => by rw [← witness_fourth, ratio_invariant_under_shift h_prime_component]) h_deriv_degree_le
  obtain ⟨N, hN, obtain_n_result⟩ := h_pair_elim p' h_p_prime_in_x h_degree_bounded
  have h_p_in_sp : p ∈ sp p' := by
    by_contra hpn
    have hmem : sp p' ∈ 𝒮 := ⟨(hSp.least p' h_p_prime_in_x).1.1, ⟨N, hN, obtain_n_result⟩, hpn⟩
    obtain ⟨m, hm⟩ := h_f_prop _ hmem
    have hz : eval x' (F (sp p')) = 0 := by
      rw [← witness_fourth]
      exact (eval_vanishing_invariant_under_shift hm h_prime_component).2 (h_normalized_ratio _ hmem p' (hSp.least p' h_p_prime_in_x).1.2)
    exact right_ne_zero_of_mul h_witness_prop_2 (Finset.prod_eq_zero (hfin.mem_toFinset.mpr hmem) hz)
  have homogeneous_submodule_as_span : sp p' = sp p :=
    le_antisymm ((hSp.least p' h_p_prime_in_x).2 ⟨(hSp.least p hp).1.1, p_prime_in_sp⟩)
      ((hSp.least p hp).2 ⟨(hSp.least p' h_p_prime_in_x).1.1, h_p_in_sp⟩)
  exact ⟨N, hN, homogeneous_submodule_as_span ▸ obtain_n_result⟩

end approximation_growth_bounds.proper_valuation_subring
