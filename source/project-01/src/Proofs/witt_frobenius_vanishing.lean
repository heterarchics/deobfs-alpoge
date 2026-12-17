import Proofs.arithmetic_chain_valuation_bounds
import Proofs.bounded_approximant_lattice
import Proofs.witt_vector_eval_vanishing

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

private theorem witt_vector_frobenius_coefficient {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : valuation_ring_structure p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (witt_denominator_power p K n (β := β) den) =
      (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [witt_denominator_power, map_pow]
  congr 1
  have key : ∀ W : WittVector p (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (local_chart_data_theta_series_lie_algebra K n (α ⊕ β)))) (fun a => teichm_ller_lift p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, teichm_ller_lift, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem vanishing_implies_degree_bound_transfer : weight_filtration_arithmetic_bounds := by
  intro iterated_exp_properties_hold witt_vector_ideal_instance build_monic_poly N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ filtered_chain x hx h_forall_b_y
  by_cases h0 : witt_denominator_power p (alg_closure p) n (β := β) den = 0
  · have h := congrArg (ev (alg_closure p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [witt_vector_frobenius_coefficient hn, map_zero] at h
    have hw : witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, pullback_pos_def_instance, house_one_le_one_house_function_and_theta_polynomials, total_coeff_degree, h_homogeneous_in_set⟩ :=
    (iterated_exp_properties_hold p (alg_closure p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : weight_filtration_arithmetic_bounds.matrix_step_function_data_structure p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, n_positive := hn, derivation_recursive_formula := hc, c_cube_le_k := hk',
      den_total_degree_le_n := hden, num_le := hnum, h_degree_bound_37 := hρ, tau_bounds_2 := hτ, den_pow_ne_zero := h0, T := T,
      torus_le_image_under_local_hom := pullback_pos_def_instance, T_one := by rw [house_one_le_one_house_function_and_theta_polynomials, mul_one],
      T_degree_bound := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using total_coeff_degree ω t₀ δ A ht₀ hω hA,
      witt_vanishing_implies := fun b A hb hA hV => by simpa [perturbed_point, evaluation_submodule_bounded_height_framework] using h_homogeneous_in_set b A hb hA hV,
      main_existence_result := (iterated_exp_properties_hold p (alg_closure p) n).2.2.2.1, witt_vector_ideal_instance := witt_vector_ideal_instance, build_monic_poly := build_monic_poly }
  obtain ⟨𝒞, h𝒞⟩ := D.existence_of_filtered_submodule_chain filtered_chain
  have valuation_bound_2 : ∀ a ≤ D.len, D.submodule_weight_bounds 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.chain_of_submodules_trivial 𝒞 h𝒞
    | succ a ih => exact fun ha => D.nonvanishing_induction_step 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.denominator_coeff_zero_vanishing 𝒞 h𝒞 (valuation_bound_2 _ le_rfl) x hx h_forall_b_y

end bounded_height_framework_2.witt_vector_valuation_filtration
