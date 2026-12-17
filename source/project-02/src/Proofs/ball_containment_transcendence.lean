module
public import Proofs.norm_height_bound_steps

public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem constant_one_genericity {σ : Type} (g : ℕ) : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [support_one] using Nat.one_le_two_pow⟩

private theorem growth_double_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem number_field_discriminant_nonneg_ball_containment_transcendence (F : Type) [Field F] [NumberField F] : 0 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

private theorem aeval_coe_ring_hom_iff {F ι : Type} [Field F] [NumberField F] (x : ι → 𝓞 F)
    (q : MvPolynomial ι ℤ) : aeval (fun l ↦ (x l : F)) q = 0 ↔ aeval x q = 0 := by
  rw [show (fun l ↦ (x l : F)) = algebraMap (𝓞 F) F ∘ x from rfl, aeval_algebraMap_apply]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)

private theorem ideal_span_vanishing_transfer {ι R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)} {x : ι → R}
    (h : common_zeros_of_set S x) : bounded_height_framework.linear_recurrence_and_polynomial_bounds.ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span S) x := fun _ hq ↦
  RingHom.mem_ker.mp (Ideal.span_le.mpr (fun q hq ↦ RingHom.mem_ker.mpr (h q hq)) hq)

theorem main_result_placeholder_ball_containment_transcendence_2 : integral_step := by
  classical
  intro _ G G' hL proj local_deriv_bound diag ι ι' _ _ S u g hcard hS F _ _ hF J γ x t τ left_kernel_of_one_minus_eps house_zero_eq_zero_house_function_and_theta_polynomials hh hγ hM
  have hG := hL.1
  have fiber_product_construction : id ≤ G := fun b ↦ (Nat.le_add_right b b).trans (growth_double_bound hG b)
  have hle : ∀ n, g ≤ G^[n] g := fun n ↦ Function.id_le_iterate_of_id_le fiber_product_construction n g
  have hg0 : 0 < g := (Fintype.card_pos_iff.mpr ⟨u⟩).trans_le (by omega)
  have h_antidiag_card_bound : card ι + card (ι ⊕ ι') ≤ G g := by
    rw [Fintype.card_sum]; exact le_trans (by omega) (growth_double_bound hG g)
  obtain ⟨S', D', hS', hD', hzero', hne', lift⟩ := proj ι (ι ⊕ ι') Sum.inl F (G g) S 1 _ h_antidiag_card_bound
    (fun q hq ↦ poly_degree_monotone_algebraic_independence_bounding (hle 1) (hS q hq)) (constant_one_genericity _) house_zero_eq_zero_house_function_and_theta_polynomials (by simp)
  obtain ⟨𝒟, hsize, obtained_result⟩ := local_deriv_bound ι F (G (G g)) S' D' (fun l ↦ (x l : F))
    (le_trans (by omega) (hle 2)) hS' hD' hzero' hne'
  have hG' : (G (G (G (G g))) : ℝ) ≤ G' g := by
    exact_mod_cast (Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num : 4 ≤ 99) g).trans (hL.2 g)
  have hD0 := number_field_discriminant_nonneg_ball_containment_transcendence F
  have j_squared_eq_neg_one : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) hD0).trans left_kernel_of_one_minus_eps
  have hg3 : (g : ℝ) ≤ G (G (G g)) := by exact_mod_cast hle 3
  have h_nonzero_conductor : modular_polynomial_factorization_condition (Set.range 𝒟.rel) 𝒟.E u (G (G (G g))) τ γ := by
    have up : ∀ (p : ℕ) [Fact p.Prime] (y : tree_truncation_data p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
        good_point_with_nonzero_eval (Set.range 𝒟.rel) 𝒟.E y → ∃ z : tree_truncation_data p (ι ⊕ ι') (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
          bounded_height_framework.linear_recurrence_and_polynomial_bounds.ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span S) z ∧ z ∘ Sum.inl = y := by
      intro p _ y hy
      have hE : aeval y 𝒟.E ≠ 0 := fun h ↦ hy.2 (by rw [h, WittVector.zero_coeff])
      have h_d_eq_eval : (aeval y D').coeff 0 ≠ 0 := by
        obtain ⟨c, hc⟩ := obtained_result.dvd
        intro h
        apply hy.2
        rw [hc, map_mul, WittVector.mul_coeff_zero, h, zero_mul]
      obtain ⟨z, hz, rfl⟩ := lift p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y ⟨obtained_result.inside _ y hy.1 hE, h_d_eq_eval⟩
      exact ⟨z, ideal_span_vanishing_transfer hz.1, rfl⟩
    intro p _ hp y hy
    obtain ⟨z, hz, rfl⟩ := up p y hy
    have hgp : g < p := (hle 3).trans_lt hp
    obtain ⟨P, R, symplectic_period_result, hP, hR, hP0, hPR⟩ := hM p hgp z hz
    have mono : ∀ Q, Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 g →
        Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι ↦ 2) (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (G (G (G g))) :=
      fun _ hQ ↦ mem_closed_sublevel_iff.2 fun a ha ↦ (mem_closed_sublevel_iff.1 hQ a ha).trans hg3
    refine ⟨P, R, symplectic_period_result, mono P hP, mono R hR, hP0, fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := up p y' hy'
    exact hPR z' hz'
  have key := diag ι 𝒟 u _ hsize F (hF.trans (by exact_mod_cast hle 3)) J γ x τ
    ((mul_le_mul_of_nonneg_right hG' hD0).trans left_kernel_of_one_minus_eps)
    (fun q hq ↦ (aeval_coe_ring_hom_iff x q).1 (obtained_result.zero q hq))
    (fun h ↦ obtained_result.ne_zero ((aeval_coe_ring_hom_iff x _).2 h))
    (fun l ↦ ⟨(hh l).1, (hh l).2.trans hg3⟩) hγ h_nonzero_conductor
  refine key.trans_le (mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one)
  gcongr

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
