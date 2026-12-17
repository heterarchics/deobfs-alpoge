import Proofs.bounded_real_approximation
import Proofs.representation_denominator_bound
import Proofs.lie_normalizer_bound_2
import Proofs.gram_det_bound
import Proofs.smooth_number_transfer
import Proofs.matrix_bound_properties
import Proofs.trace_bilinear_form_bounds
import Proofs.matrix_span_traces
import Proofs.double_coset_stabilizer
import Proofs.lie_subalgebra_normalizer
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
theorem bounded_linear_independence_denominators_result : bounded_linear_independence_and_denominators := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hg₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have theta_in_nonunits : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have house_pow_le_pow_house : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have etale_lifting_3 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have h_remaining_assumption : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := coefficient_bound_linear_independent B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast h_remaining_assumption
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n h_remaining_assumption
          · exact house_pow_le_pow_house n h_remaining_assumption
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, iterate_sum_bound_2, h_denom_bound⟩ := denominator_clearing_bound_number_theoretic_transfer B hB1 s hs
    refine ⟨Δ, hΔ, iterate_sum_bound_2.trans ?_, h_denom_bound⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (house_pow_le_pow_house P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
theorem opaque_implication_chain_number_theoretic_transfer : antitone_cone_extension → bounded_linear_independence_and_denominators → group_representation_denominator_bound := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (fin_g_coproduct g × fin_g_coproduct g) × (fin_g_coproduct g × fin_g_coproduct g)
  have b₀ : Fintype.card p ≤ approximation_growth_bounds.E 1 R₀ := approximation_growth_bounds.le_one_of_le_enum hR (approximation_growth_bounds.Le.le_step_three_product_cardinality (approximation_growth_bounds.Le.le_of_le_R hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [approximation_growth_bounds.E_add_cancel] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) b₀)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 2) b₁)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 2) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : indexed_function g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ indexed_function g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : cocycle_like_condition fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (power_bound_inequality_number_theoretic_transfer K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | derivation_structure_standard_etale_charts l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : indexed_function g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
set_option linter.deprecated false
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}
theorem ring_homomorphism_implies_conjugation_span_bound : ring_homomorphism_properties → conjugation_span_bound_number_theoretic_transfer_3 := by
  intro to_function g R₀ hR hg₀
  obtain ⟨hmul, house_one_le_one_house_function_and_theta_polynomials, -⟩ := to_function g
  set N := Fintype.card (fin_g_coproduct g × fin_g_coproduct g) with hN
  refine ⟨Module.finrank ℝ (indexed_function g ℝ) + 2 * (N + 2), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hg₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : bounded_by_m 1 (1 : indexed_function g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* multiplicative_submultiplicative g, (∀ a ∈ A, bounded_by_m B (τ a).1 ∧ bounded_by_m B (τ a)⁻¹.1) → ∀ k γ, sub_module_closure_inductive A k γ →
        bounded_by_m (B ^ ((N + 2) * k)) (kronecker_conjugation_matrix (τ γ)) ∧ bounded_by_m (B ^ ((N + 2) * k)) (kronecker_conjugation_matrix (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, h_witness_71, rfl⟩
      suffices h : bounded_by_m (B ^ ((N + 2) * L.length)) (kronecker_conjugation_matrix (τ L.prod)) ∧ bounded_by_m (B ^ ((N + 2) * L.length)) (kronecker_conjugation_matrix (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨bound_matrix_monotone h.1 this, bound_matrix_monotone h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [house_one_le_one_house_function_and_theta_polynomials] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_witness_71 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_witness_71 δ List.mem_cons_self)
        have reduction_coordinate_height_dichotomy : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨bound_matrix_monotone (bound_mul_matrix_product (bound_mul_gamma_product h4 h5) h2) reduction_coordinate_height_dichotomy,
          bound_matrix_monotone (bound_mul_matrix_product h3 (bound_mul_gamma_product h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (indexed_function g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨bound_matrix_monotone (bound_mul_matrix_product (bound_mul_matrix_product h2 hy) h4) ?_, bound_matrix_monotone h2 h5, bound_matrix_monotone h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (indexed_function g ℝ) * (k + 1))])
  set o : G → indexed_function g ℤ := fun γ => kronecker_conjugation_matrix (σ γ) * y * kronecker_conjugation_matrix (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : indexed_function g ℤ, int_to_real_matrix (a * b) = int_to_real_matrix a * int_to_real_matrix b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (indexed_function g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // sub_module_closure_inductive A k γ} => int_to_real_matrix (o γ))
  have equiv_gamma_in_lie_algebra : ∀ k m γ, k ≤ m → sub_module_closure_inductive A k γ → sub_module_closure_inductive A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := submodule_chain_stabilizes U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, equiv_gamma_in_lie_algebra _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have reduce_polynomial_identity_to_S : ∀ a γ, int_to_real_matrix (o (a * γ)) = int_to_real_matrix (kronecker_conjugation_matrix (σ a)) * int_to_real_matrix (o γ) * int_to_real_matrix (kronecker_conjugation_matrix (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have cubic_diophantine_bound_for_helper_fn : ∀ γ ∈ Submonoid.closure A, int_to_real_matrix (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [reduce_polynomial_identity_to_S]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (int_to_real_matrix (kronecker_conjugation_matrix (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (int_to_real_matrix (kronecker_conjugation_matrix (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, reduce_polynomial_identity_to_S _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // sub_module_closure_inductive A k γ} => int_to_real_matrix (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => equiv_gamma_in_lie_algebra _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (homogeneous_submodule_as_span.symm.le (cubic_diophantine_bound_for_helper_fn γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem opaque_group_theoretic_result : inverse_sq_list → pade_approximation_main → analytic_coordinate_subalgebra → gram_matrix_determinant → ring_homomorphism_properties → positive_definite_trace_identity → lie_algebra_invariant_vector_bound := fun l1 _ cp_log_q_times_H1_pi_le_q_times counting_function_upper_bound_choice_cardinality_bounds _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (fin_g_coproduct g × fin_g_coproduct g) + 1, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hg₀)
    refine approximation_growth_bounds.le_E_up_real (approximation_growth_bounds.ninety_nine_le_E_succ (k := 0) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, iterate_ack_four_le_ack_six⟩ := counting_function_upper_bound_choice_cardinality_bounds g 𝔩 τ hn
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound⟩ := iterate_ack_four_le_ack_six N v hp
  change ∀ Y, primrec_fst_of_tuple (int_to_real_matrix v) Y ∈ _ at box_power
  change ∀ Y ∈ _, primrec_fst_of_tuple (int_to_real_matrix v) Y = _ at box_scalar_multiple
  change ∀ Y Z, (primrec_fst_of_tuple (int_to_real_matrix v) Y * Z).trace = (Y * primrec_fst_of_tuple (int_to_real_matrix v) Z).trace at card_le_two_pow_threshold
  change ∀ Y, primrec_fst_of_tuple (int_to_real_matrix v) _ = _ * primrec_fst_of_tuple (int_to_real_matrix v) Y - primrec_fst_of_tuple (int_to_real_matrix v) Y * _ at complex_expression_le_bound
  change ∀ A B, element_family_pullback_morphism A ⬝ᵥ H *ᵥ element_family_pullback_morphism B = _ at ev_negation_identity
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have ratio_le_sum_cross : int_to_real_matrix v * int_to_real_matrix v = (N : ℝ) • int_to_real_matrix v := lin_map_injective fun Y => by rw [lin_map_mul_composition, lin_map_smul, box_scalar_multiple _ (box_power Y)]
  have left_kernel_of_one_minus_eps := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ real_span_lie 𝔩, ∀ B, element_family_pullback_morphism Y ⬝ᵥ H *ᵥ element_family_pullback_morphism B = (cast_to_complex τ * Y * cast_to_complex τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (integral_form_element_has_property cp_log_q_times_H1_pi_le_q_times hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * cast_to_complex τ * B * cast_to_complex τ) = Y * cast_to_complex τ * B * cast_to_complex τ := by
      linear_combination (norm := noncomm_ring) -(left_kernel_of_one_minus_eps * Y * cast_to_complex τ * B * cast_to_complex τ)
    rw [ev_negation_identity, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (int_to_real_matrix v)ᵀ * H * int_to_real_matrix v = (N : ℝ) • ((int_to_real_matrix v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (box_power (unit_is_type_fn x)) (unit_is_type_fn y)
    have e2 := k _ (box_power (unit_is_type_fn x)) (primrec_fst_of_tuple (int_to_real_matrix v) (unit_is_type_fn y))
    rw [← card_le_two_pow_threshold, box_scalar_multiple _ (a1 _ (box_power (unit_is_type_fn x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (int_to_real_matrix v *ᵥ x) ⬝ᵥ H *ᵥ (int_to_real_matrix v *ᵥ y) = _ • ((int_to_real_matrix v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (int_to_real_matrix v)ᵀ * H = H * int_to_real_matrix v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, posSemidef_implies_symm hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := commuting_element_trace_bound hH hN hs ratio_le_sum_cross
  refine ⟨lin_map_injective fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((cp_log_q_times_H1_pi_le_q_times g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α coset_elem hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [bracket_expand, lin_map_sub, lin_map_mul_composition, lin_map_commutator, lin_map_zero, complex_expression_le_bound, sub_self]
  · rw [field_extension_valuation_closure, field_extension_valuation_closure]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (posDef_trace_product_positive hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine bound_mono_real (entrywise_bound_int_cast_iff.1 (f2 _ (existence_of_t_and_pi B h).1 (existence_of_t_and_pi B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => primrec_fst_of_tuple z (toR A)) hx
    simp only [bracket_expand, lin_map_sub, lin_map_mul_composition, lin_map_commutator, lin_map_zero, box_scalar_multiple _ (toR_maps_lie_into_integral_form hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((real_span_lie 𝔩).smul_mem_iff hN.ne').1 (e ▸ box_power _)
  · obtain ⟨c1, c2⟩ := hp.2 (primrec_fst_of_tuple (kronecker_conjugation_matrix α⁻¹) A)
    have e : ∀ (β : multiplicative_submultiplicative g) X, int_to_rat_matrix (primrec_fst_of_tuple (kronecker_conjugation_matrix β) X) = conjugate_by_gamma_group_action_analytic_solution ℚ β (int_to_rat_matrix X) := fun β X => by
      rw [conjugation_over_int, int_to_rat_mul, int_to_rat_mul]; rfl
    rw [lin_map_mul_composition, lin_map_mul_composition, e]
    refine ⟨(mem_lie_iff_algebra_map hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (conjugate_by_gamma_group_action_analytic_solution ℚ α⁻¹ Y) ((mem_lie_iff_algebra_map hc _).2 (by rwa [group_action_inv_left_group_action_estimates]))
    rw [← trace_invariant_under_algebra_map α, group_action_mul_linear, group_action_sub, group_action_inv_left_group_action_estimates, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← group_action_inv_left_group_action_estimates α (int_to_rat_matrix A)]
    simp only [conjugate_by_gamma_group_action_analytic_solution, mul_smul_comm, smul_mul_assoc]
end matrix_quadratic_form_bounds.number_theoretic_transfer.G
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem opaque_result : adjugate_trace_bound → positive_definite_trace_identity → bounded_communicator_existence → commutator_denominator_bound := fun poly_congruent_mod_uniformizer_implies_divisibility t2 bound_on_bind_one_pow_height_bound_parameters g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, bound_on_bind_one_pow_height_bound_parameters⟩ := bound_on_bind_one_pow_height_bound_parameters g
  set P : ℕ := Fintype.card (fin_g_coproduct g × fin_g_coproduct g) with hP
  obtain ⟨c, e₁, hc⟩ := approximation_growth_bounds.exists_nat_ceil_dominates_power ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 hg₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, field_extension_valuation_closure, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := bound_on_bind_one_pow_height_bound_parameters 𝔩 τ N v hn hp
  let φ : Module.End ℝ (indexed_function g ℝ) := LinearMap.mulRight ℝ (int_to_real_matrix v) - LinearMap.mulLeft ℝ (int_to_real_matrix v)
  have hφ : ∀ y, φ y = y * int_to_real_matrix v - int_to_real_matrix v * y := fun _ => rfl
  have hφ' : ∀ y, φ (int_to_real_matrix y) = int_to_real_matrix (y * v - v * y) := fun y => by rw [det_sub_homomorphism, det_mul_homomorphism_group_action_estimates, det_mul_homomorphism_group_action_estimates, hφ]
  have cm : Commute (left_minus_right_mul (cast_to_complex τ) (cast_to_complex τ)) φ := by
    ext1 y
    rw [bracket_expand] at d0
    simp only [Module.End.mul_apply, bracket_expand, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : real_span_of_integer_set (Set.range x) = Submodule.span ℝ (Set.range fun i => int_to_real_matrix (x i)) := by
    rw [real_span_of_integer_set, ← Set.range_comp]; rfl
  let good_rank_condition : Matrix (Fin n) (Fin n) ℤ := of fun i j => block_count_from_fintype (x i) (x j)
  let block_count_matrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => block_count_from_fintype (x i * v - v * x i) (x j * v - v * x j)
  have := poly_congruent_mod_uniformizer_implies_divisibility _ (trace_ball (flat_instance_indexed_norm_entropy_fiber g ℝ) (flat_instance_indexed_norm_entropy_fiber g ℝ)) (positive_definite_endomorphism (cast_to_complex τ)) φ n (fun i => int_to_real_matrix (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix good_rank_condition) ((Int.castRingHom ℝ).mapMatrix block_count_matrix)
    (fun u w => (field_extension_valuation_closure u w).trans ((trace_product_symm (posSemidef_implies_symm hH.inv.posSemidef) (posSemidef_implies_symm hH.posSemidef) _ _).trans (field_extension_valuation_closure w u).symm))
    (fun u hu => (posDef_trace_product_positive hH.inv hH hu).trans_eq (field_extension_valuation_closure u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := matrix_image_in_span (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [positive_definite_endomorphism, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨trace_product_compatibility _ _, by rw [hφ', hφ']; exact trace_product_compatibility _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact linear_map_span_extension_group_action_estimates φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix good_rank_condition).adjugate * (Int.castRingHom ℝ).mapMatrix block_count_matrix).trace =
      ((good_rank_condition.adjugate * block_count_matrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(good_rank_condition.adjugate * block_count_matrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix good_rank_condition i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := bounded_matrix_trace_bound (entrywise_bound_mul (entrywise_bound_mul (entrywise_bound_mul (entrywise_bound_int_cast_iff.2 (hx i)) ack_base_case_4_17) (entrywise_bound_transpose_group_action_estimates (entrywise_bound_int_cast_iff.2 (hx j)))) ack_base_case_4_17)
      refine ((congrArg abs (trace_product_compatibility (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => det_divisible_right_mul _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => det_divisible_left_mul (det_divisible_left_mul (det_divisible_left_mul (hl i) _) _) _ p p
end matrix_quadratic_form_bounds.number_theoretic_transfer.G
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem stabilizer_commutator_bound (bound_span : conjugation_span_bound_number_theoretic_transfer_3) (cg : commutator_denominator_bound) (g R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* multiplicative_submultiplicative g) (A : Set G)
    (y : indexed_function g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → bounded_by_m B y → approx_condition_A σ A B → approx_condition_A σ' A B → compatible_tau_lie 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v →
    (N : ℝ) ≤ B → Stab (left_minus_right_mul (cast_to_complex τ) (cast_to_complex τ)) (double_coset_image σ σ' A y) → (∀ z ∈ real_span_of_integer_set (double_coset_image σ σ' A y), z * int_to_real_matrix v = int_to_real_matrix v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ double_coset_image σ σ' A y, derivation_structure_standard_etale_charts l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, bound_span⟩ := bound_span g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 3) b₁)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 3) b₂)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 3) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := bound_span G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹) ⊆ double_coset_image σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : real_span_of_integer_set (Set.range fun i => kronecker_conjugation_matrix (σ (w i)) * y * kronecker_conjugation_matrix (σ' (w i))⁻¹) = real_span_of_integer_set (double_coset_image σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (linear_map_span_extension_group_action_estimates LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (k_le_two_r_pow_k hB _)) (hN.trans (k_le_two_r_pow_k hB _))
    (fun i => bound_mono_real (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem theorem_a_group_action_estimates : inverse_sq_list → ring_homomorphism_properties → conjugation_span_bound_number_theoretic_transfer_3 → bounded_communicator_existence → commutator_denominator_bound → unipotent_element_core_or_denominator := fun l1 _ bound_span bound_on_bind_one_pow_height_bound_parameters cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := stabilizer_commutator_bound bound_span cg g R₀ hR hg₀
  obtain ⟨_, -, bound_on_bind_one_pow_height_bound_parameters⟩ := bound_on_bind_one_pow_height_bound_parameters g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := double_coset_image (ρ false) (ρ false) A (commutator_kronecker ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (real_span_of_integer_set Λ).comap (polar_linear_map ℝ), conjugate_by_gamma_group_action_analytic_solution ℝ (ρ false γ) x ∈ (real_span_of_integer_set Λ).comap (polar_linear_map ℝ) := fun γ x hx => by
    change commutator_kronecker (_ : real_matrix g ℝ) ∈ real_span_of_integer_set Λ
    rw [representation_conjugation_identity]; exact conjugation_preserves_span (stab_closed_under_conjugation_by_group (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (linear_map_span_extension_group_action_estimates _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, integrality_preserved_under_int_cast h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, rho_inv_mul_eq_one, implication_chain_14⟩ => ⟨m, m1, rho_inv_mul_eq_one, fun l hl => implication_chain_14 l ?_⟩
  · obtain ⟨Z, term_one_x, total_scale⟩ := F.split false
    have m := matrix_image_in_span hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [conjugate_minus_one_identity, det_commutes_with_real_cast, int_matrix_map_sub] at m ⊢
    have := total_scale _ hU s hs _ m
    have e := term_one_x (γ * T * γ⁻¹)
    have e' := gamma_matrix_norm_inverse_left (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [bracket_expand, ← polar_comm_x]
    change commutator_kronecker (_ : real_matrix g ℝ) ∈ real_span_of_integer_set Λ at this
    convert this using 2
    unfold conjugate_by_gamma_group_action_analytic_solution at e
    generalize gamma_matrix_over_ring ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize gamma_matrix_over_ring ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (bound_on_bind_one_pow_height_bound_parameters 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change commutator_kronecker (_ : real_matrix g ℝ) ∈ real_span_of_integer_set Λ
    rw [← det_commutes_with_real_cast]; exact matrix_image_in_span y_in_stabilizer_set
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := integrality_preserved_under_int_cast h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := posDef_trace_product_positive a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * neg_j_times_tau (s false) * xᵀᵀ * 1 = 0 := by
        unfold subring_second_projection_condition at k
        rw [transpose_transpose, neg_j_times_tau]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * cast_to_complex (s false) * h2'
          - k * cast_to_complex (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [conjugate_minus_one_identity] using hl γ
theorem theorem_b_group_action_estimates : inverse_sq_list → ring_homomorphism_properties → conjugation_span_bound_number_theoretic_transfer_3 → bounded_communicator_existence → commutator_denominator_bound → injective_indexing_and_centralizer_stability → two_representation_core_or_denominator := fun l1 _ bound_span bound_on_bind_one_pow_height_bound_parameters cg fourier_coefficient g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := stabilizer_commutator_bound bound_span cg g R₀ hR hg₀
  obtain ⟨_, -, bound_on_bind_one_pow_height_bound_parameters⟩ := bound_on_bind_one_pow_height_bound_parameters g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := pair_stabilizer_invariant_under_conjugation (ρ := ρ) gen
  have pointwise_subset_of_family_eq : Stab (left_minus_right_mul (cast_to_complex b) (cast_to_complex b)) (stabilizer_of_pair_set ρ A) := linear_map_span_extension_group_action_estimates _ _ (pair_stabilizer_induction
    (by rw [det_one_group_action_estimates, bracket_expand, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((fourier_coefficient g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have d_tau_bound_inequality : Stab (left_minus_right_mul (cast_to_complex (s false)) (cast_to_complex (s false))) (stabilizer_of_pair_set ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (pointwise_subset_of_family_eq y hy)
    rwa [bracket_sub_bilinear, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : approx_condition_A (MonoidHom.fst (multiplicative_submultiplicative g) (multiplicative_submultiplicative g)) (pair_set_from_generators ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : approx_condition_A (MonoidHom.snd (multiplicative_submultiplicative g) (multiplicative_submultiplicative g)) (pair_set_from_generators ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (bound_mono_real entrywise_bound_one (by linarith)) s1 s2 hn hp hN d_tau_bound_inequality).imp
    (fun h => ⟨cast_to_complex (s true) - cast_to_complex (s false), sub_preserves_isotropic ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (centralizer_triviality_of_period_map l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, rho_inv_mul_eq_one, implication_chain_14⟩ => ⟨m, m1, rho_inv_mul_eq_one, fun l v' hl => implication_chain_14 l (commutator_divisibility_propagation hl)⟩
  · refine (bound_on_bind_one_pow_height_bound_parameters 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [representation_conjugation_identity]
    refine conjugation_preserves_span (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (matrix_image_in_span y_in_stabilizer_set)
    rwa [det_one_group_action_estimates, bracket_expand, mul_one, one_mul, ← polar_sub, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end matrix_quadratic_form_bounds.number_theoretic_transfer.G
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem nine_hypothesis_coefficient_bound_height (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (H1_pi_plus_terms_le_exp_T : pade_approximation_main) (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (action_preserves_subspace_and_rank : axiom_equivariance) (witt_ideal : lie_normalizer_bound_property) :
    rational_core_bound := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, witt_ideal⟩ := witt_ideal g R₀ hR hg₀
  refine ⟨c, approximation_growth_bounds.up b₁, fun G _ ρ 𝒯 𝔥 witness_lie N F s hs τ hτ ha ⟨x, x1, C0prime_lower_bound, n0_cubed_le_n⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, nilpotent_ideal_membership⟩ := index_type_constructor l1 sum_type_cardinality_bound H1_pi_plus_terms_le_exp_T cp_log_q_times_H1_pi_le_q_times action_preserves_subspace_and_rank F 𝔥.normalizer hs (carrier_monotone 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg⟩ := (field_descent_valuation_3 g 𝔫 _).1 (nilpotent_ideal_membership s hs)
  have pf := ((field_descent_valuation_3 g 𝔨 _).2 pair_two_eq_add).2.1
  have left_kernel_of_one_minus_eps := ((l1 g).1 _ hn.1).1
  have and_of_pred : ∀ Y, Y ∈ P_monotone_decreasing (s false) ↔ cast_to_complex (s false) * Y + Y * cast_to_complex (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ minimal_sub_object (s false) := pair_two_eq_add.2 _ fun Y ⟨parameter_y_at_least_one, y2⟩ => by
    have h_zero_set_cover := ((mem Y).1 (carrier_monotone nat_index_eq parameter_y_at_least_one)).2 1
    rw [map_one, group_action_one_group_action_estimates] at h_zero_set_cover
    have def_delta_weighted_term := normalizer_commutator_in_span (((cp_log_q_times_H1_pi_le_q_times g).2.2.1 𝔥 Y).1 h_zero_set_cover) _ ha.1.2.2
    have h_self_of_nhds_2 := normalizer_commutator_in_span (x := cast_to_complex (s false)) (U := real_span_lie (minimal_sub_object (s false))) (fun A hA => by
      have := normalizer_commutator_in_span (x := toR A) (U := real_span_lie (minimal_sub_object (s false))) (fun B hB => by
        have := toR_maps_lie_into_integral_form (ha.2 A hA B hB)
        rwa [toR_preserves_matrix_sub, toR_preserves_matrix_mul, toR_preserves_matrix_mul] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ def_delta_weighted_term
    have h_pred := (and_of_pred Y).1 y2
    refine ((real_span_lie (minimal_sub_object (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_self_of_nhds_2 using 1
    linear_combination (norm := noncomm_ring) left_kernel_of_one_minus_eps * Y + 3 * Y * left_kernel_of_one_minus_eps - 2 * h_pred * cast_to_complex (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (lie_algebra_decomp g _).2.1 witness_lie ha'.1
  have rho_inv_mul_eq_one : 𝔨 ≤ witness_lie := m1.trans (((cp_log_q_times_H1_pi_le_q_times g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have implication_chain_14 : minimal_sub_object (τ false) ≤ 𝔫.normalizer :=
    ((cp_log_q_times_H1_pi_le_q_times g).2.2.2.2 _ ha'.1.1).2 _ (((cp_log_q_times_H1_pi_le_q_times g).2.2.1 𝔫 _).2 (nilpotent_ideal_membership τ hτ).2.2)
  obtain ⟨N', n1, real_combined_power_bound⟩ := witt_ideal witness_lie 𝔨 _ N hn pair_two_eq_add.1 rho_inv_mul_eq_one (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (to_matrix pf (fun a h => pair_four_eq_neg (to_matrix pf (fun a h => implication_chain_14 (ha'.2 y hy a (rho_inv_mul_eq_one h))) nat_index_eq a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => n0_cubed_le_n ?_, pair_two_eq_add, m1, real_combined_power_bound, by exact_mod_cast n1⟩
  have := (((galois_gl_finite_fiber_3 g 𝔫 _ (nilpotent_ideal_membership s hs)).2.2.2.1 𝔨 pair_two_eq_add.1).1.1 pair_three_eq_mul.symm.subset)
    ⟨normalizer_commutator_in_span (nilpotent_ideal_membership s hs).2.2 x ((mem x).2 ⟨x1, C0prime_lower_bound⟩), (and_of_pred _).2 (by linear_combination (norm := noncomm_ring) left_kernel_of_one_minus_eps * x - x * left_kernel_of_one_minus_eps)⟩
  have z := linear_map_preserves_generated_submodule (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end matrix_quadratic_form_bounds.number_theoretic_transfer.G
end
