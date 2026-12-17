import Proofs.representation_denominator_bound
import Proofs.diophantine_submodule_bounds
import Proofs.bounded_integer_matrices
import Proofs.integer_matrix_cast_bounds
import Proofs.tensor_curry_identities
import Proofs.span_divisibility_bounded_coeff
import Proofs.bounded_representations
import Proofs.good_pair_theta_series
set_option autoImplicit false
noncomputable section
section
namespace theta_series_lie_algebra.nonsingular_submonoid
open Matrix theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
theorem main_result_from_hypothesis_bounded_integer_matrix (hC : theta_series_lie_algebra.integer_linear_system_solution_bound) : analytic_continuation_at_level_six := by
  intro m n _ _ R₀ hR₀ hd₀
  classical
  obtain ⟨e₁, k₁, he₁⟩ := hC (m × n) R₀ hR₀ (by rwa [Fintype.card_prod])
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 10) k₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 10 hd₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 10) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun N => ⟨?_, ?_⟩⟩
  · refine ⟨(Fintype.piFinset fun _ : Fin d => bounded_integer_matrix_finset (m := m) (n := n) N).image
      (fun f => Submodule.span ℚ (Set.range fun k => (f k).map (Int.cast : ℤ → ℚ))), ?_, ?_⟩
    · calc _ ≤ (Fintype.piFinset fun _ : Fin d => bounded_integer_matrix_finset (m := m) (n := n) N).card := Finset.card_image_le
        _ = (bounded_integer_matrix_finset (m := m) (n := n) N).card ^ d := by simp [Fintype.card_piFinset]
        _ ≤ ((N + 2) ^ (2 * d)) ^ d := by gcongr; exact bounded_integer_matrix_card_bound N
        _ = (N + 2) ^ (2 * d * d) := by rw [← pow_mul]
        _ ≤ (N + 2) ^ (e₁ + 2 * d * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · intro U hU
      let F := (bounded_integer_matrix_finset (m := m) (n := n) N).filter (fun B => B.map (Int.cast : ℤ → ℚ) ∈ U)
      let v : F → Matrix m n ℚ := fun B => B.1.map (Int.cast : ℤ → ℚ)
      have hu_prop : U = Submodule.span ℚ (Set.range v) := by
        apply le_antisymm
        · refine hU.trans (Submodule.span_mono ?_)
          rintro A ⟨hA, B, hB, rfl⟩
          exact ⟨⟨B, Finset.mem_filter.2 ⟨mem_bounded_integer_matrix_iff.2 hB, hA⟩⟩, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨B, rfl⟩; exact (Finset.mem_filter.1 B.2).2
      obtain ⟨b, hbv, hbs, main_hypothesis_chain_two_unconditional⟩ := exists_linearIndependent ℚ (Set.range v)
      have b_finite : b.Finite := (Set.finite_range v).subset hbv
      letI : Fintype b := b_finite.fintype
      let bs := b.toFinset
      have hfr : Module.finrank ℚ (Matrix m n ℚ) = d := by
        first
          | simp [hd, Module.finrank_matrix]
          | simp [hd, Module.finrank_pi, Module.finrank_fintype_fun_eq_card]
      have hcard : bs.card ≤ d := by
        rw [← hfr]
        first
          | exact (finrank_span_set_eq_card main_hypothesis_chain_two_unconditional).symm.le.trans (Submodule.finrank_le _)
          | exact (finrank_span_set_eq_card (s := b) main_hypothesis_chain_two_unconditional).symm.le.trans (Submodule.finrank_le _)
      let l := bs.toList
      have hl : l.length = bs.card := Finset.length_toList bs
      let lift : Matrix m n ℚ → Matrix m n ℤ := fun A => if h : ∃ B : F, v B = A then (Classical.choose h).1 else 0
      have h_lift_bounded : ∀ A, lift A ∈ bounded_integer_matrix_finset (m := m) (n := n) N := by
        intro A; simp only [lift]; split_ifs with h
        · exact (Finset.mem_filter.1 (Classical.choose h).2).1
        · exact mem_bounded_integer_matrix_iff.2 (by simp)
      have h_lift_map_cast : ∀ A ∈ b, (lift A).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h : ∃ B : F, v B = A := hbv hA
        simp only [lift, dif_pos h]; exact Classical.choose_spec h
      let f : Fin d → Matrix m n ℤ := fun k => if h : k.val < l.length then lift (l[k.val]'h) else 0
      have h_in_product : ∀ k, f k ∈ bounded_integer_matrix_finset (m := m) (n := n) N := by
        intro k; simp only [f]; split_ifs
        · exact h_lift_bounded _
        · exact mem_bounded_integer_matrix_iff.2 (by simp)
      have hrange : ∀ k, (f k).map (Int.cast : ℤ → ℚ) = 0 ∨ (f k).map (Int.cast : ℤ → ℚ) ∈ b := by
        intro k; simp only [f]; split_ifs with h
        · right
          have hm : l[k.val]'h ∈ b := by
            have : l[k.val]'h ∈ bs := (Finset.mem_toList).1 (List.getElem_mem h)
            exact Set.mem_toFinset.1 this
          rw [h_lift_map_cast _ hm]; exact hm
        · left; simp
      have hsurj : ∀ A ∈ b, ∃ k, (f k).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have last_witness : A ∈ l := Finset.mem_toList.2 (Set.mem_toFinset.2 hA)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 last_witness
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [f, dif_pos hi]
        exact h_lift_map_cast _ hA
      refine Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 h_in_product, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        show (f k).map (Int.cast : ℤ → ℚ) ∈ U
        rcases hrange k with h0 | hb
        · rw [h0]; exact U.zero_mem
        · rw [hu_prop, ← hbs]; exact Submodule.subset_span hb
      · rw [hu_prop, ← hbs]; apply Submodule.span_mono
        intro A hA; obtain ⟨k, hk⟩ := hsurj A hA; exact ⟨k, hk⟩
  · intro U x hU hx
    let ι := {B : Matrix m n ℤ // B ∈ bounded_integer_matrix_finset (m := m) (n := n) N ∧ B.map (Int.cast : ℤ → ℚ) ∈ U}
    let A : ι → m × n → ℤ := fun B k => B.1 k.1 k.2
    obtain ⟨existence_of_differentiable_determinant_function, -⟩ := he₁ ι N A (fun _ => 0) (fun i => ⟨by simp, fun k => (mem_bounded_integer_matrix_iff.1 i.2.1) k.1 k.2⟩)
    have hq : U.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (Matrix m n ℚ ⧸ U), φ (U.mkQ x) ≠ 0 := by
      by_contra h; push_neg at h; exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
    let f : Module.Dual ℚ (Matrix m n ℚ) := φ.comp U.mkQ
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hy, map_zero]
    let x_var_high : m × n → ℚ := fun k => f (single k.1 k.2 1)
    have hyk : ∀ i, ∑ k, (A i k : ℚ) * x_var_high k = 0 := by
      intro i
      have h := dual_matrix_expansion f (i.1.map (Int.cast : ℤ → ℚ))
      simp only [Matrix.map_apply] at h
      rw [Fintype.sum_prod_type]
      simp only [A, x_var_high]
      rw [← h]; exact hfU _ i.2.2
    have h_deformation := existence_of_differentiable_determinant_function x_var_high hyk
    by_contra hno
    push_neg at hno
    have h_homogeneous_in_set : ∀ y ∈ Submodule.span ℚ {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e₁) ∧
        (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}, ∑ k, y k * x k.1 k.2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hzb, null_space_span_bound_bounded_integral_element, rfl⟩ := hy
        let l : Matrix m n ℤ := fun a b => z (a, b)
        have h_l1_norm_height : matrix_quadratic_form_bounds.number_theoretic_transfer.shift_le_out (((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1)) l := by
          intro a b
          have h1 : (|z (a, b)| : ℝ) ≤ ((N : ℝ) + 2) ^ e₁ := by exact_mod_cast hzb (a, b)
          have h2 : ((N : ℝ) + 2) ^ e₁ ≤ ((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by omega)
          simp only [l, Int.norm_eq_abs]; push_cast; linarith
        have h_mem_set_3 : ∀ y ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧
            B.map (Int.cast : ℤ → ℚ) = A}, probability_x l y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨hyU, B, hB, rfl⟩ := hy
            have h0 := null_space_span_bound_bounded_integral_element ⟨B, mem_bounded_integer_matrix_iff.2 hB, hyU⟩
            simp only [A] at h0
            have : probability_x l (B.map (Int.cast : ℤ → ℚ)) = ((∑ k, B k.1 k.2 * z k : ℤ) : ℚ) := by
              simp [probability_x, l, Fintype.sum_prod_type, mul_comm]
            rw [this, h0]; simp
          | zero => simp [probability_x]
          | add y₁ y₂ _ _ h₁ h₂ => rw [additive_bounded_integer_matrix, h₁, h₂, add_zero]
          | smul c y _ h => rw [projection_smul_invariant, h, mul_zero]
        have hpx : probability_x l x = 0 := by
          by_contra kernel_nonzero
          obtain ⟨y, hy, hy'⟩ := hno l h_l1_norm_height kernel_nonzero
          exact hy' (h_mem_set_3 y (hU hy))
        have hsum : ∑ k, (z k : ℚ) * x k.1 k.2 = probability_x l x := by simp [probability_x, l, Fintype.sum_prod_type]
        show ∑ k, (z k : ℚ) * x k.1 k.2 = 0
        rw [hsum]; exact hpx
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [show ∑ k, (y₁ + y₂) k * x k.1 k.2 = ∑ k, y₁ k * x k.1 k.2 + ∑ k, y₂ k * x k.1 k.2 by
          simp [add_mul, Finset.sum_add_distrib], h₁, h₂, add_zero]
      | smul c y _ h =>
        rw [show ∑ k, (c • y) k * x k.1 k.2 = c * ∑ k, y k * x k.1 k.2 by
          simp [Finset.mul_sum, mul_assoc], h, mul_zero]
    have h1 := h_homogeneous_in_set x_var_high h_deformation
    have hfx : f x = ∑ k, x_var_high k * x k.1 k.2 := by
      rw [dual_matrix_expansion f x, Fintype.sum_prod_type]; simp only [x_var_high]; simp [mul_comm]
    apply hφ
    change f x = 0
    rw [hfx]; exact h1
end theta_series_lie_algebra.nonsingular_submonoid
end
section
namespace theta_series_lie_algebra.nonsingular_submonoid
open Matrix theta_series_lie_algebra matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem combined_hypotheses_implication_bounded_integer_matrix (h1 : theta_series_lie_algebra.seminorm_axioms) (h2 : theta_series_lie_algebra.symplectic_embedding_axioms) : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.Lie_submodule_finiteness_bound := by
  intro g r R₀ hF₀
  have h_rational_instance := (h1 g r).1 ℚ
  have main_conjunction_third_group_holds := (h1 g r).2.2.2
  obtain ⟨-, h_obtain_7, h_rat_result⟩ := (h2 g r).1 ℚ
  have block_matrix_zero_identity : submodule_of_sub (0 : ℚ) (0 : matrix_over g ℚ) (0 : is_product_function g r ℚ) 0 = 0 := by
    have := (h_rational_instance 0 0 1 0 0 0 0 0 0).1; simpa using this
  have tuple_smul : ∀ (t c : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ), t • submodule_of_sub c a v S = submodule_of_sub (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (h_rational_instance 0 c t 0 a 0 v 0 S).1; rw [block_matrix_zero_identity, zero_add] at this; simpa using this
  have tuple_add : ∀ (c c' : ℚ) (a a' : matrix_over g ℚ) (v v' : is_product_function g r ℚ) (S S' : neighborhood_structure r ℚ), submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (h_rational_instance c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 0 hF₀.s)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 0) hF₀.tower_one_lower_bound ?_)
    rw [hC]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 poly_bounded_at L 𝔮 hG
    obtain ⟨zero_character_bounded_denominator, h_rat_between, -, v_bound, h_regulator_bound, hs_component, h_exists_7, h_intro_96, b_le_approximation, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have valuation_bound_submodule_2 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have implication_chain_4 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have log_height_nonneg_2 : 0 ≤ Y := by positivity
    have h_r_bound_le_qy : 1 ≤ Y := by nlinarith
    have h_bound_plus_kappa : 2 ≤ Y := by nlinarith
    have h_card_bijection : (N : ℤ) ≤ Y := by nlinarith
    have h_root_exists : (q : ℤ) ≤ N := by exact_mod_cast h_rat_between
    have h_res_eq_zero : (0 : ℤ) < q := by exact_mod_cast zero_character_bounded_denominator
    have h_divisibility_4 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have h_fiberwise_renaming : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (fin_g_coproduct g) : ℤ) ≤ Y := by
      simp only [fin_g_coproduct, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have left_kernel_of_one_minus_eps : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact symplectic_matrix_divisibility_one
    have h_matrix_bounded_4 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (v_bound i j).trans h_card_bijection
    have h_matrix_bounded_3 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (h_regulator_bound i j).trans h_card_bijection
    have h_mem_3 : (q : ℚ) ≠ 0 := by exact_mod_cast zero_character_bounded_denominator.ne'
    set b : is_product_function g r ℚ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix q V₀ with hb
    set c : neighborhood_structure r ℚ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix q S₀ with hc
    have h_decomp_component_3 : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix, smul_smul, mul_inv_cancel₀ h_mem_3, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def.scale_integer_matrix, smul_smul, mul_inv_cancel₀ h_mem_3, one_smul]
    obtain ⟨-, H_product_rule, hconj⟩ := h_rat_result 1 (one_mem _) b c
    have alpha_eq_zero : six_zero_instance 1 b c * six_zero_instance 1 (-b) (-c) = 1 := by
      rw [H_product_rule]; simp [make_tuple, h_obtain_7]
    have symp_block_product : six_zero_instance 1 (-b) (-c) * six_zero_instance 1 b c = 1 := by
      obtain ⟨-, h_dual_compatibility, -⟩ := h_rat_result 1 (one_mem _) (-b) (-c)
      rw [h_dual_compatibility]; simp [make_tuple, h_obtain_7]
    have hinv : (six_zero_instance 1 b c)⁻¹ = six_zero_instance 1 (-b) (-c) := Matrix.inv_eq_right_inv alpha_eq_zero
    have hφ : ∀ (t : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ), anti_commutes_with_J a → six_zero_instance 1 b c * submodule_of_sub t a v S * (six_zero_instance 1 b c)⁻¹ =
        submodule_of_sub t a (v - a * b + t • b) (S + make_tuple b v - (2 : ℚ)⁻¹ • make_tuple b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, alpha_eq_zero, Matrix.mul_one]
      simp
    have h_recursive_extension := (main_conjunction_third_group_holds true 𝔥 poly_bounded_at L hs_component).1
    have matrix_membership_claim : ∀ (t : ℚ) (a : matrix_over g ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ), a ∈ 𝔥 → v ∈ poly_bounded_at → S ∈ L →
        six_zero_instance 1 b c * submodule_of_sub t a v S * (six_zero_instance 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha boolean_component_weight hS
      exact (h_exists_7 _).1 ((h_recursive_extension _).2 ⟨t, by simp, a, ha, v, boolean_component_weight, S, hS, rfl⟩)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ {k : ℕ} (M : matrix_over (g + r) ℤ), k ≤ 8 → matrix_entrywise_bounded_bounded_integer_matrix (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (polynomial_power_bound_bounded_integer_matrix g r N hk)
    have h_symplectic_add : ∀ P Q : matrix_over (g + r) ℚ, six_zero_instance 1 b c * (P + Q) * (six_zero_instance 1 b c)⁻¹ =
        six_zero_instance 1 b c * P * (six_zero_instance 1 b c)⁻¹ + six_zero_instance 1 b c * Q * (six_zero_instance 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : matrix_over (g + r) ℚ), six_zero_instance 1 b c * (t • P) * (six_zero_instance 1 b c)⁻¹ =
        t • (six_zero_instance 1 b c * P * (six_zero_instance 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have conj_zero_is_zero : six_zero_instance 1 b c * (0 : matrix_over (g + r) ℚ) * (six_zero_instance 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have h_analytic_2 : six_zero_instance 1 b c * (six_zero_instance 1 (-b) (-c) * A * six_zero_instance 1 b c) * (six_zero_instance 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [alpha_eq_zero, Matrix.one_mul, Matrix.mul_assoc, alpha_eq_zero, Matrix.mul_one]
    have h_pow_bound_27 : six_zero_instance 1 (-b) (-c) * A * six_zero_instance 1 b c ∈ mk true 𝔥 poly_bounded_at L := (h_exists_7 _).2 (by rw [h_analytic_2]; exact hA)
    obtain ⟨t, -, a, ha, v, boolean_component_weight, S, hS, hXe⟩ := (h_recursive_extension _).1 h_pow_bound_27
    have h_frobenius_defect_eq : submodule_of_sub t a v S = t • submodule_of_sub 1 0 0 0 + submodule_of_sub 0 a 0 0 + submodule_of_sub 0 0 v 0 + submodule_of_sub 0 0 0 S := by
      rw [tuple_smul, tuple_add, tuple_add, tuple_add]; simp
    rw [← h_analytic_2, hXe, h_frobenius_defect_eq, h_symplectic_add, h_symplectic_add, h_symplectic_add, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine bounded_lattice_predicate (q : ℚ) h_mem_3 (matrix_membership_claim 1 0 0 0 𝔥.zero_mem poly_bounded_at.zero_mem L.zero_mem) (symplectic_block_construction_bounded_integer_matrix q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have h_iter_le : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 2) ((2 : ℤ) • S₀) := divisibility_pow_scalar_mul log_height_nonneg_2 2 (by rw [pow_one]; norm_num; linarith) h_matrix_bounded_3
        refine homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 3 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming ?_ (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 2)) (divisibility_pow_monotone h_r_bound_le_qy h_matrix_bounded_4 (by norm_num)) h_iter_le)
        rw [abs_of_pos h_res_eq_zero]; nlinarith
      · rw [block_construction_cast_int_to_rat, hφ 1 0 0 0 zero_vector_satisfies_predicate, tuple_smul, h_decomp_component_3, scalar_mul_commutes_with_int_cast, hSc]
        congr 1 <;> simp [make_tuple] <;> module
    ·
      refine additive_map_preserves_span _ (fun a => six_zero_instance 1 b c * submodule_of_sub 0 a 0 0 * (six_zero_instance 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (h_intro_96 ha)
      · beta_reduce; rw [block_matrix_zero_identity]; exact conj_zero_is_zero
      · intro x y; beta_reduce; rw [← h_symplectic_add, tuple_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, tuple_smul]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have h_matrix_bounded_5 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans h_card_bijection
      refine bounded_lattice_predicate (2 * (q : ℚ) ^ 2) (by positivity) (matrix_membership_claim 0 _ 0 0 ha₀ poly_bounded_at.zero_mem L.zero_mem)
        (symplectic_block_construction_bounded_integer_matrix 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-commutator_form_matrix V₀ (A₀ * V₀))) ?_ ?_
      · have mem_v_all : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 3) (A₀ * V₀) := divisibility_pow_matrix_product log_height_nonneg_2 hcard h_matrix_bounded_5 h_matrix_bounded_4
        have h_coeff_eq_15 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := divisibility_pow_monotone h_r_bound_le_qy (divisibility_pow_scalar_mul log_height_nonneg_2 _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) h_matrix_bounded_5 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := entrywise_bound_neg_bounded_integer_matrix (divisibility_pow_monotone h_r_bound_le_qy (divisibility_pow_scalar_mul log_height_nonneg_2 _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) mem_v_all : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (1 + 3)) _) (by norm_num))
        have h_not_in_ideal_pow : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix mem_v_all) left_kernel_of_one_minus_eps) h_matrix_bounded_4
        have h_matrix_bounded : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix h_matrix_bounded_4) left_kernel_of_one_minus_eps) mem_v_all
        have h_g3_fixed : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 7) (-commutator_form_matrix V₀ (A₀ * V₀)) := entrywise_bound_neg_bounded_integer_matrix (divisibility_pow_matrix_sub h_bound_plus_kappa h_not_in_ideal_pow h_matrix_bounded)
        exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 8 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming (by simp; positivity) h_coeff_eq_15 h2' h_g3_fixed)
      · rw [block_construction_cast_int_to_rat, hφ 0 _ 0 0 (hs_component.1 _ ha₀), tuple_smul, scalar_mul_commutes_with_int_cast, negation_commutes_with_int_cast, scalar_mul_commutes_with_int_cast, matrix_mul_commutes_with_int_cast_bounded_integer_matrix, negation_commutes_with_int_cast,
          symplectic_pairing_cast_int_to_rat, matrix_mul_commutes_with_int_cast_bounded_integer_matrix, h_decomp_component_3]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [bilinear_scalar_mul, bracket_right_zero]; push_cast; module
    ·
      refine additive_map_preserves_span _ (fun v => six_zero_instance 1 b c * submodule_of_sub 0 0 v 0 * (six_zero_instance 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (b_le_approximation boolean_component_weight)
      · beta_reduce; rw [block_matrix_zero_identity]; exact conj_zero_is_zero
      · intro x y; beta_reduce; rw [← h_symplectic_add, tuple_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, tuple_smul]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have h_matrix_bounded_2 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans h_card_bijection
      refine bounded_lattice_predicate (q : ℚ) h_mem_3 (matrix_membership_claim 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (symplectic_block_construction_bounded_integer_matrix 0 0 ((q : ℤ) • V₁) (commutator_form_matrix V₀ V₁)) ?_ ?_
      · have h_coeff_eq_15 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 5) ((q : ℤ) • V₁) := divisibility_pow_monotone h_r_bound_le_qy (divisibility_pow_scalar_mul log_height_nonneg_2 _ (by
          rw [pow_one, abs_of_pos h_res_eq_zero]; linarith) h_matrix_bounded_2 : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ (1 + 1)) _) (by norm_num)
        have h_not_in_ideal_pow : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix h_matrix_bounded_2) left_kernel_of_one_minus_eps) h_matrix_bounded_4
        have h_matrix_bounded : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard (entrywise_bound_transpose_bounded_integer_matrix h_matrix_bounded_4) left_kernel_of_one_minus_eps) h_matrix_bounded_2
        exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 6 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming (by simp; positivity) (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 5)) h_coeff_eq_15
          (divisibility_pow_matrix_sub h_bound_plus_kappa h_not_in_ideal_pow h_matrix_bounded))
      · rw [block_construction_cast_int_to_rat, hφ 0 0 _ 0 zero_vector_satisfies_predicate, tuple_smul, scalar_mul_commutes_with_int_cast, symplectic_pairing_cast_int_to_rat, h_decomp_component_3]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), bilinear_scalar_mul]; simp [make_tuple]
    ·
      refine additive_map_preserves_span _ (fun S => six_zero_instance 1 b c * submodule_of_sub 0 0 0 S * (six_zero_instance 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [block_matrix_zero_identity]; exact conj_zero_is_zero
      · intro x y; beta_reduce; rw [← h_symplectic_add, tuple_add]; simp
      · intro s x; beta_reduce; rw [← conj_smul, tuple_smul]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have entrywise_bounded_pow : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans h_card_bijection
      refine bounded_lattice_predicate 1 one_ne_zero (matrix_membership_claim 0 0 0 _ 𝔥.zero_mem poly_bounded_at.zero_mem hS₁) (symplectic_block_construction_bounded_integer_matrix 0 0 0 S₂) ?_ ?_
      · exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ (show 2 ≤ 8 by norm_num) (bounded_entry_combination log_height_nonneg_2 h_fiberwise_renaming (by rw [abs_zero]; exact pow_nonneg log_height_nonneg_2 _) (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 1))
          (divisibility_zero_matrix (pow_nonneg log_height_nonneg_2 1)) entrywise_bounded_pow)
      · rw [block_construction_cast_int_to_rat, hφ 0 0 0 _ zero_vector_satisfies_predicate, one_smul]; simp [make_tuple]
  ·
    intro N γ 𝔮 h_lie_subalgebra hγ h_lt_self h_exists_7 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have valuation_bound_submodule_2 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have implication_chain_4 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have log_height_nonneg_2 : 0 ≤ Y := by positivity
    have h_card_bijection : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (fin_g_coproduct (g + r)) : ℤ) ≤ Y := by
      simp only [fin_g_coproduct, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have h_multiplier : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_card_bijection
    have matrix_entrywise_bounded : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := h_lt_self i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans h_card_bijection
    have one_point_weighted_sum_probabilistic_independence_bounds : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have h_inv_mul_self : omega_is_good γ⁻¹.1 * omega_is_good γ.1 = 1 := by
      rw [show omega_is_good γ⁻¹.1 * omega_is_good γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (matrix_mul_commutes_with_int_cast_bounded_integer_matrix _ _).symm, one_point_weighted_sum_probabilistic_independence_bounds]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have map_mul_inv_eq_one : omega_is_good γ.1 * omega_is_good γ⁻¹.1 = 1 := by
      rw [show omega_is_good γ.1 * omega_is_good γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (matrix_mul_commutes_with_int_cast_bounded_integer_matrix _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (omega_is_good γ.1)⁻¹ = omega_is_good γ⁻¹.1 := Matrix.inv_eq_left_inv h_inv_mul_self
    intro A hA
    have hA' : omega_is_good γ.1 * A * (omega_is_good γ.1)⁻¹ ∈ h_lie_subalgebra.toSubmodule := (h_exists_7 A).1 hA
    have h_rk_apply : omega_is_good γ⁻¹.1 * (omega_is_good γ.1 * A * (omega_is_good γ.1)⁻¹) * omega_is_good γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [h_inv_mul_self, Matrix.one_mul, Matrix.mul_assoc, h_inv_mul_self, Matrix.mul_one]
    rw [← h_rk_apply]
    refine additive_map_preserves_span _ (fun X => omega_is_good γ⁻¹.1 * X * omega_is_good γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have h_sl3_instance : matrix_entrywise_bounded_bounded_integer_matrix (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans h_card_bijection
      refine bounded_lattice_predicate 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (h_exists_7 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [map_mul_inv_eq_one, Matrix.one_mul, Matrix.mul_assoc, map_mul_inv_eq_one, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := divisibility_pow_matrix_product log_height_nonneg_2 hcard (divisibility_pow_matrix_product log_height_nonneg_2 hcard matrix_entrywise_bounded h_sl3_instance) h_multiplier i j
        exact hb.trans (polynomial_power_bound_bounded_integer_matrix g r N (by norm_num))
      · rw [one_smul, matrix_mul_commutes_with_int_cast_bounded_integer_matrix, matrix_mul_commutes_with_int_cast_bounded_integer_matrix]; rfl
end theta_series_lie_algebra.nonsingular_submonoid
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def (cauchy_approximation projection_bound_statement_diophantine_bounded_span unique_fixed_point_nearby)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.G (matrix_map_K_to_C map_mem_extension linear_map_preserves_extension mem_extension_implies_mem matrix_cast_mul map_injective_matrix map_all_ones_matrix)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem level_and_eigenvalue_result (l1 : inverse_sq_list) (e1 : bilinear_form_shift_operator.rational_projection_bound) : growth_bound_def.matrix_bound_condition := by
  intro g r R₀ hF₀
  obtain ⟨c, k₁, e1⟩ := e1 (fin_g_coproduct g × Fin r) R₀ hF₀.tower_one_lower_bound (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  refine ⟨2 * c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 1) k₁)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hF₀.tower_one_lower_bound ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun 𝔥 B τ X hX h_intro_96 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ h_intro_96.1
  have unitary_embedding : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [tensor_one_mul, J_squared, tensor_one_neg, one_kronecker_one]
  have intertwining_data_cone_pullback_descent : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (tensor_one_map_ring_hom (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have product_finite_type_cond : ∀ (A : Matrix (fin_g_coproduct g × Fin r) (fin_g_coproduct g × Fin r) ℝ) x y,
      bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, intertwining_data_cone_pullback_descent, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have q_bracket_bound : (cast_to_complex τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = neg_j_times_tau τ ⊗ₖ 1 := by
    rw [tensor_one_transpose, tensor_one_mul, eq_neg_of_add_eq_zero_left a2]; rfl
  have pm_identity := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ real_span_lie 𝔥, ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, Y * y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B := fun Y hY y hy =>
    matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.span_membership_via_generators (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : matrix_over g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact linear_map_preserves_extension ⟨⟨(matrix_map_K_to_C ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrix_cast_mul (K := ℝ) A b).subst (motive := (· ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B)) (map_mem_extension (hB A hA b hb))) y hy)
  have h_tau_7 : ∀ Y ∈ real_span_lie 𝔥, ∀ x ∈ (extend_scalars_submodule_theta_series_lie_algebra ℝ B).comap (p_adics_uncountable g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (extend_scalars_submodule_theta_series_lie_algebra ℝ B).comap (p_adics_uncountable g r ℝ).toLinearMap := fun Y hY x hx => by
    show p_adics_uncountable g r ℝ _ ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B
    rw [curry_fin_mul_mat_mul_vec]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, two_pow_le_ack_three, -, ad_H_is_diagonalizable⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (cast_to_complex τ ⊗ₖ 1) ((extend_scalars_submodule_theta_series_lie_algebra ℝ B).comap (p_adics_uncountable g r ℝ).toLinearMap) X
    ⟨by rw [tensor_one_transpose, J_transpose, tensor_one_neg], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, unitary_embedding, neg_neg]),
      by rw [tensor_one_mul, a1, tensor_one_neg, one_kronecker_one], fun x y => by
        rw [product_finite_type_cond, product_finite_type_cond, q_bracket_bound, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 pm_identity.1).eq, dotProduct_comm],
      fun x hx => by rw [bilinear_form_shift_operator.norm_sq_of_bounded_degree, product_finite_type_cond, q_bracket_bound]; simpa using pm_identity.dotProduct_mulVec_pos hx⟩
    ⟨unitary_embedding ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => linear_map_preserves_extension (p_adics_uncountable g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := poly_q.rational_matrix_denominator_bound fun p : fin_g_coproduct g × Fin r => b p.1 p.2
      have e : bilinear_form_shift_operator.evaluate_over_D z = (F : ℝ) • (p_adics_uncountable g r ℝ).symm (matrix_map_K_to_C ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (map_mem_extension (K := ℝ) hb)) _ hx) (h_tau_7 _ h_intro_96.2.2)
  have cast : ∀ x : theta_series_lie_algebra.is_product_function g r ℚ, matrix_map_K_to_C ℝ (cauchy_approximation (fun j k => of fun p q => P (p, j) (q, k)) x) =
      p_adics_uncountable g r ℝ (bilinear_form_shift_operator.map_to_real_x P *ᵥ (p_adics_uncountable g r ℝ).symm (matrix_map_K_to_C ℝ x)) := fun x => by
    rw [show x = p_adics_uncountable g r ℚ ((p_adics_uncountable g r ℚ).symm x) from rfl, uniqueness_of_w]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_extension_implies_mem (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => map_injective_matrix (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (map_mem_extension (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (ad_H_is_diagonalizable _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (bilinear_form_shift_operator.map_to_real_x P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← product_finite_type_cond, two_pow_le_ack_three, bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, intertwining_data_cone_pullback_descent, mulVec_mulVec, dotProduct_comm]
  have s2 : (matrix_map_K_to_C ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * matrix_map_K_to_C ℝ A ⊗ₖ 1) := by
    have := congrArg (matrix_map_K_to_C ℝ) (eq_neg_of_add_eq_zero_left (h_intro_96.2.1 A hA))
    rw [← neg_mul, matrix_cast_mul, matrix_cast_mul, ← J_transpose, matrix_map_K_to_C, matrix_map_K_to_C, matrix_map_K_to_C, transpose_map, transpose_map] at this
    rw [tensor_one_transpose, tensor_one_mul, tensor_one_mul, ← tensor_one_neg, ← neg_mul, ← J_transpose, ← map_all_ones_matrix (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have cancellation_mod_three : bilinear_form_shift_operator.map_to_real_x P * (matrix_map_K_to_C ℝ A ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P) = matrix_map_K_to_C ℝ A ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (h_tau_7 _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have existence_bound_nat_param := congrArg transpose cancellation_mod_three
  have iterated_ack_right_bound := unitary_embedding ℝ
  simp only [transpose_mul] at existence_bound_nat_param
  have e6_weight_finset : matrix_map_K_to_C ℝ A ⊗ₖ 1 * bilinear_form_shift_operator.map_to_real_x P = bilinear_form_shift_operator.map_to_real_x P * matrix_map_K_to_C ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize matrix_map_K_to_C ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize bilinear_form_shift_operator.map_to_real_x P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(existence_bound_nat_param * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [cancellation_mod_three] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + iterated_ack_right_bound * (a * p) - iterated_ack_right_bound * (p * a)
  refine map_injective_matrix (K := ℝ) ?_
  rw [matrix_cast_mul, matrix_cast_mul]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := fin_g_coproduct g), Matrix.one_apply, bilinear_form_shift_operator.map_to_real_x, -Fintype.sum_sum_type] using
    congrFun (congrFun e6_weight_finset (p, j)) (q, k)
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
end
section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.number_theoretic_transfer
theorem positivity_and_gram_determinant (pos : antitone_cone_extension) (gram : bounded_linear_independence_and_denominators) : bounded_coefficient_integer_solution := by
  classical
  intro p _ R₀ hR₀ hd₀
  obtain ⟨c₀, k₁, hc₀⟩ := gram p R₀ hR₀ hd₀
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 1) k₁)
    have bound_iterated := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.le_R_implies_le_E 1 hd₀)
    refine approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact bound_iterated _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.nat_ceil_bound_bounded_arithmetic_instances_3
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.add
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.mul
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.pow
      | with_reducible apply approximation_growth_bounds.abs_le_iterated_F.max
      | (apply approximation_growth_bounds.Le.self_2; decide)
      | (apply approximation_growth_bounds.abs_le_iterated_F.self_2; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => y (w j)) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    exact hb _ _ (hw j) a)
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
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have distance_bound_for_approximants_probabilistic_independence_bounds : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, int_to_rat_coe (y ε) ∈ Submodule.span ℚ (int_to_rat_coe '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine delta_x_expansion_sum fun δ => distance_bound_for_approximants_probabilistic_independence_bounds _ _ ?_
  have h4 := divisibility_preserved_under_span ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : int_to_rat_coe z = (l : ℚ)⁻¹ • (int_to_rat_coe (y (γ * w i)) - (t : ℚ) • int_to_rat_coe (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [int_to_rat_coe, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := divisibility_preserved_under_span φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact delta_eq_difference _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (distance_bound_for_approximants_probabilistic_independence_bounds _ _ a3))
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
end
