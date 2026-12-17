import Proofs.bounded_cocycle_span
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open MvPolynomial (eval)
variable {g : ℕ}

theorem bound_mul_matrix_product {l m n R : Type} [Fintype m] [NormedRing R] {P Q : ℝ} {A : Matrix l m R} {B : Matrix m n R}
    (hA : shift_le_out P A) (hB : shift_le_out Q B) : shift_le_out (Fintype.card m * (P * Q)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun k _ => ?_).trans_eq ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k)))
  · rw [nsmul_eq_mul, Finset.card_univ]

theorem bound_matrix_monotone {m n R : Type} [Norm R] {P Q : ℝ} {A : Matrix m n R} (hA : shift_le_out P A) (h : P ≤ Q) : shift_le_out Q A :=
  fun i j => (hA i j).trans h

theorem bound_mul_gamma_product {B : ℝ} {γ : multiplicative_submultiplicative g} (h : shift_le_out B γ.1) (h' : shift_le_out B (γ⁻¹).1) : shift_le_out (B ^ 2) (kronecker_conjugation_matrix γ) := fun i j => by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i.1 j.1)))

theorem submodule_chain_stabilizes {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U : ℕ → Submodule ℝ V)
    (h : ∀ k, U k ≤ U (k + 1)) : ∃ k ≤ Module.finrank ℝ V, U (k + 1) ≤ U k := by
  by_contra hn
  have : ∀ k ≤ Module.finrank ℝ V + 1, k ≤ Module.finrank ℝ (U k) := fun k hk => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (h k) fun h' => hn ⟨k, by omega, h'⟩)))
  have h1 := this _ le_rfl
  have h2 := Submodule.finrank_le (U (Module.finrank ℝ V + 1))
  omega

theorem scaled_sum_in_span : ring_homomorphism_properties_imply_lattice_extension := by
  intro to_function g
  obtain ⟨hmul, house_one_le_one_house_function_and_theta_polynomials, -⟩ := to_function g
  set N := Fintype.card (fin_g_coproduct g × fin_g_coproduct g) with hN
  refine ⟨Module.finrank ℝ (indexed_function g ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : shift_le_out 1 (1 : indexed_function g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* multiplicative_submultiplicative g, (∀ a ∈ A, shift_le_out B (τ a).1 ∧ shift_le_out B (τ a)⁻¹.1) → ∀ k γ, sub_module_closure_inductive A k γ →
        shift_le_out (B ^ ((N + 2) * k)) (kronecker_conjugation_matrix (τ γ)) ∧ shift_le_out (B ^ ((N + 2) * k)) (kronecker_conjugation_matrix (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, h_witness_60, rfl⟩
      suffices h : shift_le_out (B ^ ((N + 2) * L.length)) (kronecker_conjugation_matrix (τ L.prod)) ∧ shift_le_out (B ^ ((N + 2) * L.length)) (kronecker_conjugation_matrix (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨bound_matrix_monotone h.1 this, bound_matrix_monotone h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [house_one_le_one_house_function_and_theta_polynomials] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_witness_60 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_witness_60 δ List.mem_cons_self)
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
  obtain ⟨κ, a, -, exists_integer_valued_element_sharing_kernel, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // sub_module_closure_inductive A k γ} => int_to_real_matrix (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => equiv_gamma_in_lie_algebra _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (exists_integer_valued_element_sharing_kernel.symm.le (cubic_diophantine_bound_for_helper_fn γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer
