import Proofs.sieve_height_bounds
import Proofs.gaussian_moment_bounds
import Proofs.sup_convolution_approximation

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.embedding_exists
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E.sieve_parameter_context (good_element_structure_valuation_integral_closure_convergence)

theorem vanishing_on_isotropic {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} (h : module_map_teichmuller.sub_equiv_mapped_inductive y) : y.step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, h]
  exact integral_id_gaussianReal

theorem max_abs_minus_rho_sq_bound {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have e : t ^ 4 = |t| ^ 2 * |t| ^ 2 := by rw [sq_abs]; ring
  rcases le_total (|t| - A) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ t ^ 4 := by positivity
    nlinarith
  · rw [max_eq_left h, e]
    have h₁ : (|t| - A) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ h (by linarith) 2
    have h₂ : A ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hA.le (by linarith) 2
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem gaussian_quantile_distance_bound {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} (h : module_map_teichmuller.sub_equiv_mapped_inductive y) {A : ℝ≥0} (hA : 0 < A) :
    dist (y.is_rat_trunc A) y ≤ 2 * p_adic_norm_formula y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared A y
  rw [show y.measure_m_equals_opaque_constant = _ from h, module_map_teichmuller.height_bound_system.gaussian_scaling_gaussian_moments_3 (p_adic_norm_formula y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|p_adic_norm_formula y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z, p_adic_norm_formula y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((monomial_integrable_gaussian 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := max_abs_minus_rho_sq_bound hA' (p_adic_norm_formula y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gaussian_even_moment 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ p_adic_norm_formula y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * p_adic_norm_formula y ^ 4 / A ^ 2 := by
      have : 0 ≤ p_adic_norm_formula y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * p_adic_norm_formula y ^ 2 / A) ^ 2 := by ring


theorem linear_indep_update_by_add {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    [DecidableEq ι] {v : ι → V} (boolean_component_weight : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at boolean_component_weight ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k, u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k = i then (u i * c) • v j else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp [smul_add, mul_smul]
      · simp [hk]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum] at hg
  have hg' : ∑ k, ((g + Pi.single j (g i * c) : ι → K)) k • v k = 0 := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hg
  have hi := boolean_component_weight _ hg' i
  simp only [Pi.add_apply, Pi.single_apply, hij, ite_false, add_zero] at hi
  intro k
  have hk := boolean_component_weight _ hg' k
  by_cases hkj : k = j
  · subst hkj
    simpa [hi] using hk
  · simpa [Pi.single_apply, hkj] using hk

theorem row_update_preserves_condition {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (witt_vector_over_Zp p)} (h : matrix_factorization_of_submodule M) {α γ : σ} (kernel_nonzero : α ≠ γ) (χ : witt_vector_over_Zp p) :
    matrix_factorization_of_submodule (M.updateRow α (M α + χ • M γ)) := by
  unfold matrix_factorization_of_submodule at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linear_indep_update_by_add h kernel_nonzero _

theorem at_bot_evaluates_to_w {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ} (hs : good_element_structure_valuation_integral_closure_convergence top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : modified_weights top bot c w (bot b) = w (bot b) := by
  funext l
  simp [modified_weights, hs.2]

theorem insert_step {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : good_element_structure_valuation_integral_closure_convergence top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B} (hb : b ∉ s) :
    modified_weights top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (modified_weights top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (modified_weights top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [modified_weights, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [modified_weights]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · have : β ≠ b := fun e => hα (e ▸ hβ.symm)
      simp [hβ, this]
    · simp [hβ]

section zeta_distance_bilinear_bounds
variable {A : masking_structure} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem symmetric_matrix_update_approximation (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ) : atom_collection S a b = atom_collection S b a := by
  unfold atom_collection
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : inner_product_of_Z_up σ n S.κ y x = inner_product_of_Z_up σ n S.κ x y := by
    unfold inner_product_of_Z_up
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem quadratic_form_polarization (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ) :
    atom_collection S (fun x => a x - b x) (fun x => a x - b x) = atom_collection S a a + atom_collection S b b - 2 * atom_collection S a b := by
  have h : atom_collection S (fun x => a x - b x) (fun x => a x - b x) = atom_collection S a a - atom_collection S a b - atom_collection S b a + atom_collection S b b := by
    simp only [atom_collection, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, symmetric_matrix_update_approximation S b a]
  ring

end zeta_distance_bilinear_bounds

theorem _root_.bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.embedding_exists_unconditionally : embedding_exists_alias := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).derivation_orbit_set
  have hip : ∀ a b, fin_sum_inclusion (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = atom_collection S (fun x => (a x : ℝ)) fun x => (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, p_adic_norm_formula (S.scaled_y0 w a P E) = h_mu_property S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [h_mu_property, h0, ← hip, norm_sq_eq_sq_norm, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  have hnormal : ∀ a, module_map_teichmuller.sub_equiv_mapped_inductive (S.scaled_y0 w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, vanishing_on_isotropic (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [h_mu_property, quadratic_form_polarization, ← hip, ← hip, ← hip, norm_sq_eq_sq_norm, norm_sq_eq_sq_norm, ← dist_sq_expansion_normed_cone_structure, Real.sqrt_sq dist_nonneg]
  · intro a h hh
    rw [algebraic_cocycle_data.scaled_y0, C.r_equivariance_under_sl2z E _ a h hU hw]
    congr 1
    funext α
    exact hh α
  · intro τ _ f a b hf hab house_zero_eq_zero_house_function_and_theta_polynomials
    refine ⟨hw.comp f hf, ?_⟩
    have e := C.sub E _ ⟨f, hf⟩ a hU hw house_zero_eq_zero_house_function_and_theta_polynomials
    rw [algebraic_cocycle_data.scaled_y0, algebraic_cocycle_data.scaled_y0, e]
    congr 1
    funext q
    exact hab q.1 q.2
  · intro B _ top bot c hs
    classical
    have key : ∀ s : Finset B, cone_relation P (modified_weights top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤ tag_of (fun j => a (bot β, j)) l) →
          S.scaled_y0 (modified_weights top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.scaled_y0 w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : modified_weights top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [modified_weights]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, special_mu_set⟩ := ih
        set w₀ := modified_weights top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have kernel_nonzero : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l => P.2 (modified_weights top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : witt_vector_over_Zp P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l)) (bot b)) := by
          rw [insert_step hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, at_bot_evaluates_to_w hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold cone_relation
          rw [mat]
          exact row_update_preserves_condition frame kernel_nonzero _
        · rw [← special_mu_set a cond, algebraic_cocycle_data.scaled_y0, algebraic_cocycle_data.scaled_y0, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.apply_equiv_x E _ a (top b) (bot b) 0 _ kernel_nonzero hU frame fun m => by simpa using hl m
    have e : modified_weights top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w = modified_weights top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact gaussian_quantile_distance_bound (hnormal a) hx

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.embedding_exists
