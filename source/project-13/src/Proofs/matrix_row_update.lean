import Proofs.sieve_embedding_height_aliases
import Proofs.gaussian_moment_bounds_2
import Proofs.sup_convolution_lattice

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

namespace top_bot_combination_bound

variable {p : ℕ} [Fact p.Prime]

theorem matrix_property_preserved {𝒜 σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : witt_vector_over_Zp p) {M : Matrix σ 𝒜 (witt_vector_over_Zp p)}
    (hM : matrix_submodule_retraction M) :
    matrix_submodule_retraction (matrix_row_update_add top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold matrix_submodule_retraction at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun γ => g γ + ∑ β, if bot β =
      γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrix_row_update_add, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum,
        apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

theorem matrix_of_commutes_with_gluing {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (f : R →+* witt_vector_over_Zp p)
    (top bot : B → σ) (c : R) (w : σ → 𝒜 → R) :
    (Matrix.of fun α l => f (extend_weight_by_correction top bot (fun _ => c) w α l)) =
      matrix_row_update_add top bot (f c) (Matrix.of fun α l => f (w α l)) := by
  ext α l
  simp [extend_weight_by_correction, matrix_row_update_add, map_add, map_sum, apply_ite f, map_mul]

end top_bot_combination_bound

theorem prop_chain_d_result_sieve_bilinear_intersection_axioms : prop_chain_d_sieve_bilinear_intersection_axioms := by
  intro h_intro_45 h_approx_update h_nonvanishing_frame A n S 𝒜 σ _ _ _ _ B _ Z w a top bot k R H N z C s e p m X T μ hinj hint hμ
      hsN hH hX hT hrep
  refine (h_intro_45 S).mono ((h_intro_45 S).and hrep (h_nonvanishing_frame S C s X T hsN hH hX hT)) le_rfl ?_
  rintro P hP ⟨⟨hfr, boolean_component_weight⟩, h_witness_36, hunit, h_main_bound_2⟩
  have base_change_fiber_2 : matrix_submodule_retraction (matrix_row_update_add top bot (P.2 s) (Matrix.of fun α l => P.2 (w α l))) :=
    top_bot_combination_bound.matrix_property_preserved hinj _ hfr
  have base_change_fiber : polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot (fun _ => s) w) := by
    unfold polynomial_vanishes_on_weight_matrix
    rw [top_bot_combination_bound.matrix_of_commutes_with_gluing]
    exact base_change_fiber_2
  refine ⟨base_change_fiber, fun E hE => ?_⟩
  have hU := hE.1
  have cont := S.cont P hP
  set M : Matrix σ 𝒜 (witt_vector_over_Zp P.1) := Matrix.of fun α l => P.2 (w α l) with hM
  set y : Fin k → (A.project_x P).M.F := fun v =>
      S.ξ P.1 E (matrix_row_update_add top bot ((N v : ℤ) : witt_vector_over_Zp P.1) M) a with h_y_def_5
  set Y := S.ξ P.1 E (matrix_row_update_add top bot (P.2 s) M) a with h_y_def_3
  have hy : ∀ v, S.scaled_y0 (extend_weight_by_correction top bot (fun _ => (N v : A.computable_with_exp_bound)) w) a P E = y v := fun v => by
    simp only [h_y_def_5, algebraic_cocycle_data.scaled_y0, top_bot_combination_bound.matrix_of_commutes_with_gluing, map_intCast, hM]
  have hY : S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) a P E = Y := by
    simp only [h_y_def_3, algebraic_cocycle_data.scaled_y0, top_bot_combination_bound.matrix_of_commutes_with_gluing, hM]
  have reindexed_eq : S.scaled_y0 (extend_weight_by_correction top bot (fun _ => s) w) ((k : ℝ≥0) • a) P E = (k : ℝ≥0) • Y := by
    simp only [h_y_def_3, algebraic_cocycle_data.scaled_y0, top_bot_combination_bound.matrix_of_commutes_with_gluing, hM]
    exact cont.construct_jacket_instance.smul _ _ _ _ hU base_change_fiber_2
  set r := weighted_distance S a 0 with h_r_def
  have h_sep : norm_from_origin Y = r := hY ▸ ((h_approx_update S P _ E hP base_change_fiber hU).metric a a).2.1
  have hny : ∀ v, norm_from_origin (y v) = r := fun v => hy v ▸ ((h_approx_update S P _ E hP (boolean_component_weight v).1 hU).metric a a).2.1
  have quadratic_form_real_part_nonnegativity : norm_from_origin (S.ξ P.1 E M a) = r := ((h_approx_update S P w E hP hfr hU).metric a a).2.1
  have hu : ∀ v, dist (A.fiber_map_x P (z v)) (y v) ≤ e := fun v => hy v ▸ (boolean_component_weight v).2 E hE
  have h_injective_3 : Function.Injective fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1) :=
      row_ops_weighted_comb.zmod_to_algebraic_closure_injective.comp h_witness_36
  have realized_L_lipschitz := (dist_and_weight_bound (A.project_x P).mass P.1 h_injective_3 (fun v => A.fiber_map_x P (z v)) y (constant_term_to_one_point (P.2 s))).1
  have coordinate_norm_bound_cocycle_weight_and_analytic_approximation := (dist_and_weight_bound (A.project_x P).mass P.1 h_injective_3 y y (constant_term_to_one_point (P.2 s))).2
  set h := mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) y (constant_term_to_one_point (P.2 s)) with hh
  have h_separation := cont.def_X E M a top bot k N y (P.2 s) hU hfr hinj hint h_witness_36 hunit
  have hd : ∀ v, dist (y v) (S.ξ P.1 E (matrix_row_update_add top bot (N v : witt_vector_over_Zp P.1) M) a) = 0 :=
      fun v => dist_self _
  simp only [hd, sub_zero, quadratic_form_real_part_nonnegativity, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h_separation
  have hip : k * r ^ 2 - μ ≤ inner_product_form h Y := by nlinarith
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have aux_result : norm_from_origin h ≤ k * r := coordinate_norm_bound_cocycle_weight_and_analytic_approximation.trans_eq (by simp [hny])
  have h_integrable_3 : dist h ((k : ℝ≥0) • Y) ≤ √(2 * k * μ) := by
    apply Real.le_sqrt_of_sq_le
    rw [normed_smul_metric_space.dist_sq_formula_geodesic_square_embedding, normed_smul_metric_space.norm_smul_normed_cone_structure, normed_smul_metric_space.bregman_smul_right, h_sep, NNReal.coe_natCast]
    have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 h) aux_result 2
    nlinarith
  have hsum : ∑ v, dist (A.fiber_map_x P (z v)) (y v) ≤ k * e :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  rw [reindexed_eq]
  calc dist (A.fiber_map_x P (C.ef s)) ((k : ℝ≥0) • Y)
      ≤ dist (A.fiber_map_x P (C.ef s)) (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v))
          (constant_term_to_one_point (P.2 s))) +
        dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => A.fiber_map_x P (z v))
            (constant_term_to_one_point (P.2 s))) h +
        dist h ((k : ℝ≥0) • Y) := dist_triangle4 _ _ _ _
    _ ≤ k * e + √(4 * (k * R) * S.η) + √(2 * k * μ) := by linarith

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

end

end

section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.matrix_update_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.E.ultrafilter_data (separates_points_by_algebra_maps)

theorem field_elem_zero {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} (h : module_map_teichmuller.sub_equiv_mapped_inductive y) : y.step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, h]
  exact integral_id_gaussianReal

theorem max_abs_shift_bound {A : ℝ} (hA : 0 < A) (t : ℝ) : max (|t| - A) 0 ^ 2 ≤ t ^ 4 / A ^ 2 := by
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

theorem gaussian_approximation_error {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} (h : module_map_teichmuller.sub_equiv_mapped_inductive y) {A : ℝ≥0}
    (hA : 0 < A) :
    dist (y.is_unit_dilation A) y ≤ 2 * norm_from_origin y ^ 2 / A := by
  have hA' : (0 : ℝ) < A := hA
  have sq := step_function_structure_entropy_decomposition_determinant.clamp_operator_dist_sq A y
  rw [show y.C_measure_equals = _ from h, module_map_teichmuller.height_bound_system.gaussian_scaling_gaussian_moments_2 (norm_from_origin y),
    integral_map (by fun_prop) (by fun_prop)] at sq
  have bound : ∫ z, max (|norm_from_origin y * z| - A) 0 ^ 2 ∂gaussianReal 0 1 ≤ ∫ z,
      norm_from_origin y ^ 4 / A ^ 2 * z ^ 4 ∂gaussianReal 0 1 :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      ((integrable_zpow_gaussian 4).const_mul _) (Filter.Eventually.of_forall fun z => by
        have := max_abs_shift_bound hA' (norm_from_origin y * z)
        calc _ ≤ _ := this
          _ = _ := by ring)
  have four : ∫ z, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := gaussian_even_moment_formula 2
    norm_num [Nat.doubleFactorial] at this
    exact this
  rw [integral_const_mul, four] at bound
  rw [dist_comm]
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [sq]
  calc _ ≤ norm_from_origin y ^ 4 / A ^ 2 * 3 := bound
    _ ≤ 4 * norm_from_origin y ^ 4 / A ^ 2 := by
      have : 0 ≤ norm_from_origin y ^ 4 := by positivity
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (2 * norm_from_origin y ^ 2 / A) ^ 2 := by ring

theorem linear_indep_update_add_smul {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι]
    [DecidableEq ι] {v : ι → V} (boolean_component_weight : LinearIndependent K v) {i j : ι} (hij : i ≠ j) (c : K) :
    LinearIndependent K (Function.update v i (v i + c • v j)) := by
  rw [Fintype.linearIndependent_iff] at boolean_component_weight ⊢
  intro g hg
  have sum : ∀ u : ι → K, ∑ k, u k • Function.update v i (v i + c • v j) k = ∑ k,
      u k • v k + (u i * c) • v j := by
    intro u
    have : ∀ k, u k • Function.update v i (v i + c • v j) k = u k • v k + if k =
        i then (u i * c) • v j else 0 := by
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

theorem row_update_preserves_unimodularity {p : ℕ} [Fact p.Prime] {𝒜 σ : Type} [Fintype σ] [DecidableEq σ]
    {M : Matrix σ 𝒜 (witt_vector_over_Zp p)} (h : matrix_submodule_retraction M) {α γ : σ} (kernel_nonzero : α ≠ γ) (χ : witt_vector_over_Zp p) :
    matrix_submodule_retraction (M.updateRow α (M α + χ • M γ)) := by
  unfold matrix_submodule_retraction at h ⊢
  have e : (fun a l => ((M.updateRow α (M α + χ • M γ)) a l).coeff 0) =
      Function.update (fun a l => (M a l).coeff 0) α
        ((fun l => (M α l).coeff 0) + χ.coeff 0 • fun l => (M γ l).coeff 0) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [Matrix.updateRow_apply, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [Matrix.updateRow_apply, ha]
  rw [e]
  exact linear_indep_update_add_smul h kernel_nonzero _

theorem recursive_map_at_bot {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hs : separates_points_by_algebra_maps top bot)
    (c : B → R) (w : σ → 𝒜 → R) (b : B) : extend_weight_by_correction top bot c w (bot b) = w (bot b) := by
  funext l
  simp [extend_weight_by_correction, hs.2]

theorem recursive_map_insert_step {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] [DecidableEq B]
    {top bot : B → σ} (hs : separates_points_by_algebra_maps top bot) (c : B → R) (w : σ → 𝒜 → R) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    extend_weight_by_correction top bot (fun β => if β ∈ insert b s then c β else 0) w =
      Function.update (extend_weight_by_correction top bot (fun β => if β ∈ s then c β else 0) w) (top b)
        (extend_weight_by_correction top bot (fun β => if β ∈ s then c β else 0) w (top b) + c b • w (bot b)) := by
  funext α l
  by_cases hα : α = top b
  · subst hα
    simp [extend_weight_by_correction, hs.1.eq_iff, hb]
  · rw [Function.update_of_ne hα]
    simp only [extend_weight_by_correction]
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
  have : inner_product_of_up_maps_formula σ n S.κ y x = inner_product_of_up_maps_formula σ n S.κ x y := by
    unfold inner_product_of_up_maps_formula
    by_cases h : y.1 = x.1
    · simp [h, min_comm]
    · simp [h, Ne.symm h]
  rw [this]
  ring

theorem quadratic_form_expansion_matrix_update_approximation (S : algebraic_cocycle_data A n) (a b : σ × Fin n → ℝ) :
    atom_collection S (fun x => a x - b x) (fun x => a x - b x) = atom_collection S a a + atom_collection S b b - 2 * atom_collection S a b := by
  have h : atom_collection S (fun x => a x - b x) (fun x => a x - b x) =
      atom_collection S a a - atom_collection S a b - atom_collection S b a + atom_collection S b b := by
    simp only [atom_collection, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, symmetric_matrix_update_approximation S b a]
  ring

end zeta_distance_bilinear_bounds

theorem _root_.bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.root_prop_alias_c_result : embedding_exists_alias := by
  intro A n S P 𝒜 σ _ _ _ _ w E hP hw hU
  have C := (S.cont P hP).construct_jacket_instance
  have hip : ∀ a b, inner_product_form (S.scaled_y0 w a P E) (S.scaled_y0 w b P E) = atom_collection S (fun x => (a x : ℝ)) fun x =>
      (b x : ℝ) :=
    fun a b => C.gram E _ a b hU hw
  have hn : ∀ a, norm_from_origin (S.scaled_y0 w a P E) = weighted_distance S a 0 := by
    intro a
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x
      simp
    rw [weighted_distance, h0, ← hip, dist_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
  have hnormal : ∀ a, module_map_teichmuller.sub_equiv_mapped_inductive (S.scaled_y0 w a P E) := fun a => C.normal E _ a hU hw
  refine ⟨fun a b => ⟨?_, hn a, field_elem_zero (hnormal a), hip a b⟩, ?_, ?_, ?_, ?_⟩
  · rw [weighted_distance, quadratic_form_expansion_matrix_update_approximation, ← hip, ← hip, ← hip, dist_self_eq_norm_sq, dist_self_eq_norm_sq, ← dist_sq_formula_geodesic_square_embedding, Real.sqrt_sq dist_nonneg]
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
    have key : ∀ s : Finset B, polynomial_vanishes_on_weight_matrix P (extend_weight_by_correction top bot (fun β => if β ∈ s then c β else 0) w) ∧
        ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, tag_of (fun j => a (top β, j)) l ≤
            tag_of (fun j => a (bot β, j)) l) →
          S.scaled_y0 (extend_weight_by_correction top bot (fun β => if β ∈ s then c β else 0) w) a P E = S.scaled_y0 w a P E := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : extend_weight_by_correction top bot (fun β => if β ∈ (∅ : Finset B) then c β else 0) w = w := by
          funext α l
          simp [extend_weight_by_correction]
        rw [e]
        exact ⟨hw, fun _ _ => rfl⟩
      | insert b s hb ih =>
        obtain ⟨frame, weighted_finsupp_set⟩ := ih
        set w₀ := extend_weight_by_correction top bot (fun β => if β ∈ s then c β else 0) w with hw₀
        have kernel_nonzero : top b ≠ bot b := hs.2 b b
        have mat : (Matrix.of fun α l =>
            P.2 (extend_weight_by_correction top bot (fun β => if β ∈ insert b s then c β else 0) w α l)) =
            (Matrix.of fun α l => P.2 (w₀ α l)).updateRow (top b)
              ((Matrix.of fun α l => P.2 (w₀ α l)) (top b) +
                (((P.1 : ℕ) : witt_vector_over_Zp P.1) ^ 0 * P.2 (c b)) • (Matrix.of fun α l => P.2 (w₀ α l))
                    (bot b)) := by
          rw [recursive_map_insert_step hs c w hb]
          ext α l
          by_cases hα : α = top b
          · subst hα
            simp [Matrix.updateRow_apply, hw₀, recursive_map_at_bot hs]
          · simp [Matrix.updateRow_apply, hα, hw₀]
        refine ⟨?_, fun a cond => ?_⟩
        · unfold polynomial_vanishes_on_weight_matrix
          rw [mat]
          exact row_update_preserves_unimodularity frame kernel_nonzero _
        · rw [← weighted_finsupp_set a cond, algebraic_cocycle_data.scaled_y0, algebraic_cocycle_data.scaled_y0, mat]
          rcases cond b with h0 | hl
          · simp [h0]
          · exact C.shear_map E _ a (top b) (bot b) 0 _ kernel_nonzero hU frame fun m => by simpa using hl m
    have e : extend_weight_by_correction top bot (fun β => if β ∈ (Finset.univ : Finset B) then c β else 0) w =
        extend_weight_by_correction top bot c w := by
      simp
    rw [← e]
    exact key Finset.univ
  · intro a x hx
    rw [← hn a]
    exact gaussian_approximation_error (hnormal a) hx

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.matrix_update_approximation

end

end
