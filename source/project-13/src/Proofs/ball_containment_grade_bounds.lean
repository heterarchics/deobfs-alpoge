import Proofs.poly_variable_generators

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

namespace ball_containment_grade_bounds

variable {σ : Type}

theorem height_le_mono (hL : polynomial_l1_norm_height) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  (hL σ σ g g' P 0).1 h hP

theorem height_variable_polynomial_height_bounds_3 (hL : polynomial_l1_norm_height) (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem valuation_mul_mem (hL : polynomial_l1_norm_height) {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g' Q) : main_estimates_and_descent (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, hmul, -⟩ := hL σ σ g g' P Q
  exact hmul hP hQ

theorem height_bound_pow (hL : polynomial_l1_norm_height) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (k : ℕ) :
    main_estimates_and_descent (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, house_pow_le_pow_house, -⟩ := hL σ σ g 0 P 0
  exact house_pow_le_pow_house hP k

theorem prod_polynomial_norm_height_bounds {τ : Type} (hL : polynomial_l1_norm_height) (t : Finset τ) (F : τ → MvPolynomial σ ℤ)
    {n : ℕ} (ht : t.card ≤ n) (hF : ∀ i ∈ t, main_estimates_and_descent 1 (F i)) : main_estimates_and_descent n (∏ i ∈ t, F i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, homogeneous_submodule_as_span, -⟩ := hL σ τ 1 1 0 0
  have h := (homogeneous_submodule_as_span t F hF).2
  rw [mul_one] at h
  exact height_le_mono hL ht h

theorem truncated_lemma {s r D T y g : ℕ} (h : s + r + D + T ≤ g) :
    D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ (g + 2) ^ 4 := by
  have hT : T - 2 * y - 1 ≤ T := by omega
  calc D * (s + r) + (T - 2 * y - 1) * (s + r) ≤ D * (s + r) + T * (s + r) := by gcongr
    _ = (D + T) * (s + r) := by ring
    _ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

end ball_containment_grade_bounds

open ball_containment_grade_bounds in
theorem parameter_valuation_bound_witt_vector_valuation_filtration_3_2 : ball_containment_grade_bounds := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f
  obtain ⟨-, -, hg⟩ := hS
  have hc : main_estimates_and_descent (s + r) (∏ l, single_entry_row (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) l) :=
    prod_polynomial_norm_height_bounds hL Finset.univ _ (by simp) fun l _ => height_variable_polynomial_height_bounds_3 hL _
  have hd : main_estimates_and_descent (s + r)
      (∏ i : Fin (s + r) with j.val ≤ i.val, pair_generator (γ := 𝓛.γ) (s := s) (r := r) j f (i, i)) :=
    prod_polynomial_norm_height_bounds hL _ _ ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)) fun i _ => by
      simp only [pair_generator, le_refl, ↓reduceIte]
      exact height_variable_polynomial_height_bounds_3 hL _
  unfold diagonal_product_polynomial
  exact height_le_mono hL (truncated_lemma (s := s) (r := r) (D := D) (T := T) (y := P.y j) (by omega))
    (valuation_mul_mem hL (height_bound_pow hL hc D) (height_bound_pow hL hd _))

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

theorem final_valuation_bound_conclusion : integrality_propagation_hypothesis := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs pred_trace hra hl hi multi_index_state_construction hcol cl_plus_aj_bound
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (pred_trace j f q)
  · rcases o with _ | j
    · exact hF _ _ (multi_index_state_construction f)
    · exact hF _ _ (cl_plus_aj_bound j f)

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

private theorem product_power_split {R ι : Type} [CommRing R] [Fintype ι] (F : ι → R)
    (N : ℕ) (k : ι → ℕ) (hk : ∀ i, k i ≤ N) :
    (∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i = ∏ i, F i ^ N := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (hk i)]

theorem product_power_cancellation_witt_vector_valuation_filtration_3_3 : product_power_cancellation_witt_vector_valuation_filtration_3_2 := by
  intro R _ ι _ F N k E a hk hE
  calc E * (a * ∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i
      = a * (E * ((∏ i, F i ^ (N - k i)) * ∏ i, F i ^ k i)) := by ring
    _ = a := by rw [product_power_split F N k hk, hE, mul_one]

end bounded_height_framework.witt_vector_valuation_filtration

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding polynomial_variable_generators

namespace eval_polynomial_commute

theorem height_matrix_entry {s r : ℕ} {φ γ R : Type} [CommRing R] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (c : γ → R)
    (x : variable_index_type_polynomial_variable_generators s r φ → R) (z : elimination_variables s r φ R)
    (hν : ∀ l k, z.ν l k = eval_split_vars_hom c x (var_generator l k)) (j : ℕ) (l : Fin s ⊕ Fin r)
    (k : Fin (s + r)) :
    eval_split_vars_hom c x (P.param_matrix (variable_bundle (γ := γ)) j l k) = P.param_matrix z j l k := by
  unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
  split_ifs <;> simp [variable_bundle, hν]

end eval_polynomial_commute

theorem structural_result : eval_polynomial_commute := by
  intro s r φ γ R _ P c x z hν
  refine ⟨eval_polynomial_commute.height_matrix_entry P c x z hν, fun j => ?_⟩
  rw [determinant_polynomial_polynomial_variable_generators, RingHom.map_det]
  congr 1
  ext a b
  simp [eval_polynomial_commute.height_matrix_entry P c x z hν]

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices polynomial_variable_generators
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace polynomial_subst_rename_commute

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

abbrev choose_witness : (γ ⊕ Fin s) ⊕ Fin r → γ ⊕ variable_index_type_polynomial_variable_generators s r φ :=
  Sum.elim (Sum.elim Sum.inl fun a => .inr (.inl (.inl a))) fun b => .inr (.inl (.inr b))

theorem subst_add_x (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p + q) = subst c p + subst c q :=
  map_add _ p q

theorem subst_mul_x (c : γ → R) (p q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    subst c (p * q) = subst c p * subst c q :=
  map_mul _ p q

theorem eval_subst_eq_mvpoly_eval (c : γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => eval_split_vars_hom c x (single_entry_row l)) (subst c P) =
      eval_split_vars_hom c x (rename choose_witness (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, eval_split_vars_hom]
  | add p q hp hq => simp only [subst_add_x, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [subst_mul_x, map_mul, hp]
    congr 1
    rcases v with g | l | l <;> simp [subst, eval_split_vars_hom, single_entry_row, choose_witness]

theorem pderiv_subst_rename_commute (c : γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (j : Fin r)
    (P : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval (fun l => eval_split_vars_hom c x (single_entry_row l)) (pderiv (Sum.inr j) (subst c P)) =
      eval_split_vars_hom c x (rename choose_witness (pderiv (Sum.inr j)
        (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm P))) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst_add_x, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : eval (fun l => eval_split_vars_hom c x (single_entry_row l)) (pderiv (Sum.inr j) (subst c (X v))) =
        eval_split_vars_hom c x (rename choose_witness (pderiv (Sum.inr j)
          (rename (Equiv.sumAssoc γ (Fin s) (Fin r)).symm (X v)))) := by
      rcases v with g | l | l <;> simp [subst, eval_split_vars_hom, single_entry_row, choose_witness, pderiv_X, Pi.single_apply]
    simp only [subst_mul_x, map_mul, pderiv_mul, map_add, hp, hX, eval_subst_eq_mvpoly_eval]

end polynomial_subst_rename_commute

open polynomial_subst_rename_commute in
theorem eval_substitution_commutes_witt_vector_valuation_filtration_3_3 : polynomial_subst_rename_commute := by
  intro s r φ R _ 𝓛 c x
  simp only [jacobian_matrix_outside_set, labeled_matrix_polynomial]
  rw [RingHom.map_det, AlgHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact pderiv_subst_rename_commute c x j (𝓛.ρ i)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices polynomial_variable_generators
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace vector_substitution_evaluation

variable {s r : ℕ} {φ γ R : Type} [CommRing R]

theorem eval_subst_eq_mvpoly_eval (c : γ → R) (x : variable_index_type_polynomial_variable_generators s r φ → R) (w : Fin s ⊕ Fin r → R)
    (hw : ∀ l, w l = eval_split_vars_hom c x (single_entry_row (γ := γ) (φ := φ) l))
    (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    eval w (subst c Q) = eval_split_vars_hom c x (rename (Sum.map id Sum.inl) Q) := by
  have h : (eval w).comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom =
      (eval_split_vars_hom c x).comp (rename (R := ℤ)
          (Sum.map id (Sum.inl : Fin s ⊕ Fin r → variable_index_type_polynomial_variable_generators s r φ))).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp [eval_split_vars_hom]) fun i => by
      rcases i with g | l
      · simp [eval_split_vars_hom]
      · simp [hw l, single_entry_row, eval_split_vars_hom]
  exact RingHom.congr_fun h Q

theorem pderiv_subst_X [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (i : γ ⊕ (Fin s ⊕ Fin r)) :
    pderiv l (subst c (X i : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ)) =
      subst c (pderiv (Sum.inr l) (X i)) := by
  rcases i with g | m
  · simp [subst, pderiv_X]
  · by_cases h : m = l
    · subst h; simp [subst, pderiv_X]
    · simp [subst, pderiv_X, h]

theorem pderiv_subst_commute_jacobian_degree_bounds [DecidableEq (γ ⊕ (Fin s ⊕ Fin r))] [DecidableEq (Fin s ⊕ Fin r)]
    (c : γ → R) (l : Fin s ⊕ Fin r) (Q : MvPolynomial (γ ⊕ (Fin s ⊕ Fin r)) ℤ) :
    pderiv l (subst c Q) = subst c (pderiv (Sum.inr l) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX := pderiv_subst_X c l i
    simp only [subst] at hp hX ⊢
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hp, hX]

end vector_substitution_evaluation

open vector_substitution_evaluation in
theorem rational_function_approximation_existence_witt_vector_valuation_filtration_3 : vector_substitution_evaluation := by
  intro s r φ R _ 𝓛 c x z hx hν i
  classical
  rcases i with ⟨i, _ | a⟩
  · exact eval_subst_eq_mvpoly_eval c x z.x hx (𝓛.ρ i)
  · simp only [kernel_eval_map, pair_option_polynomial, Option.elim, map_sum, map_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, hν, pderiv_subst_commute_jacobian_degree_bounds, eval_subst_eq_mvpoly_eval c x z.x hx]

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V polynomial_variable_generators

namespace main_identity_hypothesis

variable {s r : ℕ} {φ : Type} [Fintype φ] [DecidableEq φ]

theorem product_power_identity {α : Type} [CommMonoid α] (F : simplified_variable_index_type s r φ → α) (a : simplified_variable_index_type s r φ)
    (n : ℕ) : ∏ x, F x ^ mk_val_x a n x = F a ^ n := by
  simp [mk_val_x, pow_ite]

theorem product_decomposition_with_partition {α : Type} [CommMonoid α] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ)
    (F : simplified_variable_index_type s r φ → α) :
    ∏ x, F x ^ valuation_sum_one P j f x = F (bool_to_index (P.shape f).real) * ∏ i, F (tag_inr_inr_inr_inr_inl j f i) := by
  simp only [valuation_sum_one, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum, product_power_identity]
  rw [Finset.prod_comm]
  simp only [product_power_identity, pow_one]

omit [Fintype φ] in
theorem exponent_bounded (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (j : Fin (s + 1)) (f : φ) (x : simplified_variable_index_type s r φ) :
    valuation_sum_one P j f x ≤ 1 + (s + r) := by
  have h1 : ∀ a : simplified_variable_index_type s r φ, mk_val_x a 1 x ≤ 1 := fun a => by
    unfold mk_val_x; split_ifs <;> simp
  simp only [valuation_sum_one, Pi.add_apply, Finset.sum_apply]
  calc _ ≤ 1 + ∑ _i : Fin (s + r), 1 := add_le_add (h1 _) (Finset.sum_le_sum fun i _ => h1 _)
    _ = 1 + (s + r) := by simp

end main_identity_hypothesis

open main_identity_hypothesis in
theorem construction_recurrence_relations_hold : main_identity_hypothesis := by
  intro h_intro_13 h_extra_hypothesis_2 s r D W T θ e t g φ _ _ P 𝓛 h_set_eq_singleton R _ c x E hden
  dsimp only
  intro f j
  refine ⟨fun hk i => ?_, fun q hq => ?_, fun l k => ?_⟩
  · have hk' : (P.shape f).kind ≠ 1 := hk
    show E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g 0 (kind_one_indicator P j f i)) = 0
    simp [adjusted_powered_product, kind_one_indicator, hk']
  · show eval_split_vars_hom c x (pair_generator j f q) = 0
    simp [pair_generator, not_le.mpr hq]
  set F : simplified_variable_index_type s r φ → R := fun i => eval_split_vars_hom c x (indexed_polynomial_family P 𝓛 i)
  have hE : E * ∏ i, F i ^ place_valuation_count g = 1 := by
    rw [← hden, mul_comm]
    simp [pair_with_bool, F, map_prod, map_pow]
  have hsr : s + r ≤ g := by obtain ⟨-, -, h⟩ := h_set_eq_singleton; omega
  have hk : ∀ i, valuation_sum_one P j f i ≤ place_valuation_count g := fun i =>
    (exponent_bounded P j f i).trans (by unfold place_valuation_count; nlinarith)
  have hfr : ∀ (k : simplified_variable_index_type s r φ → ℕ) a,
      eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g k a) = eval_split_vars_hom c x a * ∏ i, F i ^ (place_valuation_count g - k i) := by
    intro k a
    simp only [adjusted_powered_product, map_mul, map_prod, map_pow, F]
  set B : Matrix (Fin (s + r)) (Fin (s + r)) R := (square_matrix_from 𝓛 j f).map (eval_split_vars_hom c x)
  set M := (matrix_entry_sigma_v P 𝓛 j f).map (eval_split_vars_hom c x)
  have det_bound_divisibility : B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular fun i k hki => by
    show eval_split_vars_hom c x (pair_generator j f (i, k)) = 0
    have hki' : ¬ i ≤ k := not_le.mpr hki
    simp [pair_generator, hki']
  have den_le_n : ∏ i, F i ^ valuation_sum_one P j f i = eval_split_vars_hom c x (bool_generator (P.shape f).real) * B.det := by
    rw [product_decomposition_with_partition, det_bound_divisibility]; rfl
  set w := E * ∏ i, F i ^ (place_valuation_count g - valuation_sum_one P j f i) with hw
  have hwu : w * (eval_split_vars_hom c x (bool_generator (P.shape f).real) * B.det) = 1 := by
    have := h_intro_13 R (simplified_variable_index_type s r φ) F (place_valuation_count g) (valuation_sum_one P j f) E 1 hk hE
    rwa [one_mul, den_le_n] at this
  have h_in_z_a : (matrix_entry_sigma_v P 𝓛 j f * (square_matrix_from 𝓛 j f).adjugate).map (eval_split_vars_hom c x) =
      M * B.adjugate := by
    rw [Matrix.map_mul]
    congr 1
    exact RingHom.map_adjugate (eval_split_vars_hom c x) _
  have hcol : ∀ i, eval_split_vars_hom c x (cofactor_like_expression P 𝓛 j f l i) =
      (M * B.adjugate) l i - ((P.shape f).e l : R) * eval_split_vars_hom c x (kind_one_indicator P j f i) * B.det := by
    intro i
    rw [cofactor_like_expression, map_sub, map_mul, map_mul, map_intCast, map_prod, det_bound_divisibility, ← h_in_z_a]
    rfl
  have hY : ∀ i, E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i)) =
      w * eval_split_vars_hom c x (cofactor_like_expression P 𝓛 j f l i) := by
    intro i; rw [hfr, hw]; ring
  have delta_bound_hypothesis : ∀ i, E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g 0 (kind_one_indicator P j f i)) =
      eval_split_vars_hom c x (kind_one_indicator P j f i) := by
    intro i
    have := h_intro_13 R (simplified_variable_index_type s r φ) F (place_valuation_count g) 0 E (eval_split_vars_hom c x (kind_one_indicator P j f i))
      (fun _ => Nat.zero_le _) hE
    simpa [hfr] using this
  have h_eval_eq_7 : M l k = eval_split_vars_hom c x (bool_generator (P.shape f).real) * eval_split_vars_hom c x (size (P.shape f).real) ^
      P.σ j k * P.param_matrix (evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E) j l k := by
    show eval_split_vars_hom c x (matrix_entry_sigma_v P 𝓛 j f l k) = _
    simp only [matrix_entry_sigma_v, map_mul, map_pow]
    rw [(h_extra_hypothesis_2 s r φ 𝓛.γ R P c x (evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E) fun _ _ => rfl).1]
  show eval_split_vars_hom c x (bool_generator (P.shape f).real) * eval_split_vars_hom c x (size (P.shape f).real) ^ P.σ j k *
      P.param_matrix (evaluation_structure_polynomial_variable_generators P 𝓛 D W T e t g c x E) j l k =
    ∑ i, (eval_split_vars_hom c x (bool_generator (P.shape f).real) *
      (E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g (valuation_sum_one P j f) (cofactor_like_expression P 𝓛 j f l i))) +
      ((P.shape f).e l : R) * (E * eval_split_vars_hom c x (adjusted_powered_product P 𝓛 g 0 (kind_one_indicator P j f i)))) * B i k
  simp only [hY, delta_bound_hypothesis, hcol, ← h_eval_eq_7]
  have key : ∀ i, (eval_split_vars_hom c x (bool_generator (P.shape f).real) * (w * ((M * B.adjugate) l i -
      ((P.shape f).e l : R) * eval_split_vars_hom c x (kind_one_indicator P j f i) * B.det)) +
      ((P.shape f).e l : R) * eval_split_vars_hom c x (kind_one_indicator P j f i)) * B i k =
      eval_split_vars_hom c x (bool_generator (P.shape f).real) * w * ((M * B.adjugate) l i * B i k) := fun i => by
    linear_combination (-(((P.shape f).e l : R) * eval_split_vars_hom c x (kind_one_indicator P j f i) * B i k)) * hwu
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum, ← Matrix.mul_apply,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination (-(M l k)) * hwu

end bounded_height_framework.witt_vector_valuation_filtration

end
