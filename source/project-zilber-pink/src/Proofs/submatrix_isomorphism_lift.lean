import Proofs.homogenization_degree_bounds
import Proofs.cyclotomic_height_bounds_2

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Height
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport (recursive_sequence_def normalized_log_height_nonneg_ultrametric_germ_davenport component_height_bounded_by_tuple_height ht_eq_sum)
variable {ι σ γ ν F : Type} [Fintype ι] [Fintype σ] [Field F] {X Y Z : ℕ} {z : ι → F} {I : σ → ι}
  {P : ι → MvPolynomial (Option σ) ℤ}

omit [Fintype ι] [Fintype σ] in
theorem matrix_inverse_data.mono (h : matrix_inverse_data X Z z I P) (l : X ≤ Y) : matrix_inverse_data Y Z z I P := ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
omit [Fintype ι] in
theorem matrix_inverse_data.map {K : Type} [Field K] (h : matrix_inverse_data X Z z I P) (φ : F →+* K) : matrix_inverse_data X Z (φ ∘ z) I P :=
  ⟨fun f s e => h.ind f s ((map_eq_zero φ).1 ((derivative_ring_hom_compatibility (v := 0) φ f).1.trans e)), h.sz,
    fun j => (derivative_ring_hom_compatibility (v := 0) φ _).1.symm.trans ((map_eq_zero φ).2 (h.root j)),
    fun j e => h.sep j ((map_eq_zero φ).1 ((derivative_ring_hom_compatibility (v := 0) φ _).1.trans e)), h.free⟩
theorem derivation_aeval_commutes_height_bounds_and_homogenization (δ : Derivation ℤ F F) (f : MvPolynomial ι ℤ) : δ (aeval z f) = dvd_map z (fun l => δ (z l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [lambda_action_on_constant]; simp
  | add p q hp hq => rw [map_add, map_add, frechet_deriv_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, frechet_deriv_mul, hp, aeval_X, derivation_sum_on_variable]; rfl
theorem jacobian_inversion_formula (sep : ∀ j, aeval (z ∘ option_elim_extend I j) (pderiv none (P j)) ≠ 0) {v : ι → F}
    (h : ∀ j, dvd_map z v (rename (option_elim_extend I j) (P j)) = 0) (j : ι) : v j = ∑ s, v (I s) * construct_H_from_e z I P s j := by
  simp only [construct_H_from_e, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
  exact eq_div_of_mul_eq (sep j) (eq_neg_of_add_eq_zero_left ((rename_shift_derivative_formula v I j _).symm.trans (h j)))
omit [Fintype ι] [Fintype σ] in
theorem diagonal_identity_height_bounds_and_homogenization [DecidableEq σ] (h : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)) (s t : σ) :
    construct_H_from_e z I P s (I t) = if s = t then 1 else 0 := by
  by_cases e : s = t <;> simp [construct_H_from_e, h, e, Pi.single_apply, eq_comm]

theorem trivial_height_bounds_and_homogenization : adjoin_closure_property := by
  intro ι σ F _ _ _ _ Y Z z I P h hY m one_point_weighted_sum_probabilistic_independence_bounds
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, _, inferInstance, ⟨algebraMap _ _⟩⟩
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  obtain ⟨L, _, _, _, ζ, hT, a, b⟩ := nilpotent_index_existence (h.map φ) hY m one_point_weighted_sum_probabilistic_independence_bounds
  have e : ∀ f : MvPolynomial ι ℤ, aeval (φ ∘ z) f = 0 ↔ aeval z f = 0 := fun f => by
    rw [← (derivative_ring_hom_compatibility (v := 0) φ f).1, map_eq_zero]
  simp only [e] at a b
  have sep : ∀ j, aeval (ζ ∘ option_elim_extend I j) (pderiv none (P j)) ≠ 0 := fun j e => h.sep j (by
    rw [← aeval_rename] at e ⊢; exact a _ e)
  have key : ∀ v : ι → L, (∀ j, v j = ∑ s, v (I s) * construct_H_from_e ζ I P s j) → ∀ f, aeval ζ f = 0 → dvd_map ζ v f = 0 := fun v boolean_component_weight f e => by
    obtain ⟨δ, hδ⟩ := algebraic_extension_properties.derivations_extend_to_transcendence_basis_proof _ L _ hT (v ∘ I)
    have : v = fun l => δ (ζ l) := funext fun j => by
      have := jacobian_inversion_formula sep (v := fun l => δ (ζ l)) (fun i => by
        rw [← derivation_aeval_commutes_height_bounds_and_homogenization, b _ (rank_preserved_under_injective_rename (h.sz i) _) (by rw [aeval_rename, h.root]), map_zero]) j
      simp only [Function.comp_apply] at hδ
      simp only [hδ] at this
      rw [boolean_component_weight j, this]
    rw [this, ← derivation_aeval_commutes_height_bounds_and_homogenization, e, map_zero]
  refine ⟨{f | aeval ζ f = 0}, a, b, fun 𝒟 h_lambda_decay f e => (derivative_formal_composition _ _).trans
    (key _ (jacobian_inversion_formula sep fun j => (derivative_formal_composition _ _).symm.trans (h_lambda_decay j)) f e), fun s f e => ?_⟩
  have ev : ∀ (K : Type) [Field K] (y : ι → K), (∀ j, aeval (y ∘ option_elim_extend I j) (pderiv none (P j)) ≠ 0) →
      aeval y (dvd_map MvPolynomial.X (fun l => -rename (option_elim_extend I l) (pderiv (some s) (P l)) *
        ∏ i ∈ Finset.univ.erase l, rename (option_elim_extend I i) (pderiv none (P i))) f) =
      (∏ j, aeval (y ∘ option_elim_extend I j) (pderiv none (P j))) * dvd_map y (construct_H_from_e y I P s) f := fun K _ y hy => by
    rw [derivative_formal_composition, dvd_map, dvd_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hy l
    simp only [map_mul, map_neg, map_prod, aeval_rename, construct_H_from_e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    field_simp
  exact ⟨_, (ev L ζ sep).trans (mul_eq_zero_of_right _ (key _ (fun j => by simp [diagonal_identity_height_bounds_and_homogenization h.free]) f e)), ev⟩

variable [CharZero F]

theorem matrix_inverse_data.bounded_height_bounds_and_homogenization (h : matrix_inverse_data Y Z z I P) (hY : growth_param_conditions Y) (m : Fintype.card ι ≤ Y) (one_point_weighted_sum_probabilistic_independence_bounds : iterated_power_tower_bounded_height_finiteness 20 Y ≤ Z) (s : σ) :
    construct_H_from_e z I P s ∈ derivative_vanishing_submodule Y z := fun f sf e => by
  obtain ⟨q, a, b, -, c⟩ := trivial_height_bounds_and_homogenization _ _ _ _ _ _ _ _ h hY m one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨f', h1, h2⟩ := c s f (b f sf e)
  exact (mul_eq_zero.1 ((h2 F z h.sep).symm.trans (a f' h1))).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => h.sep j)

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.lifting_decomposition [Fintype γ] (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι) (I : Fin n → γ) (P : _) (Q : _),
    matrix_inverse_data (iterated_power_tower_bounded_height_finiteness 4 X) (iterated_power_tower_bounded_height_finiteness 40 Y) z (Sum.elim J (c ∘ I)) P ∧ matrix_inverse_data (iterated_power_tower_bounded_height_finiteness 4 X) (iterated_power_tower_bounded_height_finiteness 40 Y) (z ∘ c) I Q ∧
      ∀ a, ∃ v ∈ derivative_vanishing_submodule Y z, v ∘ Sum.elim J (c ∘ I) = a := by
  have l : X ≤ Y := (approximation_growth_bounds.iterate_extensive 4 X).trans h.le
  obtain ⟨ρ, n, J, I, P, Q, a, b⟩ := matrix_entry_bound_diophantine_approximation_bounds_7.lifting_decomposition h.lift_matrix_invariance (le_trans (by norm_num) h.tower_one_lower_bound) (l.trans (approximation_growth_bounds.iterate_extensive 40 Y)) c
  have e : X + X * X ≤ iterated_power_tower_bounded_height_finiteness 4 X := (show Le 4 X (X + X * X) by with_reducible_and_instances repeat' first | exact .le_of_le_R le_rfl | exact .le_of_le_R ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)) h.tower_one_lower_bound
  refine ⟨ρ, n, J, I, P, Q, a.mono e, b.mono e, fun w => ⟨∑ s, w s • construct_H_from_e z _ P s, Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ ((a.mono (e.trans h.le)).bounded_height_bounds_and_homogenization (h.tower_one_lower_bound.mono l) (h.card.trans l)
      (approximation_growth_bounds.iterated_op_monotone (by norm_num) Y) s), funext fun t => ?_⟩⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, diagonal_identity_height_bounds_and_homogenization a.free]
  simp

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.lift [Fintype γ] (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y z) (e : γ → ι) {w : γ → F} (hw : w ∈ derivative_vanishing_submodule (iterated_power_tower_bounded_height_finiteness 4 X) (z ∘ e)) :
    ∃ v ∈ derivative_vanishing_submodule Y z, v ∘ e = w := by
  obtain ⟨ρ, n, J, I, P, Q, -, b, c⟩ := h.lifting_decomposition e
  obtain ⟨v, h1, h2⟩ := c (Sum.elim 0 (w ∘ I))
  exact ⟨v, h1, sub_eq_zero.1 (b.is_lift_unique (sub_mem (mem_set_precompose (mem_set_monotone h.le h1) e) hw)
    (funext fun s => sub_eq_zero.2 (congrFun h2 (.inr s))))⟩

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.extension_height_bounds_and_homogenization {Φ : Type} [Fintype γ] [Fintype ν] [Fintype Φ] {κ : γ → F} {x w : ν → F} {y : Φ → F}
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (Sum.elim κ (Sum.elim x y))) (hw : w ∈ param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x) : ∃ φ, Sum.elim w φ ∈ param_growth Y κ (Sum.elim x y) := by
  obtain ⟨v, h1, h2⟩ := h.lift (Sum.map id .inl) (w := Sum.elim 0 w) (by rw [Sum.elim_comp_map]; exact hw)
  refine ⟨v ∘ .inr ∘ .inr, membership_via_inclusion.2 ?_⟩
  convert h1 using 1
  exact funext (Sum.rec (fun i => (congrFun h2 (.inl i)).symm) (Sum.rec (fun i => (congrFun h2 (.inr i)).symm) fun _ => rfl))

section
variable {k : vector_field_and_frame_conditions} [NumberField k]
theorem cyclotomic_field_degree_at_least_one : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem height_of_finite_family_nonneg (x : ι → k) : 0 ≤ ht x := (ht_eq_sum x).symm ▸ Finset.sum_nonneg fun i _ => normalized_log_height_nonneg_ultrametric_germ_davenport _
theorem ht_submultiplicative_embedding (x : ι → k) {e : σ → ι} (h : Function.Injective e) : ht (x ∘ e) ≤ ht x := by
  rw [ht_eq_sum, ht_eq_sum]
  exact (Finset.sum_map Finset.univ ⟨e, h⟩ fun i => recursive_sequence_def (x i)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => normalized_log_height_nonneg_ultrametric_germ_davenport _)
theorem ht_additive (x : ι → k) (y : σ → k) : ht (Sum.elim x y) = ht x + ht y := by
  simp only [ht_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem sum_height_bound_height_bound_number_field {α : Type} (s : Finset α) (x : α → k) : recursive_sequence_def (∑ a ∈ s, x a) ≤ s.card + ∑ a ∈ s, recursive_sequence_def (x a) := by
  have := logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at this
  simp only [recursive_sequence_def, ← Finset.sum_div]
  rw [div_le_iff₀ cyclotomic_field_degree_at_least_one, add_mul, div_mul_cancel₀ _ cyclotomic_field_degree_at_least_one.ne', mul_comm]
  exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) cyclotomic_field_degree_at_least_one.le) _)
theorem preserves_form_mul (x y : k) : recursive_sequence_def (x * y) ≤ recursive_sequence_def x + recursive_sequence_def y :=
  (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) cyclotomic_field_degree_at_least_one.le).trans_eq (add_div _ _ _)
theorem recursive_sequence_bounded_by_abs (n : ℤ) : recursive_sequence_def (n : k) ≤ |(n : ℝ)| := by
  have : ∀ n : ℕ, recursive_sequence_def (n : k) ≤ n := fun n => by simpa [recursive_sequence_def] using sum_height_bound_height_bound_number_field (Finset.range n) fun _ => (1 : k)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa [recursive_sequence_def, logHeight₁_neg] using this n
theorem height_aeval_bounded (t : σ → k) {f : MvPolynomial σ ℤ} (h : theta_function_properties_trace_identities_and_valuation_bounds X f) :
    recursive_sequence_def (aeval t f) ≤ ((X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) : ℕ) * (ht t + 1) := by
  obtain ⟨h1, h2⟩ := form_preservation_diophantine.poly_q_is _ _ _ _ h
  have t0 := height_of_finite_family_nonneg t
  rw [f.as_sum, map_sum]
  refine (sum_height_bound_height_bound_number_field _ _).trans ((add_le_add_right (Finset.sum_le_card_nsmul _ _ (2 ^ X + X * ht t) fun μ hμ => ?_) _).trans ?_)
  · rw [aeval_monomial_2, eq_intCast]
    refine (preserves_form_mul _ _).trans (add_le_add ((recursive_sequence_bounded_by_abs _).trans (h2 μ)) ((theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.height_prod_le_sum_ultrametric_germ_davenport _).trans ?_))
    rw [ht_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [recursive_sequence_def, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((monomial_le_degreeOf i hμ).trans
      (degreeOf_le_totalDegree f i)).trans h1)) (normalized_log_height_nonneg_ultrametric_germ_davenport _)
  · rw [nsmul_eq_mul, ← mul_one_add, Nat.cast_mul, mul_assoc]
    refine mul_le_mul (Nat.cast_le.2 (support_card_le_bound h1)) ?_ (by positivity) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 ^ X * ht t + X := by positivity
    push_cast; nlinarith

theorem matrix_inverse_data.ht {z : ι → k} (h : matrix_inverse_data X Z z I P) (hX : growth_param_conditions X) (m : Fintype.card ι ≤ X) (m' : Fintype.card σ ≤ X) :
    ht z ≤ iterated_power_tower_bounded_height_finiteness 12 X * (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht (z ∘ I) + 1) := by
  have t0 := height_of_finite_family_nonneg (z ∘ I)
  obtain ⟨K, hK⟩ : ∃ K, K = (X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) := ⟨_, rfl⟩
  have b : Fintype.card ι * (X + X * (2 * K)) ≤ iterated_power_tower_bounded_height_finiteness 12 X := (show Le 12 X _ by rw [hK]; with_reducible_and_instances repeat' first | exact .le_of_le_R le_rfl | exact .le_of_le_R ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .self_2 (by omega)) hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [ht_eq_sum, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have c : ∀ i, recursive_sequence_def (((U (P j)).map (eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I))).coeff i) ≤ K * (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht (z ∘ I) + 1) := fun i => by
    rw [Polynomial.coeff_map, hK]; exact height_aeval_bounded _ (coeff_preserves_bound_height_bounds_and_homogenization (h.sz j) i)
  have r := (Polynomial.eval_map _ _).trans ((aeval_option_eq_eval2_U (z ∘ option_elim_extend I j) _).symm.trans (h.root j))
  have s := h.sep j
  rw [aeval_option_eq_eval2_U, U_pderiv_none_eq_derivative, ← Polynomial.eval_map, ← Polynomial.derivative_map] at s
  have d := (Polynomial.natDegree_map_le (f := eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I))).trans (natDegree_le_bound (h.sz j))
  change ((U (P j)).map (eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I))).eval (z j) = 0 at r
  change (Polynomial.derivative ((U (P j)).map (eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I)))).eval (z j) ≠ 0 at s
  generalize (U (P j)).map (eval_ring_hom_transcendence_valuation_bounds_3 (z ∘ I)) = q at c r s d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := q.natDegree) fun e => s (by
    rw [Polynomial.derivative_of_natDegree_zero e, Polynomial.eval_zero])
  rw [Nat.succ_eq_add_one] at hn
  have p_adic_prime_nonzero : q.coeff (n + 1) ≠ 0 := hn ▸ Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at r
  have := div_le_div_of_nonneg_right (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.log_height_algebraic_element_bound (x := z j) (n := n) (c := fun i => (q.coeff (n + 1))⁻¹ * q.coeff i) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left r, mul_neg, inv_mul_cancel_left₀ p_adic_prime_nonzero, neg_add_cancel])) (cyclotomic_field_degree_at_least_one (k := k)).le
  rw [add_div, mul_div_cancel_right₀ _ cyclotomic_field_degree_at_least_one.ne', Finset.sum_div] at this
  have e := Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ _ fun i _ => (preserves_form_mul (q.coeff (n + 1))⁻¹ (q.coeff i)).trans
    (add_le_add ((congrArg (· / _) (logHeight₁_inv _)).trans_le (c (n + 1))) (c i))
  rw [Finset.card_range, nsmul_eq_mul] at e
  have n1 : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.2 (hn ▸ d)
  have a1 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ K * (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht (z ∘ I) + 1) by positivity)
  have a2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)))
  have a3 : 0 ≤ X * theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht (z ∘ I) := by positivity
  refine (this.trans (add_le_add_right e _)).trans ?_
  push_cast at n1 a1 ⊢
  linarith

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.ht [Fintype γ] {z : ι → k} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y z) (c : γ → ι) (h0 : ∀ v ∈ derivative_vanishing_submodule Y z, v ∘ c = 0 → v = 0) :
    ht z ≤ iterated_power_tower_bounded_height_finiteness 16 X * (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht (z ∘ c) + 1) := by
  obtain ⟨ρ, n, J, I, P, Q, a, b, e⟩ := h.lifting_decomposition c
  have one : 1 ≤ iterated_power_tower_bounded_height_finiteness 40 Y := le_trans (by norm_num) (((h.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness 4).mono h.le).iterated_power_tower_bounded_height_finiteness 40)
  have m := h.card.trans (approximation_growth_bounds.iterate_extensive 4 X)
  have := a.ht (h.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness 4) m ((Fintype.card_le_of_injective _ (indep_implies_injective a.ind one)).trans m)
  obtain ⟨v, h1, h2⟩ := e (Sum.elim 1 0)
  rw [h0 v h1 (b.is_lift_unique (mem_set_precompose (mem_set_monotone h.le h1) c) (funext fun s => congrFun h2 (.inr s)))] at h2
  have em : IsEmpty (Fin ρ) := ⟨fun i => zero_ne_one (congrFun h2 (.inl i))⟩
  rw [approximation_growth_bounds.polynomial_ring_hom_composition, Sum.comp_elim, ht_additive, ht_eq_sum (z ∘ J), Finset.sum_of_isEmpty, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_left (ht_submultiplicative_embedding (z ∘ c) (indep_implies_injective b.ind one)) 1) (Nat.cast_nonneg _))
end

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
