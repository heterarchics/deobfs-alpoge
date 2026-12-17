import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism

namespace matrix_quadratic_forms_2.height_approximation_main.theta_product_factorization_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

variable {g k q : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (pair_of_rational_vectors (Fin g))} {Γ : Subgroup (RingAut ℂ)}
  {F₁ F₂ G₁ G₂ F₁' F₂' galois_group_eq f_pair : V (Fin g) → ℂ}

def product_upper_set (F₁ F₂ G₁ G₂ : V (Fin g) → ℂ) (x y : V (Fin g)) : ℂ :=
  F₁ (x + y) * F₂ (x + y) * (G₁ (x - y) * G₂ (x - y))

structure conjugate_form_structure (X : shimura_data_matrix_quadratic_forms g k Γ) (σ : Γ) (q : ℕ) (F F' : V (Fin g) → ℂ) : Prop where
  form : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F
  root_string_dot_product_identity : is_periodic_function_matrix_quadratic_forms X.Ω X.lattice q F'
  conj : conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) F F'

theorem theta_product_factorization (c : ℝ) (y : V (Fin g)) :
    (fun x => product_upper_set F₁ F₂ G₁ G₂ x y) = sqrt_eight_lambda_eta c y F₁ * sqrt_eight_lambda_eta c y F₂ * (sqrt_eight_lambda_eta c (-y) G₁ * sqrt_eight_lambda_eta c (-y) G₂) := by
  funext x
  have e : ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)) = 1 := by
    rw [← approximation_hypotheses_valuation_definitions.ex_additive_law, approximation_hypotheses_valuation_definitions.sym_neg_left]
    push_cast
    ring_nf
    exact approximation_hypotheses_valuation_definitions.ex_zero
  simp only [product_upper_set, sqrt_eight_lambda_eta, Pi.mul_apply, sub_eq_add_neg]
  linear_combination (-(F₁ (x + y) * F₂ (x + y) * (G₁ (x + -y) * G₂ (x + -y))) *
    (1 + ex ((c : ℂ) * ((sym y x : ℝ) : ℂ)) * ex ((c : ℂ) * ((sym (-y) x : ℝ) : ℂ)))) * e

theorem additive_product {c c' : ℝ} {F G : V (Fin g) → ℂ} (h : structure_differentiable_at_zero Ω c F) (h' : structure_differentiable_at_zero Ω c' G) : structure_differentiable_at_zero Ω (c + c') (F * G) := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', hf.mul hf', fun x => ?_⟩
  simp only [Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, approximation_hypotheses_valuation_definitions.ex_additive_law]
  ring

theorem preserved_in_second_arg (sym_implies : symmetric_positive_definite_imaginary Ω) (h₁ : is_periodic_function_matrix_quadratic_forms Ω L q F₁) (h₂ : is_periodic_function_matrix_quadratic_forms Ω L q F₂)
    (h₃ : is_periodic_function_matrix_quadratic_forms Ω L q G₁) (h₄ : is_periodic_function_matrix_quadratic_forms Ω L q G₂) (y : V (Fin g)) :
    is_periodic_function_matrix_quadratic_forms Ω L (4 * q) fun x => product_upper_set F₁ F₂ G₁ G₂ x y := by
  have c_prime_is_valid : structure_differentiable_at_zero Ω ((4 * q : ℕ) : ℝ) fun x => product_upper_set F₁ F₂ G₁ G₂ x y := by
    rw [theta_product_factorization (q : ℝ) y, show ((4 * q : ℕ) : ℝ) = (q : ℝ) + q + (q + q) by push_cast; ring]
    exact additive_product (additive_product (h₁.1.sqrt_eight_lambda_eta sym_implies y) (h₂.1.sqrt_eight_lambda_eta sym_implies y)) (additive_product (h₃.1.sqrt_eight_lambda_eta sym_implies (-y)) (h₄.1.sqrt_eight_lambda_eta sym_implies (-y)))
  refine ⟨c_prime_is_valid, fun l hl => funext fun x => ?_⟩
  have e₁ := congrFun (h₁.2 l hl) (x + y)
  have e₂ := congrFun (h₂.2 l hl) (x + y)
  have e₃ := congrFun (h₃.2 l hl) (x - y)
  have e₄ := congrFun (h₄.2 l hl) (x - y)
  simp only [sqrt_eight_lambda_eta] at e₁ e₂ e₃ e₄ ⊢
  have s : sym (replace_form l) (x + y) + sym (replace_form l) (x - y) = 2 * sym (replace_form l) x := by
    simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, dotProduct_add, dotProduct_sub]
    ring
  have key : ex ((((4 * q : ℕ) : ℝ) : ℂ) * ((sym (replace_form l) x : ℝ) : ℂ)) =
      ex (((q : ℝ) : ℂ) * ((sym (replace_form l) (x + y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (replace_form l) (x + y) : ℝ) : ℂ)) *
        (ex (((q : ℝ) : ℂ) * ((sym (replace_form l) (x - y) : ℝ) : ℂ)) * ex (((q : ℝ) : ℂ) * ((sym (replace_form l) (x - y) : ℝ) : ℂ))) := by
    rw [← approximation_hypotheses_valuation_definitions.ex_additive_law, ← approximation_hypotheses_valuation_definitions.ex_additive_law, ← approximation_hypotheses_valuation_definitions.ex_additive_law]
    congr 1
    have s' := congrArg (fun t : ℝ => (t : ℂ)) s
    push_cast at s' ⊢
    linear_combination (-2 * (q : ℂ)) * s'
  simp only [product_upper_set]
  rw [← e₁, ← e₂, ← e₃, ← e₄, key, show x + replace_form l + y = x + y + replace_form l by abel,
    show x + replace_form l - y = x - y + replace_form l by abel]
  ring

theorem preserved_in_first_arg (sym_implies : symmetric_positive_definite_imaginary Ω) (h₁ : is_periodic_function_matrix_quadratic_forms Ω L q F₁) (h₂ : is_periodic_function_matrix_quadratic_forms Ω L q F₂)
    (h₃ : is_periodic_function_matrix_quadratic_forms Ω L q G₁) (h₄ : is_periodic_function_matrix_quadratic_forms Ω L q G₂) (x : V (Fin g)) :
    is_periodic_function_matrix_quadratic_forms Ω L (4 * q) fun y => product_upper_set F₁ F₂ G₁ G₂ x y := by
  have e : (fun y => product_upper_set F₁ F₂ G₁ G₂ x y) = fun y => product_upper_set F₁ F₂ (fun z => G₁ (-z)) (fun z => G₂ (-z)) y x := by
    funext y
    simp only [product_upper_set, add_comm x y, neg_sub]
  rw [e]
  exact preserved_in_second_arg sym_implies h₁ h₂ h₃.negation_predicate_preservation h₄.negation_predicate_preservation x

theorem negation_symmetry_theta_product_factorization {u : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ L)} {n : ℕ} {t t' : pair_of_rational_vectors (Fin g)} (h : row_op_closed_property u n t t') :
    row_op_closed_property u n (-t) (-t') := by
  rw [row_op_closed_property, smul_neg, smul_neg, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, map_neg, h]

theorem theta_transform_under_lattice_action {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ} (p₁ : conjugate_form_structure X σ q F₁ F₁') (p₂ : conjugate_form_structure X σ q F₂ F₂')
    (p₃ : conjugate_form_structure X σ q G₁ galois_group_eq) (p₄ : conjugate_form_structure X σ q G₂ f_pair) {n : ℕ} {t t' : pair_of_rational_vectors (Fin g)} (n₀ : n ≠ 0)
    (ht : n • t ∈ X.lattice) (m : row_op_closed_property (X.action σ) (2 * n) t t') :
    conjugation_compatibility_matrix_quadratic_forms σ.1 (X.action σ) (fun x => product_upper_set F₁ F₂ G₁ G₂ x (replace_form t)) fun x => product_upper_set F₁' F₂' galois_group_eq f_pair x (replace_form t') := by
  have hn : n • (-t) ∈ X.lattice := by rw [smul_neg]; exact neg_mem ht
  have extended_model := negation_symmetry_theta_product_factorization m
  have r : replace_form (-t) = -replace_form t := map_neg rational_to_vector_embedding_matrix_quadratic_forms t
  have r' : replace_form (-t') = -replace_form t' := map_neg rational_to_vector_embedding_matrix_quadratic_forms t'
  rw [theta_product_factorization (q : ℝ) (replace_form t), theta_product_factorization (q : ℝ) (replace_form t'), ← r, ← r']
  exact equiv_pair_mul_theta_series_lattice_action_2 (equiv_pair_mul_theta_series_lattice_action_2 (theta_transform_equivariance_automorphic p₁.root_string_dot_product_identity p₁.conj n₀ ht m)
      (theta_transform_equivariance_automorphic p₂.root_string_dot_product_identity p₂.conj n₀ ht m))
    (equiv_pair_mul_theta_series_lattice_action_2 (theta_transform_equivariance_automorphic p₃.root_string_dot_product_identity p₃.conj n₀ hn extended_model) (theta_transform_equivariance_automorphic p₄.root_string_dot_product_identity p₄.conj n₀ hn extended_model))

theorem theta_scalar_ratio_existence {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ} {a a' : V (Fin g)} (h : X.equivariant_ratio_condition σ a a') {r : ℕ} (r₀ : r ≠ 0) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' galois_group_eq f_pair (n : ℕ) (t t' : pair_of_rational_vectors (Fin g)),
      conjugate_form_structure X σ (r ^ 2) F₁ F₁' → conjugate_form_structure X σ (r ^ 2) F₂ F₂' → conjugate_form_structure X σ (r ^ 2) G₁ galois_group_eq → conjugate_form_structure X σ (r ^ 2) G₂ f_pair →
        n ≠ 0 → n • t ∈ X.lattice → row_op_closed_property (X.action σ) (2 * n) t t' →
          σ.1 (product_upper_set F₁ F₂ G₁ G₂ a (replace_form t)) = κ * product_upper_set F₁' F₂' galois_group_eq f_pair a' (replace_form t') := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := h (2 * r) (mul_ne_zero two_ne_zero r₀) (even_two_mul r)
  refine ⟨κ, infinite_place_coefficient_data, fun F₁ F₂ G₁ G₂ F₁' F₂' galois_group_eq f_pair n t t' p₁ p₂ p₃ p₄ n₀ ht m => ?_⟩
  rw [d] at hκ
  exact hκ _ _ (preserved_in_second_arg X.symm_implies p₁.form p₂.form p₃.form p₄.form _)
    (preserved_in_second_arg X.symm_implies p₁.root_string_dot_product_identity p₂.root_string_dot_product_identity p₃.root_string_dot_product_identity p₄.root_string_dot_product_identity _) (theta_transform_under_lattice_action p₁ p₂ p₃ p₄ n₀ ht m)

theorem theta_bilinear_scalar_ratio {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ} {a a' b b' : V (Fin g)} (ha : X.equivariant_ratio_condition σ a a')
    (hb : X.equivariant_ratio_condition σ b b') {r : ℕ} (r₀ : r ≠ 0) : ∃ K : ℂ, K ≠ 0 ∧ ∀ F₁ F₂ G₁ G₂ F₁' F₂' galois_group_eq f_pair,
      conjugate_form_structure X σ (r ^ 2) F₁ F₁' → conjugate_form_structure X σ (r ^ 2) F₂ F₂' → conjugate_form_structure X σ (r ^ 2) G₁ galois_group_eq → conjugate_form_structure X σ (r ^ 2) G₂ f_pair →
        σ.1 (product_upper_set F₁ F₂ G₁ G₂ a b) = K * product_upper_set F₁' F₂' galois_group_eq f_pair a' b' := by
  have d : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have r₁ : 2 * r ≠ 0 := mul_ne_zero two_ne_zero r₀
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := theta_scalar_ratio_existence ha r₀
  obtain ⟨μ, μ₀, hμ⟩ := hb (2 * r) r₁ (even_two_mul r)
  refine ⟨μ * κ, mul_ne_zero μ₀ infinite_place_coefficient_data, fun F₁ F₂ G₁ G₂ F₁' F₂' galois_group_eq f_pair p₁ p₂ p₃ p₄ => ?_⟩
  rw [d] at hμ
  have hΨ := preserved_in_first_arg X.symm_implies p₁.form p₂.form p₃.form p₄.form a
  have hP := preserved_in_first_arg X.symm_implies p₁.root_string_dot_product_identity p₂.root_string_dot_product_identity p₃.root_string_dot_product_identity p₄.root_string_dot_product_identity a'
  obtain ⟨ker_cod_restrict, injectivity_proof, c⟩ := image_decomposition_any_s σ r₁ (even_two_mul r) (d ▸ hΨ)
  rw [d] at injectivity_proof
  have z := vanishing_on_lattice_implies_zero_matrix_quadratic_forms_2 X.symm_implies (injectivity_proof.1.add (hP.1.smul (-κ))) fun t' => by
    obtain ⟨n, n₀, hn⟩ := X.bounded_element_in_closure t'
    obtain ⟨t, m, eval_composed_with_w_nonzero⟩ := action_relation_lattice_preservation (X := X) σ (n := 2 * n) (by positivity) t'
    have ht := eval_composed_with_w_nonzero n hn
    have e₁ := equivariance_from_automorphic injectivity_proof c n₀ ht m
    have e₂ := hκ F₁ F₂ G₁ G₂ F₁' F₂' galois_group_eq f_pair n t t' p₁ p₂ p₃ p₄ n₀ ht m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e₁, e₂]
    ring
  have eq : ker_cod_restrict b' = κ * product_upper_set F₁' F₂' galois_group_eq f_pair a' b' := by
    have := congrFun z b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  rw [hμ _ _ hΨ injectivity_proof c, eq, mul_assoc]

end matrix_quadratic_forms_2.height_approximation_main.theta_product_factorization_2
