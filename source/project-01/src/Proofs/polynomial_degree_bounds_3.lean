import Proofs.measurable_closure_axioms
import Proofs.measurable_composition_laws

set_option autoImplicit false

noncomputable section

namespace ideal_saturation_main_theorems.E.zmod_two
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer

theorem total_degree_bound_under_substitution_bounded_polynomial_degree_and_closure {J V : Type} [Fintype J] (G : J → MvPolynomial V ℂ) (f : MvPolynomial J ℂ) {N : ℕ}
    (h : ∀ j, (G j).totalDegree ≤ N) : (aeval G f).totalDegree ≤ f.totalDegree * N := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h j))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))

theorem determinant_degree_bound_bounded_polynomial_degree_and_closure {V : Type} {p N : ℕ} (M : Matrix (Fin p) (Fin p) (MvPolynomial V ℂ)) (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ p * N := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun i _ => h _ _).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable (K : full_closure_structure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {V J J' : Γ.α → Type} [∀ a, has_injective_code (V a)] [∀ a, has_injective_code (J a)] [∀ a, has_injective_code (J' a)]
  {f g : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ} {G' : ∀ a, J' a → MvPolynomial (V a) ℂ}
  {N : Γ.α → ℕ}
include K

theorem polynomial_family_opaque_property_from_degree_and_evaluation (n : prime_ideal_with_homogeneous_conditions Γ N) (d : ∀ a, (f a).totalDegree ≤ N a) (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, vec_2 Δ x →
    bounded_degree_condition_witness_weighted_valuation Δ fun b => eval (x b) (f (σ b))) : transcendence_period_bounds Γ f := ⟨⟨N, n, d⟩, h _ _ (index_map_apply K Γ V) _ (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ V)⟩

theorem family_closed_under_substitution (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ j : ∀ b, J (σ b), flatness_data Δ j → transcendence_period_bounds Δ fun b => G (σ b) (j b)) :
    transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2 := h _ _ (left_projection_relation K Γ J) _ (snd_on_left_injection K Γ J)

theorem component_extraction_from_product_family (m : homogeneous_injective_system Γ Δ σ) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : flatness_data Δ j) :
    transcendence_period_bounds Δ fun b => G (σ b) (j b) := (analytic_shift K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)

theorem uniform_degree_bound_exists_bounded_polynomial_degree_and_closure [∀ a, Fintype (J a)] (t : adic_completion_fundamentals Γ J) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) :
    ∃ N, prime_ideal_with_homogeneous_conditions Γ N ∧ ∀ a, ∑ j, (G a j).totalDegree ≤ N a ∧ ∀ j, (G a j).totalDegree ≤ N a := by
  obtain ⟨⟨N, n, d⟩, -⟩ := h
  have k : ∀ a, ∑ j, (G a j).totalDegree ≤ ∑ j, N ⟨a, j⟩ := fun a => Finset.sum_le_sum fun j _ => d ⟨a, j⟩
  exact ⟨fun a => ∑ j, N ⟨a, j⟩, (K.num.2.2.2.2 Γ J t).1 (fun a j => N ⟨a, j⟩) n, fun a => ⟨k a, fun j =>
    (Finset.single_le_sum (f := fun j => (G a j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (k a)⟩⟩

theorem variable_polynomials_well_defined {i : ∀ a, V a} (h : flatness_data Γ i) : transcendence_period_bounds Γ fun a => X (i a) :=
  polynomial_family_opaque_property_from_degree_and_evaluation K (const_nat_is_pred 1) (fun _ => (totalDegree_X _).le) fun _ _ m _ hx => vanishing_property_congruence (approx_of_leq_R K hx (value_function_pullback_along_sigma K m h)) fun _ => eval_X _

theorem constant_polynomial_is_bounded {t : Γ.α → ℂ} (h : bounded_degree_condition_witness_weighted_valuation Γ t) : transcendence_period_bounds Γ fun a => (C (t a) : MvPolynomial (V a) ℂ) :=
  polynomial_family_opaque_property_from_degree_and_evaluation K (const_nat_is_pred 0) (fun _ => (totalDegree_C _).le) fun _ _ m _ _ => vanishing_property_congruence (prime_ideal K m h) fun _ => eval_C _

theorem sum_of_well_defined_families (h : transcendence_period_bounds Γ f) (h' : transcendence_period_bounds Γ g) : transcendence_period_bounds Γ fun a => f a + g a := by
  obtain ⟨⟨N, n, d⟩, t⟩ := h
  obtain ⟨⟨N', n', d'⟩, t'⟩ := h'
  exact ⟨⟨_, nat_val_add K n n', fun a => (totalDegree_add _ _).trans (max_le ((d a).trans (Nat.le_add_right _ _))
    ((d' a).trans (Nat.le_add_left _ _)))⟩, vanishing_property_congruence (ad K t t') fun _ => map_add _ _ _⟩

theorem bounded_pow_bounded_polynomial_degree_and_closure (h : transcendence_period_bounds Γ f) (k : prime_ideal_with_homogeneous_conditions Γ N) : transcendence_period_bounds Γ fun a => f a ^ N a := by
  obtain ⟨⟨N', n, d⟩, t⟩ := h
  exact ⟨⟨_, nat_val_mul K k n, fun a => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d a))⟩,
    vanishing_property_congruence (power_sum_product_bound K t (natural_transform_pullback_morphism K (index_map_apply K Γ V) k)) fun _ => map_pow _ _ _⟩

variable [∀ a, Fintype (V a)] (v : adic_completion_fundamentals Γ V)
include v

theorem eval_preserves_boundedness (m : homogeneous_injective_system Γ Δ σ) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) {x : ∀ b, V (σ b) → ℂ} (hx : vec_2 Δ x) :
    vec_2 Δ fun b j => eval (x b) (G (σ b) j) :=
  measurable_dependent_composition_criterion K fun _ _ m' _ hj => approx_eq_base_case K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') v) (component_extraction_from_product_family K (morphism_composition_predicate_morphism_family_closure K m m') h hj) (analytic_shift_preservation K m' hx)

theorem det_of_bounded_matrix_is_bounded (equiv_fin_to_finsupp : uniform_bound_properties) {p : Γ.α → ℕ} {M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ} (hp : prime_ideal_with_homogeneous_conditions Γ p)
    (h : transcendence_period_bounds (Γ.index_reindexing_map fun a => Fin (p a) × Fin (p a)) fun z => M z.1 z.2) : transcendence_period_bounds Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  obtain ⟨N, n, d⟩ := uniform_degree_bound_exists_bounded_polynomial_degree_and_closure K (fin_suffix K (filtered_measure K hp) (filtered_measure K hp)) h
  exact polynomial_family_opaque_property_from_degree_and_evaluation K (nat_val_mul K hp n) (fun a => determinant_degree_bound_bounded_polynomial_degree_and_closure _ fun i j => (d a).2 (i, j)) fun _ _ m _ hx =>
    vanishing_property_congruence (equiv_fin_to_finsupp.2.2.2 _ _ _ (natural_transform_pullback_morphism K m hp) (eval_preserves_boundedness K v m h hx)) fun _ => RingHom.map_det _ _

variable [∀ a, Fintype (J a)] (t : adic_completion_fundamentals Γ J) (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2)
include t h

theorem sum_of_bounded_is_bounded : transcendence_period_bounds Γ fun a => ∑ j, G a j := by
  obtain ⟨N, n, d⟩ := uniform_degree_bound_exists_bounded_polynomial_degree_and_closure K t h
  exact polynomial_family_opaque_property_from_degree_and_evaluation K n (fun a => totalDegree_finsetSum_le fun j _ => (d a).2 j) fun _ _ m _ hx =>
    vanishing_property_congruence (sum_is_type_fn K (indexed_family_pullback_along_sigma K m t) (eval_preserves_boundedness K v m h hx)) fun _ => map_sum _ _ _

theorem product_of_bounded_is_bounded : transcendence_period_bounds Γ fun a => ∏ j, G a j := by
  obtain ⟨N, n, d⟩ := uniform_degree_bound_exists_bounded_polynomial_degree_and_closure K t h
  exact polynomial_family_opaque_property_from_degree_and_evaluation K n (fun a => (totalDegree_finsetProd _ _).trans (d a).1) fun _ _ m _ hx =>
    vanishing_property_congruence (probability_x K (indexed_family_pullback_along_sigma K m t) (eval_preserves_boundedness K v m h hx)) fun _ => map_prod _ _ _

theorem aeval_of_bounded_is_bounded {f : ∀ a, MvPolynomial (J a) ℂ} (hf : transcendence_period_bounds Γ f) : transcendence_period_bounds Γ fun a => aeval (G a) (f a) := by
  obtain ⟨N, n, d⟩ := uniform_degree_bound_exists_bounded_polynomial_degree_and_closure K t h
  obtain ⟨N', n', d'⟩ := hf.1
  exact polynomial_family_opaque_property_from_degree_and_evaluation K (nat_val_mul K n' n) (fun a => (total_degree_bound_under_substitution_bounded_polynomial_degree_and_closure _ _ (d a).2).trans (Nat.mul_le_mul_right _ (d' a))) fun _ _ m _ hx =>
    vanishing_property_congruence (approx_eq_base_case K (indexed_family_pullback_along_sigma K m t) (analytic_shift K m hf) (eval_preserves_boundedness K v m h hx)) fun _ => eval₂Hom_bind₁ _ _ _ _

theorem bounded_sum_type_elim (h' : transcendence_period_bounds (Γ.index_reindexing_map J') fun z => G' z.1 z.2) :
    transcendence_period_bounds (Γ.index_reindexing_map fun a => J a ⊕ J' a) fun z => Sum.elim (G z.1) (G' z.1) z.2 := by
  obtain ⟨N, ⟨r, pr, e⟩, d⟩ := h.1
  obtain ⟨N', ⟨r', h_annihilator_2, e'⟩, d'⟩ := h'.1
  have q : Primrec fun c : ℕ => c.unpair.1.pair (c.unpair.2 / 2) := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (.const 2))
  have up : ∀ a n c : ℕ, c / 2 = n → (a.pair c).unpair.1.pair ((a.pair c).unpair.2 / 2) = a.pair n := fun a n c e => by
    rw [Nat.unpair_pair, e]
  refine polynomial_family_opaque_property_from_degree_and_evaluation K (Γ := Γ.index_reindexing_map fun a => J a ⊕ J' a) (V := fun z => V z.1) ⟨_, Primrec.nat_add.comp (pr.comp q) (h_annihilator_2.comp q), fun _ => rfl⟩ ?_
    fun Δ σ m x hx => ?_
  · rintro ⟨a, j | j⟩
    · refine ((d ⟨a, j⟩).trans_eq ((e ⟨a, j⟩).trans (congrArg r ?_))).trans (Nat.le_add_right _ _)
      exact (up (Γ.enc a) (has_injective_code.cd j) (2 * has_injective_code.cd j) (by omega)).symm
    · refine ((d' ⟨a, j⟩).trans_eq ((e' ⟨a, j⟩).trans (congrArg r' ?_))).trans (Nat.le_add_left _ _)
      exact (up (Γ.enc a) (has_injective_code.cd j) (2 * has_injective_code.cd j + 1) (by omega)).symm
  · have m' := morphism_composition_predicate_morphism_family_closure K (left_projection_relation K Γ fun a => J a ⊕ J' a) m
    refine vanishing_property_congruence (approx_of_leq_R K (tuple_l_a_P_Q_R K (indexed_family_pullback_along_sigma K m' t) (eval_preserves_boundedness K v m' h hx) (eval_preserves_boundedness K v m' h' hx)) (value_function_pullback_along_sigma K m (snd_on_left_injection K Γ fun a => J a ⊕ J' a))) fun b => ?_
    show eval (x b) (Sum.elim _ _ (σ b).2) = Sum.elim _ _ (σ b).2
    rcases (σ b).2 with j | j <;> rfl

theorem common_zero_set_is_bounded : valuation_compatible_data Γ fun a => {x | x ≠ 0 ∧ ∀ j, eval x (G a j) = 0} :=
  and_of_pred K (analytic_not K (measurable_pointwise_eq K (indexed_family_pullback_along_sigma K (index_map_apply K Γ V) v) (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ V) (y := fun _ _ => 0) (constant_bound_in_T K _)))
    (prop_val_forall_sigma_left K (indexed_family_pullback_along_sigma K (index_map_apply K Γ V) t) (eq K (eval_preserves_boundedness K v (index_map_apply K Γ V) h (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ V)) (constant_bound_in_T K _)))

omit t [∀ a, Fintype (J a)] in
theorem jacobian_determinant_is_bounded (equiv_fin_to_finsupp : uniform_bound_properties) {c : Γ.α → ℕ} (hc : prime_ideal_with_homogeneous_conditions Γ c) :
    transcendence_period_bounds (Γ.index_reindexing_map fun a => (Fin (c a) → J a) × (Fin (c a) → V a)) fun z =>
      (Matrix.of fun i j => pderiv (z.2.2 j) (G z.1 (z.2.1 i))).det :=
  family_closed_under_substitution K (G := fun a (u : (Fin (c a) → J a) × (Fin (c a) → V a)) => (Matrix.of fun i j => pderiv (u.2 j) (G a (u.1 i))).det)
    fun _ σ m u hu => det_of_bounded_matrix_is_bounded K (indexed_family_pullback_along_sigma K m v) equiv_fin_to_finsupp (M := fun b w => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) (natural_transform_pullback_morphism K m hc)
      (family_closed_under_substitution K (G := fun b (w : Fin (c (σ b)) × Fin (c (σ b))) => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) fun _ _ m' _ hw =>
        measurable_pderiv_polynomial K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') v) (component_extraction_from_product_family K (morphism_composition_predicate_morphism_family_closure K m m') h (measurable_apply_x K (value_function_pullback_along_sigma K m' (measurable_pair_projections K hu).1) (measurable_pair_projections K hw).1))
          (measurable_apply_x K (value_function_pullback_along_sigma K m' (measurable_pair_projections K hu).2) (measurable_pair_projections K hw).2))

end ideal_saturation_main_theorems.E.zmod_two
