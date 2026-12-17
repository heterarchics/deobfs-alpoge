import Proofs.int_to_complex_poly_map
import Proofs.predicate_context_algebra
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace derivation_frame_existence.primcodable_structure.parametric_vanishing_property
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms
variable {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] {n b : Γ.α → ℕ} {F G : Γ.α → ℂ} {x y : ∀ a, ι a → ℂ}
def weighted_family_vanishing_sum_property (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] (c : ∀ a, ι a → ℤ) : Prop := vec_2 Γ fun a i => (c a i : ℂ)
def transcendence_degree_inequalities (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] (P : ∀ a, MvPolynomial (ι a) ℤ) : Prop := transcendence_period_bounds Γ fun a => mv_poly_zero_coeff (P a)
theorem vanishing_property_congruence (h : bounded_degree_condition_witness_weighted_valuation Γ F) (e : ∀ a, F a = G a) : bounded_degree_condition_witness_weighted_valuation Γ G := (_root_.funext e : F = G) ▸ h
theorem definable_mv_poly_congr {A B : ∀ a, MvPolynomial (ι a) ℂ} (h : transcendence_period_bounds Γ A) (e : ∀ a, A a = B a) : transcendence_period_bounds Γ B := (_root_.funext e : A = B) ▸ h
variable (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure)
include K
theorem commutator_kronecker (h : bounded_degree_condition_witness_weighted_valuation Γ F) (h' : bounded_degree_condition_witness_weighted_valuation Γ G) : bounded_degree_condition_witness_weighted_valuation Γ fun a => F a + G a := (K.morphism_encodability_closure.1 Γ F G h h').2.1
theorem definable_complex_one : bounded_degree_condition_witness_weighted_valuation Γ fun _ => (1 : ℂ) := vanishing_property_congruence (K.morphism_encodability_closure.2.1 Γ (fun _ => 1) (commutator_N_d (1 : ℤ))) fun _ => Int.cast_one
theorem definable_index_eq {i j : ∀ a, ι a} (h : flatness_data Γ i) (h' : flatness_data Γ j) : formula_in_context Γ fun a => i a = j a :=
  K.measurable_instance.2.1 Γ _ (((K.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.1 j h')
theorem definable_none_option : flatness_data Γ fun a => (none : Option (ι a)) := (K.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.2.2.2.2.2
theorem definable_some_option {i : ∀ a, ι a} (h : flatness_data Γ i) : flatness_data Γ fun a => some (i a) := ((K.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).1
theorem definable_int_cast_index {i : ∀ a, ι a} (h : flatness_data Γ i) (h' : prime_ideal_with_homogeneous_conditions Γ n) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ((eval_composed_with_w_is_zero (n a) (i a) : ℤ) : ℂ) :=
  K.morphism_encodability_closure.2.1 Γ _ (((K.bprime_vanishes_on_shifted_rep Γ ι ι fun _ => 0).2.2.2.2.2.2.1 i h).2.2.2.2 n h')
theorem definable_nat_exponent_function (h' : prime_ideal_with_homogeneous_conditions Γ n) : weighted_family_vanishing_sum_property Γ fun a (i : ι a) => eval_composed_with_w_is_zero (n a) i :=
  analytic_definable_of_substitution K (x := fun a (i : ι a) => ((eval_composed_with_w_is_zero (n a) i : ℤ) : ℂ)) fun _ _ m _ hi => (definable_int_cast_index K hi (natural_transform_pullback_morphism K m h') :)
theorem definable_int_mv_poly_reindex (m : homogeneous_injective_system Γ Δ σ) {P : ∀ a, MvPolynomial (ι a) ℤ} (h : transcendence_degree_inequalities Γ P) : transcendence_degree_inequalities Δ fun c => P (σ c) := by
  unfold transcendence_degree_inequalities at h ⊢
  exact (mv_polynomial_family_pullback_morphism K m h :)
variable [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι)
include t
theorem definable_bounded_exponent_predicate (hn : prime_ideal_with_homogeneous_conditions Γ n) {Φ : ∀ a, (ι a → ℤ) → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ c : ∀ b, ι (σ b) → ℤ, weighted_family_vanishing_sum_property Δ c → formula_in_context Δ fun b => Φ (σ b) (c b)) :
    formula_in_context Γ fun a => ∃ c : ι a → ℤ, (∀ i, (c i).natAbs ≤ n a) ∧ Φ a c := by
  have d := projection_preserves_finite K (Γ := Γ) (ι := fun _ => ℕ)
  have z := definable_nat_exponent_function K (Γ := Γ.index_reindexing_map fun _ => ℕ) (ι := fun z => ι z.1) d
  have f := h (Γ.index_reindexing_map fun _ => ℕ) Sigma.fst (sigma_fst_is_nat_fn K) _ z
  exact (K.bdd Γ ι t n hn).2 Φ f
theorem definable_complex_symmetric_function (hn : prime_ideal_with_homogeneous_conditions Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℂ} (h : vec_2 Γ c) : transcendence_period_bounds Γ fun a => mv_poly_from_option_function (c a) := ((K.map_aeval_2 Γ ι t).1 n hn).2.1 c h
theorem definable_int_symmetric_function (hn : prime_ideal_with_homogeneous_conditions Γ n) {c : ∀ a, (Fin (n a) → Option (ι a)) → ℤ} (h : weighted_family_vanishing_sum_property Γ c) : transcendence_degree_inequalities Γ fun a => over_implies (c a) :=
  definable_mv_poly_congr (definable_complex_symmetric_function K t hn (c := fun a w => (c a w : ℂ)) h) fun a => cast_int_to_complex (c a)
theorem definable_bounded_degree_predicate (hb : prime_ideal_with_homogeneous_conditions Γ b) {Φ : ∀ a, MvPolynomial (ι a) ℤ → Prop}
    (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ P : ∀ c, MvPolynomial (ι (σ c)) ℤ, transcendence_degree_inequalities Δ P → formula_in_context Δ fun c => Φ (σ c) (P c)) : formula_in_context Γ fun a => ∃ P, galois_setting (b a) P ∧ Φ a P := by
  have y := pi_fin_is_finite_family K (option_preserves_finite_family K t) hb
  refine pred_iff_subst (definable_bounded_exponent_predicate K y hb (Φ := fun a c => Φ a (over_implies c)) fun Δ σ m c hc => ?_) fun a => mem_span_power_iff (Φ a)
  have t' := index_family_pullback_morphism K m t
  have b' := natural_transform_pullback_morphism K m hb
  have p := definable_int_symmetric_function K t' b' hc
  exact h Δ σ m _ p
theorem definable_eval_complex {A : ∀ a, MvPolynomial (ι a) ℂ} (h : transcendence_period_bounds Γ A) (hx : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => eval (x a) (A a) :=
  (K.morphism_encodability_closure.2.2.2 Γ ι t x hx).2.2.2.2.1 (fun a y => eval y (A a)) h.2
theorem definable_partial_derivative {A : ∀ a, MvPolynomial (ι a) ℂ} (h : transcendence_period_bounds Γ A) {i : ∀ a, ι a} (hi : flatness_data Γ i) : transcendence_period_bounds Γ fun a => pderiv (i a) (A a) := ((K.map_aeval_2 Γ ι t).2 A h).1 i hi
theorem definable_aeval_int {P : ∀ a, MvPolynomial (ι a) ℤ} (h : transcendence_degree_inequalities Γ P) (hx : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun a => aeval (x a) (P a) :=
  vanishing_property_congruence (definable_eval_complex K t (A := fun a => mv_poly_zero_coeff (P a)) h hx) fun a => eval_int_to_complex_eq_aeval (x a) (P a)
theorem pderiv_preserves_parametric_family {P : ∀ a, MvPolynomial (ι a) ℤ} (h : transcendence_degree_inequalities Γ P) {i : ∀ a, ι a} (hi : flatness_data Γ i) : transcendence_degree_inequalities Γ fun a => pderiv (i a) (P a) :=
  definable_mv_poly_congr (definable_partial_derivative K t (A := fun a => mv_poly_zero_coeff (P a)) h hi) fun a => pderiv_commutes_int_to_complex (i a) (P a)
theorem coeff_family_is_parametric {A : ∀ a, MvPolynomial (ι a) ℂ} (h : transcendence_period_bounds Γ A) (h' : bounded_degree_condition_witness_weighted_valuation Γ F) : formula_in_context Γ fun a => ∃ m, (A a).coeff m = F a := by
  have s := ((K.map_aeval_2 Γ ι t).2 A h).2.1
  have v : vec_2 Γ fun a (_ : Unit) => F a := (function_pullback_morphism K (sigma_fst_is_nat_fn K (Γ := Γ) (ι := fun _ => Unit)) h' :)
  exact (membership_predicate_from_set_family K (unit_is_type_fn K) s v :)
theorem option_elim_parametric (h : bounded_degree_condition_witness_weighted_valuation Γ F) (hx : vec_2 Γ x) : vec_2 Γ fun a (o : Option (ι a)) => o.elim (F a) (x a) := by
  classical
  have v : vec_2 Γ fun a (o : Option (ι a)) => o.elim 1 (x a) := (K.morphism_encodability_closure.2.2.2 Γ ι t x hx).2.2.1
  refine analytic_definable_of_substitution K (x := fun a (o : Option (ι a)) => o.elim (F a) (x a)) fun Δ σ m o ho => ?_
  have a1 := function_pullback_morphism K m h
  have a2 := compose_finite_morphism_finite_family K m v ho
  have a3 := definable_index_eq K ho (definable_none_option K (Γ := Δ) (ι := fun c => ι (σ c)))
  refine vanishing_property_congruence ((K.morphism_encodability_closure.1 Δ _ _ a1 a2).2.2.2.2.2 _ a3) fun c => ?_
  show (if o c = none then F (σ c) else (o c).elim 1 (x (σ c))) = (o c).elim (F (σ c)) (x (σ c))
  cases o c <;> simp

theorem val_parametric (hb : prime_ideal_with_homogeneous_conditions Γ b) (hy : vec_2 Γ y) (h : bounded_degree_condition_witness_weighted_valuation Γ F) : formula_in_context Γ fun a => Val (b a) (y a) (F a) :=
  definable_bounded_degree_predicate K t hb (Φ := fun a P => aeval (y a) P = F a) fun Δ σ m P hP => by
    have t' := index_family_pullback_morphism K m t
    have y' := element_family_pullback_morphism K m hy
    have a1 := definable_aeval_int K t' hP y'
    have a2 := function_pullback_morphism K m h
    exact (bool_eq_definable K a1 a2 :)
theorem parametric_composite_op1 (hb : prime_ideal_with_homogeneous_conditions Γ b) (hy : vec_2 Γ y) (h : bounded_degree_condition_witness_weighted_valuation Γ F) : formula_in_context Γ fun a => scaled_val_at_bound (b a) (y a) (F a) :=
  complex_existence_transfer K (Φ := fun a s => s ≠ 0 ∧ Val (b a) (y a) s ∧ Val (b a) (y a) (s * F a)) fun Δ σ m s hs => by
    have t' := index_family_pullback_morphism K m t
    have b' := natural_transform_pullback_morphism K m hb
    have y' := element_family_pullback_morphism K m hy
    have f := bool_mul_definable K hs (function_pullback_morphism K m h)
    have a := and_of_pred K (not_of_pred K (poly_size_bound K hs)) (and_of_pred K (val_parametric K t' b' y' hs) (val_parametric K t' b' y' f))
    exact a
theorem parametric_composite_op2 (hb : prime_ideal_with_homogeneous_conditions Γ b) (hy : vec_2 Γ y) (h : bounded_degree_condition_witness_weighted_valuation Γ F) : formula_in_context Γ fun a => polynomial_data_structure (b a) (y a) (F a) :=
  function_existence_transfer K (fin_is_finite_family K hb) (Φ := fun a c => c ≠ 0 ∧ (∀ k, Val (b a) (y a) (c k)) ∧ ∑ k, c k * F a ^ (k : ℕ) = 0) fun Δ σ m c hc => by
    have b' := natural_transform_pullback_morphism K m hb
    have f := fin_is_finite_family K b'
    have a1 := not_of_pred K (zero_set_ae K f hc)
    have a2 : formula_in_context Δ fun z => ∀ k, Val (b (σ z)) (y (σ z)) (c z k) :=
      decidable_forall_sigma K f (Φ := fun z k => Val (b (σ z)) (y (σ z)) (c z k)) fun Θ τ m' k hk => by
        have M := morphism_composition_predicate_morphism_family_closure K m m'
        have t₂ := index_family_pullback_morphism K M t
        have b₂ := natural_transform_pullback_morphism K M hb
        have y₂ := element_family_pullback_morphism K M hy
        have c₂ := compose_finite_morphism_finite_family K m' hc hk
        exact (val_parametric K t₂ b₂ y₂ c₂ :)
    have a3 : bounded_degree_condition_witness_weighted_valuation Δ fun z => ∑ k, c z k * F (σ z) ^ (k : ℕ) :=
      bounded_sum_transfer K f (Φ := fun z k => c z k * F (σ z) ^ (k : ℕ)) fun Θ τ m' k hk => by
        have M := morphism_composition_predicate_morphism_family_closure K m m'
        have c₂ := compose_finite_morphism_finite_family K m' hc hk
        have k' : prime_ideal_with_homogeneous_conditions Θ fun z => (k z).1 := (fin_val_definable_iff K (n := fun z => b (σ (τ z)))).1 hk
        have f₂ := function_pullback_morphism K M h
        exact (bool_mul_definable K c₂ (bool_pow_definable K f₂ k') :)
    have a := and_of_pred K a1 (and_of_pred K a2 (poly_size_bound K a3))
    exact a
theorem parametric_binary_op (hb : prime_ideal_with_homogeneous_conditions Γ b) (hy : vec_2 Γ y) : formula_in_context Γ fun a => independent_pair_structure (b a) (y a) := by
  refine pred_iff_subst (not_of_pred K (definable_bounded_degree_predicate K t hb (Φ := fun a P => aeval (y a) P = 0 ∧ ¬ ∀ x : ι a → ℂ, aeval x P = 0) fun Δ σ m P hP => ?_)) fun a => nonvanishing_poly_iff (b a) (y a)
  have t' := index_family_pullback_morphism K m t
  have y' := element_family_pullback_morphism K m hy
  have a1 := poly_size_bound K (definable_aeval_int K t' hP y')
  have a2 : formula_in_context Δ fun z => ∀ x : ι (σ z) → ℂ, aeval x (P z) = 0 :=
    decidable_forall_pi K t' (Φ := fun z x => aeval x (P z) = 0) fun Θ τ m' x hx => by
      have t₂ := index_family_pullback_morphism K m' t'
      have P₂ := definable_int_mv_poly_reindex K m' hP
      exact (poly_size_bound K (definable_aeval_int K t₂ P₂ hx) :)
  exact (and_of_pred K a1 (not_of_pred K a2) :)
theorem parametric_quaternary_op (hb : prime_ideal_with_homogeneous_conditions Γ b) (hy : vec_2 Γ y) (h : bounded_degree_condition_witness_weighted_valuation Γ F) (hx : vec_2 Γ x) : formula_in_context Γ fun a => local_solution_data_group_action_analytic_solution (b a) (y a) (F a) (x a) := by
  have o := option_preserves_finite_family K t
  have e := option_elim_parametric K t h hy
  obtain ⟨z, hz, int_mv_polynomial_eval⟩ : ∃ z : ∀ a, Option (ι a) → ℂ, vec_2 Γ z ∧ ∀ a, z a = fun o : Option (ι a) => o.elim (F a) (y a) := ⟨_, e, fun _ => rfl⟩
  refine pred_iff_subst (definable_bounded_degree_predicate K o hb (Φ := fun a R => aeval (z a) R = 0 ∧ aeval (z a) (pderiv none R) ≠ 0 ∧
    ∀ i, aeval (z a) (pderiv (some i) R) + x a i * aeval (z a) (pderiv none R) = 0) fun Δ σ m R hR => ?_) fun a => by rw [int_mv_polynomial_eval]; exact Iff.rfl
  have t' := index_family_pullback_morphism K m t
  have o' := option_preserves_finite_family K t'
  have z' := element_family_pullback_morphism K m hz
  have a1 := poly_size_bound K (definable_aeval_int K o' hR z')
  have d := definable_aeval_int K o' (pderiv_preserves_parametric_family K o' hR (definable_none_option K (Γ := Δ) (ι := fun c => ι (σ c)))) z'
  have a3 : formula_in_context Δ fun c => ∀ i, aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0 :=
    decidable_forall_sigma K t' (Φ := fun c i => aeval (z (σ c)) (pderiv (some i) (R c)) + x (σ c) i * aeval (z (σ c)) (pderiv none (R c)) = 0) fun Θ τ m' i hi => by
      have M := morphism_composition_predicate_morphism_family_closure K m m'
      have o₂ := index_family_pullback_morphism K M o
      have z₂ := element_family_pullback_morphism K M hz
      have R₂ := definable_int_mv_poly_reindex K m' hR
      have s := definable_some_option K hi
      have box_power := definable_aeval_int K o₂ (pderiv_preserves_parametric_family K o₂ R₂ s) z₂
      have box_scalar_multiple := compose_finite_morphism_finite_family K M hx hi
      have card_le_two_pow_threshold := function_pullback_morphism K m' d
      exact (poly_size_bound K (commutator_kronecker K box_power (bool_mul_definable K box_scalar_multiple card_le_two_pow_threshold)) :)
  have a := and_of_pred K a1 (and_of_pred K (not_of_pred K (poly_size_bound K d)) a3)
  exact a
end derivation_frame_existence.primcodable_structure.parametric_vanishing_property

namespace derivation_frame_existence.primcodable_structure.parametric_vanishing_property
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms
variable (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {n : Γ.α → ℕ} (hn : prime_ideal_with_homogeneous_conditions Γ n)
include K hn

theorem taylor_coeff_family_parametric {d N : Γ.α → ℕ} (hd : prime_ideal_with_homogeneous_conditions Γ d) {y : ∀ a, extended_index_type_sieve_bilinear_intersection_axioms (n a) (d a) (N a) → ℂ} (hy : vec_2 Γ y) : transcendence_period_bounds Γ fun a => degree_bounded_polynomial (y a) := by
  refine ⟨⟨d, hd, fun a => total_degree_bound_parametric_vanishing_property (y a)⟩, ?_⟩
  have m := sigma_fst_is_type_fn K (Γ := Γ) (ι := fun a => Fin (n a))
  have f := index_family_pullback_morphism K m (fin_is_finite_family K hn)
  have d' := natural_transform_pullback_morphism K m hd
  have c := element_family_pullback_morphism K m (family_restrict_to_inl K hy)
  have x := second_projection_is_family K (Γ := Γ) (ι := fun a => Fin (n a))
  have a := linear_combination_summable K f d' x c
  exact vanishing_property_congruence a fun z => eval_expansion (y z.1) z.2

theorem taylor_eval_family_parametric {d N : Γ.α → ℕ} (hd : prime_ideal_with_homogeneous_conditions Γ d) (hN : prime_ideal_with_homogeneous_conditions Γ N) {y : ∀ a, extended_index_type_sieve_bilinear_intersection_axioms (n a) (d a) (N a) → ℂ} (hy : vec_2 Γ y) : formula_in_context Γ fun a => multivariate_ideal_membership (y a) := by
  have f := fin_is_finite_family K hn
  have p := taylor_coeff_family_parametric K hn hd hy
  have r := family_restrict_to_inr K hy
  refine pred_iff_subst (decidable_forall_sigma K f (Φ := fun a i => ∀ x : Fin (n a) → ℂ, x i ^ N a = ∑ j, eval x (mv_poly_from_option_function fun w => y a (.inr ((i, j), w))) * eval x (pderiv j (degree_bounded_polynomial (y a))))
    fun Δ σ m i hi => ?_) fun a => iff_power_identity (y a)
  have f₁ := index_family_pullback_morphism K m f
  refine decidable_forall_pi K f₁ (Φ := fun c x => x (i c) ^ N (σ c) = ∑ j, eval x (mv_poly_from_option_function fun w => y (σ c) (.inr ((i c, j), w))) * eval x (pderiv j (degree_bounded_polynomial (y (σ c)))))
    fun Θ τ m' x hx => ?_
  have M := morphism_composition_predicate_morphism_family_closure K m m'
  have f₂ := index_family_pullback_morphism K M f
  have i₂ := reindex_preserves_finite K m' hi
  have N₂ := natural_transform_pullback_morphism K M hN
  have a1 := bool_pow_definable K (evaluate_finite_family K hx i₂) N₂
  have a2 : bounded_degree_condition_witness_weighted_valuation Θ fun c => ∑ j, eval (x c) (mv_poly_from_option_function fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (degree_bounded_polynomial (y (σ (τ c))))) :=
    bounded_sum_transfer K f₂ (Φ := fun c j => eval (x c) (mv_poly_from_option_function fun w => y (σ (τ c)) (.inr ((i (τ c), j), w))) * eval (x c) (pderiv j (degree_bounded_polynomial (y (σ (τ c))))))
      fun Λ ρ m'' j hj => by
        have M' := morphism_composition_predicate_morphism_family_closure K M m''
        have f₃ := index_family_pullback_morphism K M' f
        have N₃ := natural_transform_pullback_morphism K M' hN
        have x₃ := element_family_pullback_morphism K m'' hx
        have i₃ := reindex_preserves_finite K m'' i₂
        have r₃ := element_family_pullback_morphism K M' r
        have p₃ := mv_polynomial_family_pullback_morphism K M' p
        have q := pair_definable_intro K i₃ hj
        have c := reindex_family_by_selection K r₃ q
        have box_power := definable_eval_complex K f₃ (definable_complex_symmetric_function K f₃ N₃ c) x₃
        have box_scalar_multiple := definable_eval_complex K f₃ (definable_partial_derivative K f₃ p₃ hj) x₃
        exact (bool_mul_definable K box_power box_scalar_multiple :)
  exact (bool_eq_definable K a1 a2 :)

theorem subst_matrix_preserves_parametric {g : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : matrix_weighted_bound_property Γ g) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : transcendence_period_bounds Γ F) :
    transcendence_period_bounds Γ fun a => subst (Matrix.of (g a)) (F a) := by
  have f := fin_is_finite_family K hn
  obtain ⟨N, hN, h⟩ := hF.1
  refine ⟨⟨N, hN, fun a => (subst_total_degree_leq_parametric_vanishing_property _ _).trans (h a)⟩, ?_⟩
  have m := sigma_fst_is_type_fn K (Γ := Γ) (ι := fun a => Fin (n a))
  have f₁ := index_family_pullback_morphism K m f
  have g₁ := analytic_substitution K m hg
  have F₁ := mv_polynomial_family_pullback_morphism K m hF
  have x := second_projection_is_family K (Γ := Γ) (ι := fun a => Fin (n a))
  have v : vec_2 (Γ.element_family_pullback_morphism fun a => Fin (n a)) fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j :=
    analytic_definable_of_substitution K (Γ := Γ.element_family_pullback_morphism fun a => Fin (n a)) (x := fun z (i : Fin (n z.1)) => ∑ j, g z.1 i j * z.2 j) fun Δ σ m' i hi => by
      have f₂ := index_family_pullback_morphism K m' f₁
      have r := analytic_eval_definable K (analytic_substitution K m' g₁) hi
      have x₂ := element_family_pullback_morphism K m' x
      refine bounded_sum_transfer K f₂ (Φ := fun c j => g (σ c).1 (i c) j * (σ c).2 j) fun Θ τ m'' j hj => ?_
      have box_power := compose_finite_morphism_finite_family K m'' r hj
      have box_scalar_multiple := compose_finite_morphism_finite_family K m'' x₂ hj
      exact (bool_mul_definable K box_power box_scalar_multiple :)
  have a := definable_eval_complex K f₁ F₁ v
  exact vanishing_property_congruence a fun z => eval_linear_subst_eq_subst_matrix (g z.1) (F z.1) z.2

theorem matrix_inverse_parametric {g g' : ∀ a, Fin (n a) → Fin (n a) → ℂ} (hg : matrix_weighted_bound_property Γ g) (hg' : matrix_weighted_bound_property Γ g') :
    formula_in_context Γ fun a => ∀ i k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0) := by
  have f := fin_is_finite_family K hn
  refine decidable_forall_sigma K f (Φ := fun a i => ∀ k, (i = k → ∑ j, g a i j * g' a j k = 1) ∧ (¬ i = k → ∑ j, g a i j * g' a j k = 0)) fun Δ σ m i hi => ?_
  have f₁ := index_family_pullback_morphism K m f
  refine decidable_forall_sigma K f₁ (Φ := fun c k => (i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 1) ∧ (¬ i c = k → ∑ j, g (σ c) (i c) j * g' (σ c) j k = 0))
    fun Θ τ m' k hk => ?_
  have M := morphism_composition_predicate_morphism_family_closure K m m'
  have f₂ := index_family_pullback_morphism K M f
  have i₂ := reindex_preserves_finite K m' hi
  have e := definable_index_eq K i₂ hk
  have s : bounded_degree_condition_witness_weighted_valuation Θ fun c => ∑ j, g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c) :=
    bounded_sum_transfer K f₂ (Φ := fun c j => g (σ (τ c)) (i (τ c)) j * g' (σ (τ c)) j (k c)) fun Λ ρ m'' j hj => by
      have M' := morphism_composition_predicate_morphism_family_closure K M m''
      have g₃ := analytic_substitution K M' hg
      have g₄ := analytic_substitution K M' hg'
      have i₃ := reindex_preserves_finite K m'' i₂
      have k₃ := reindex_preserves_finite K m'' hk
      have box_power := evaluate_finite_family K (analytic_eval_definable K g₃ i₃) hj
      have box_scalar_multiple := evaluate_finite_family K (analytic_eval_definable K g₄ hj) k₃
      exact (bool_mul_definable K box_power box_scalar_multiple :)
  have a := and_of_pred K (implies_of_pred K e (bool_eq_definable K s (definable_complex_one K))) (implies_of_pred K (not_of_pred K e) (poly_size_bound K s))
  exact a

theorem invertible_subst_coefficient_bound {ι : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, Fintype (ι a)] (t : adic_completion_fundamentals Γ ι) {b p : Γ.α → ℕ} (hb : prime_ideal_with_homogeneous_conditions Γ b) (hp : prime_ideal_with_homogeneous_conditions Γ p) {y : ∀ a, ι a → ℂ} (hy : vec_2 Γ y)
    {u : ∀ a, Fin (p a) → ℂ} (hu : vec_2 Γ u) {F : ∀ a, MvPolynomial (Fin (n a)) ℂ} (hF : transcendence_period_bounds Γ F) :
    formula_in_context Γ fun a => ∃ g g' : Matrix (Fin (n a)) (Fin (n a)) ℂ, g * g' = 1 ∧ (∀ i j, polynomial_data_structure (b a) (y a) (g i j)) ∧ ∀ α, polynomial_data_structure (b a) (u a) ((subst g (F a)).coeff α) := by
  have f := fin_is_finite_family K hn
  refine pred_iff_subst (bilinear_existence_transfer K f f (Φ := fun a g => ∃ g' : Fin (n a) → Fin (n a) → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧
    (∀ i j, polynomial_data_structure (b a) (y a) (g i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of g) (F a)).coeff m = v) → polynomial_data_structure (b a) (u a) v) fun Δ σ m g hg => ?_)
    fun a => matrix_invertibility_coefficient_transfer (b a) (F a) (y a) (u a)
  have f₁ := index_family_pullback_morphism K m f
  have n₁ := natural_transform_pullback_morphism K m hn
  have F₁ := mv_polynomial_family_pullback_morphism K m hF
  have s := subst_matrix_preserves_parametric K n₁ hg F₁
  have a2 : formula_in_context Δ fun c => ∀ i j, polynomial_data_structure (b (σ c)) (y (σ c)) (g c i j) :=
    decidable_forall_sigma K f₁ (Φ := fun c i => ∀ j, polynomial_data_structure (b (σ c)) (y (σ c)) (g c i j)) fun Θ τ m' i hi => by
      have M := morphism_composition_predicate_morphism_family_closure K m m'
      have f₂ := index_family_pullback_morphism K M f
      have r := analytic_eval_definable K (analytic_substitution K m' hg) hi
      refine decidable_forall_sigma K f₂ (Φ := fun c j => polynomial_data_structure (b (σ (τ c))) (y (σ (τ c))) (g (τ c) (i c) j)) fun Λ ρ m'' j hj => ?_
      have M' := morphism_composition_predicate_morphism_family_closure K M m''
      have t₃ := index_family_pullback_morphism K M' t
      have b₃ := natural_transform_pullback_morphism K M' hb
      have y₃ := element_family_pullback_morphism K M' hy
      have v := compose_finite_morphism_finite_family K m'' r hj
      exact (parametric_composite_op2 K t₃ b₃ y₃ v :)
  have a3 : formula_in_context Δ fun c => ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → polynomial_data_structure (b (σ c)) (u (σ c)) v :=
    complex_universal_transfer K (Φ := fun c v => (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → polynomial_data_structure (b (σ c)) (u (σ c)) v) fun Θ τ m' v ratio_le_sum_cross => by
      have M := morphism_composition_predicate_morphism_family_closure K m m'
      have f₂ := index_family_pullback_morphism K M f
      have s₂ := mv_polynomial_family_pullback_morphism K m' s
      have p₂ := index_family_pullback_morphism K M (fin_is_finite_family K hp)
      have b₂ := natural_transform_pullback_morphism K M hb
      have sum_problem_instance_parameters := element_family_pullback_morphism K M hu
      have box_power := coeff_family_is_parametric K f₂ s₂ ratio_le_sum_cross
      have box_scalar_multiple := parametric_composite_op2 K p₂ b₂ sum_problem_instance_parameters ratio_le_sum_cross
      exact (implies_of_pred K box_power box_scalar_multiple :)
  have a_le_t_minus_invR_times_J_with_Q := and_of_pred K a2 a3
  refine bilinear_existence_transfer K f₁ f₁ (Φ := fun c g' => (∀ i k, (i = k → ∑ j, g c i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g c i j * g' j k = 0)) ∧
    (∀ i j, polynomial_data_structure (b (σ c)) (y (σ c)) (g c i j)) ∧ ∀ v, (∃ m, (subst (Matrix.of (g c)) (F (σ c))).coeff m = v) → polynomial_data_structure (b (σ c)) (u (σ c)) v) fun Θ τ m' g' hg' => ?_
  have n₂ := natural_transform_pullback_morphism K m' n₁
  have g₂ := analytic_substitution K m' hg
  have box_power := matrix_inverse_parametric K n₂ g₂ hg'
  have box_scalar_multiple := predicate_pullback_morphism K m' a_le_t_minus_invR_times_J_with_Q
  exact (and_of_pred K box_power box_scalar_multiple :)
end derivation_frame_existence.primcodable_structure.parametric_vanishing_property

namespace derivation_frame_existence.primcodable_structure.parametric_vanishing_property
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms
theorem field_extension_valuation_closure (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) : valuation_closure_property := fun _ _ _ _ t _ _ _ hb hy h => ⟨val_parametric K t hb hy h, parametric_composite_op1 K t hb hy h, parametric_composite_op2 K t hb hy h⟩
theorem existence_of_t_and_pi (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) : polynomial_evaluation_closure := fun _ _ _ _ t _ _ hb hy => ⟨parametric_binary_op K t hb hy, fun _ _ h hx => parametric_quaternary_op K t hb hy h hx⟩
theorem field_extension_rational_function_closure (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) : rational_function_closure := by
  intro Γ n d N y hn hd hN hy
  have f := fin_is_finite_family K hn
  have a := sum_is_type_fn K (pi_fin_is_finite_family K f hd) (product_preserves_finite_family K (product_preserves_finite_family K f f) (pi_fin_is_finite_family K (option_preserves_finite_family K f) hN))
  exact ⟨a, taylor_coeff_family_parametric K hn hd hy, taylor_eval_family_parametric K hn hd hN hy⟩
theorem pointwise_has_witness (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) (fr : power_series_closure) : multivariate_polynomial_closure := by
  intro Γ ι _ _ t E b n y F hE hb hn hy hF
  unfold polynomial_approximation_property_computable_height_bounds_4
  refine bounded_nat_existence_transfer K hb fun Δ σ m p hp => ?_
  have f := fin_is_finite_family K hp
  refine function_existence_transfer K f fun Θ τ m' u hu => ?_
  have M := morphism_composition_predicate_morphism_family_closure K m m'
  have t₂ := index_family_pullback_morphism K M t
  have E₂ := natural_transform_pullback_morphism K M hE
  have b₂ := natural_transform_pullback_morphism K M hb
  have n₂ := natural_transform_pullback_morphism K M hn
  have p₂ := natural_transform_pullback_morphism K m' hp
  have y₂ := element_family_pullback_morphism K M hy
  have F₂ := mv_polynomial_family_pullback_morphism K M hF
  have a1 := fr Θ _ t₂ _ _ _ _ u E₂ b₂ p₂ y₂ hu
  have a2 := invertible_subst_coefficient_bound K n₂ t₂ b₂ p₂ y₂ hu F₂
  exact (and_of_pred K a1 a2 :)
end derivation_frame_existence.primcodable_structure.parametric_vanishing_property
