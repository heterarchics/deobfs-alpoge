module
public import Proofs.norm_height_bound_steps
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_implications.is_fixed bounded_height_framework.V.algebraic_independence_bounding

abbrev case_type_variables (ζ φ : Type) : Type :=
  (φ × Bool) × Bool ⊕ (φ × Bool) × Bool × ζ ⊕ (φ × Bool) ⊕ (φ × Bool) ⊕ Fin 3

abbrev case_type_two (ι φ : Type) : Type := ι ⊕ φ ⊕ (φ × Bool) × Bool ⊕ Fin 2

namespace case_type_variables
variable {ζ φ : Type}

abbrev case_inl_pair (f : φ × Bool) (s : Bool) : case_type_variables ζ φ := .inl (f, s)
abbrev case_inr_inl_triple (f : φ × Bool) (s : Bool) (i : ζ) : case_type_variables ζ φ := .inr (.inl (f, s, i))
abbrev var_of_pair_inl (f : φ × Bool) : case_type_variables ζ φ := .inr (.inr (.inl f))
abbrev var_of_pair_inr (f : φ × Bool) : case_type_variables ζ φ := .inr (.inr (.inr (.inl f)))
abbrev var_zero_case_type_variables : case_type_variables ζ φ := .inr (.inr (.inr (.inr 0)))
abbrev var_one_case_type_variables : case_type_variables ζ φ := .inr (.inr (.inr (.inr 1)))
abbrev var_two_case_type_variables : case_type_variables ζ φ := .inr (.inr (.inr (.inr 2)))

end case_type_variables

namespace case_type_two
variable {ι φ : Type}

abbrev index_var_inl (l : ι) : case_type_two ι φ := .inl l
abbrev index_var_inr (f : φ) : case_type_two ι φ := .inr (.inl f)
abbrev index_var_pair (f : φ × Bool) (s : Bool) : case_type_two ι φ := .inr (.inr (.inl (f, s)))
abbrev index_var_zero : case_type_two ι φ := .inr (.inr (.inr 0))
abbrev index_var_one : case_type_two ι φ := .inr (.inr (.inr 1))

end case_type_two

open case_type_variables case_type_two

variable {ι ζ φ : Type} [Fintype φ]

def def_A_polynomial (A : ℕ) : MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ :=
  ∑ f : φ × Bool, X (.inl (var_of_pair_inl f)) * X (.inl (case_inl_pair f true)) ^ A * X (.inr (index_var_inr f.1))

abbrev relation_index_type (ζ φ : Type) : Type :=
  φ ⊕ (φ × Bool) × Bool ⊕ Bool ⊕ (φ × Bool) × Bool × ζ ⊕ Unit

def relation_polynomials (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    relation_index_type ζ φ → MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ
  | .inl f => X (.inr (index_var_inr f)) * X (.inr (index_var_inl (β f))) - 1
  | .inr (.inl q) => X (.inl (case_inl_pair q.1 q.2)) * X (.inr (index_var_pair q.1 q.2)) - 1
  | .inr (.inr (.inl false)) => X (.inl var_one_case_type_variables) * X (.inr index_var_zero) - 1
  | .inr (.inr (.inl true)) => X (.inr index_var_one) * def_A_polynomial A - 1
  | .inr (.inr (.inr (.inl q))) => X (.inl (case_inr_inl_triple q.1 q.2.1 q.2.2)) -
      X (.inl (case_inl_pair q.1 q.2.1)) * X (.inr (index_var_inl (z q.1.1 q.2.2)))
  | .inr (.inr (.inr (.inr _))) => X (.inl var_one_case_type_variables) * def_A_polynomial A - X (.inl var_zero_case_type_variables) *
      (∑ f : φ × Bool, X (.inl (var_of_pair_inr f)) * X (.inl (case_inl_pair f false)) ^ A *
        X (.inr (index_var_inr f.1)) + X (.inl var_two_case_type_variables) * def_A_polynomial A)

def extended_set (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (A : ℕ) :
    Set (MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ) :=
  rename (fun l => Sum.inr (index_var_inl l)) '' S ∪ Set.range (relation_polynomials z β A)

theorem vanishes_iff_eval {σ R : Type} [CommRing R] (T : Set (MvPolynomial σ ℤ)) (x : σ → R) :
    ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span T) x ↔ common_zeros_of_set T x := by
  refine ⟨fun h q hq => h q (Ideal.subset_span hq), fun h q hq => ?_⟩
  have hle : Ideal.span T ≤ RingHom.ker (aeval x : MvPolynomial σ ℤ →ₐ[ℤ] R).toRingHom :=
    Ideal.span_le.2 fun q hq => (RingHom.mem_ker).2 (h q hq)
  exact (RingHom.mem_ker).1 (hle hq)

theorem extended_vanishing_iff {R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} (x : case_type_variables ζ φ ⊕ case_type_two ι φ → R) :
    common_zeros_of_set (extended_set S z β A) x ↔
      common_zeros_of_set S (fun l => x (.inr (index_var_inl l))) ∧ ∀ r, aeval x (relation_polynomials z β A r) = 0 := by
  refine ⟨fun h => ⟨fun q hq => ?_, fun r => h _ (Or.inr ⟨r, rfl⟩)⟩, ?_⟩
  · have := h _ (Or.inl ⟨q, hq, rfl⟩)
    rwa [aeval_rename] at this
  · rintro ⟨hS, hr⟩ _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
    · rw [aeval_rename]
      exact hS q hq
    · exact hr r

theorem auxiliary_height_bound_transfer {F : Type} [Field F] [NumberField F] {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {A : ℕ} {t : ι → F} (hS : common_zeros_of_set S t) (hβ : ∀ f, t (β f) ≠ 0)
    {n : φ × Bool → Bool → 𝓞 F} {w : φ × Bool → Bool → ζ → 𝓞 F} {y c : φ × Bool → 𝓞 F}
    {U M μ : 𝓞 F} {Θ : F} (hn : ∀ f s, n f s ≠ 0)
    (hw : ∀ f s i, (w f s i : F) = n f s * t (z f.1 i))
    (hM : M ≠ 0) (hΘ : Θ = ∑ f, (y f : F) * n f true ^ A / t (β f.1)) (h_cast_nonneg_3 : Θ ≠ 0)
    (hrel : (M : F) * Θ = U * (∑ f, (c f : F) * n f false ^ A / t (β f.1) + μ * Θ)) :
    common_zeros_of_set (extended_set S z β A)
      (Sum.elim (fun l : case_type_variables ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹])) := by
  have quadratic_form_real_part_nonnegativity : ∀ f s, (n f s : F) ≠ 0 := fun f s => by exact_mod_cast hn f s
  have omega1_relation : (M : F) ≠ 0 := by exact_mod_cast hM
  refine (extended_vanishing_iff _).2 ⟨hS, ?_⟩
  have hθ : aeval (Sum.elim (fun l : case_type_variables ζ φ => ((Sum.elim (fun q => n q.1 q.2) <|
        Sum.elim (fun q => w q.1 q.2.1 q.2.2) <| Sum.elim y <| Sum.elim c ![U, M, μ]) l : F))
      (Sum.elim t <| Sum.elim (fun f => (t (β f))⁻¹) <|
        Sum.elim (fun q => ((n q.1 q.2 : F))⁻¹) ![(M : F)⁻¹, Θ⁻¹]))
      (def_A_polynomial A : MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ) = Θ := by
    simp [def_A_polynomial, hΘ, div_eq_mul_inv]
  rintro (f | q | (_ | _) | q | _) <;>
    simp only [relation_polynomials, map_sub, map_add, map_mul, map_one, aeval_X, hθ]
  · simp [hβ]
  · simp [quadratic_form_real_part_nonnegativity]
  · simp [omega1_relation]
  · simp [h_cast_nonneg_3]
  · simp [hw]
  · rw [sub_eq_zero]
    simpa [map_sum, div_eq_mul_inv] using hrel

section degrees
variable {p : ℕ} {L K : Type} [Field K]

private theorem coeff_zero_of_witt_poly (l : L) :
    (teichm_ller_lift p (fun _ : L => 2) K l).coeff 0 = X (⟨(l, 0), two_pos⟩ : tree_node_tree_pullback_submodule fun _ : L => 2) := by
  simp [teichm_ller_lift]
  rfl

private def witt_vector_coefficient_power (p : ℕ) (K : Type) [Field K] (l : L) : computable_with_exp_bound K fun _ : L => 2 :=
  (teichm_ller_lift p (fun _ : L => 2) K l).coeff 0 ^ p

private theorem ev_ghost_component [Fact p.Prime] {S : Type} [CommRing S] [Algebra K S] (x : tree_truncation_data p L S)
    (l : L) : ev K _ x (witt_vector_coefficient_power p K l) = (x l).coeff 0 ^ p := by
  rw [witt_vector_coefficient_power, map_pow, coeff_zero_of_witt_poly]
  exact congrArg (· ^ p) (aeval_X _ _)

private theorem witt_vector_coeff_in_ideal [Fact p.Prime] (ω : L → ℝ) (l : L) :
    witt_vector_coefficient_power p K l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : L => 2) K ω (ω l) := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have frame_derivative_formula : a ∈ (X (⟨(l, 0), two_pos⟩ : tree_node_tree_pullback_submodule fun _ : L => 2) ^ p : computable_with_exp_bound K fun _ : L => 2).support := by
    rwa [witt_vector_coefficient_power, coeff_zero_of_witt_poly] at ha
  rw [support_X_pow] at frame_derivative_formula
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finset.mem_singleton.1 frame_derivative_formula]
  unfold degree_2
  erw [Finsupp.weight_single]
  simp only [monomial_weight, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp
  ring

private theorem height_set_monotone_bound [Fact p.Prime] {ω : L → ℝ} {s γ : ℝ} (h : ∀ l, ω l ≤ s)
    {Q : computable_with_exp_bound K fun _ : L => 2} (hQ : Q ∈ weight_eq_submodule p (fun _ : L => 2) K 1 γ) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : L => 2) K ω (s * γ) := by
  refine mem_closed_sublevel_iff.2 fun a ha => (degree_monotone_subspace h a).trans_eq ?_
  rw [← mem_valuation_set_iff_val_eq.1 hQ a ha, degree_2, degree_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [nsmul_eq_mul, Pi.one_apply]; ring

private theorem height_set_monotone_gamma [Fact p.Prime] {ω : L → ℝ} {γ γ' : ℝ} {Q : computable_with_exp_bound K fun _ : L => 2}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : L => 2) K ω γ) (h : γ ≤ γ') : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : L => 2) K ω γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

end degrees

private def option_elim_injection_map (f : φ × Bool) (s : Bool) : Option ζ → case_type_variables ζ φ :=
  fun o => o.elim (case_inl_pair f s) (case_inr_inl_triple f s)

omit [Fintype φ] in
private theorem option_elim_injection_map_injective (f : φ × Bool) (s : Bool) :
    Function.Injective (option_elim_injection_map (ζ := ζ) f s) := by
  rintro (_ | i) (_ | j) h <;> simp_all [option_elim_injection_map]

private theorem witt_vector_unit_coeff_nonzero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {a b : WittVector p S} (h : a * b = 1) : a.coeff 0 ≠ 0 := by
  intro h0
  have := congrArg (fun c : WittVector p S => c.coeff 0) h
  simp [WittVector.mul_coeff_zero, h0] at this

open probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2) in
theorem main_height_bound_from_ideal [Finite ζ] (iterate_satisfies_property : hypotheses) {S : Set (MvPolynomial ι ℤ)}
    {z : φ → ζ → ι} {β : φ → ι} {k : ℕ} (h_bound_97 : p_adic_independence_condition_linear_recurrence_and_polynomial_bounds (Ideal.span S) z β k) {k' : ℕ}
    {τ : case_type_variables ζ φ → ℝ} {s γ : ℝ} (hk' : 2 * k + 3 ≤ k')
    (h_tendsto_8 : ∀ f, τ (case_inl_pair f true) ≤ s ∧ ∀ i, τ (case_inr_inl_triple f true i) ≤ s)
    (congruence_bound_3 : ∀ f, τ var_one_case_type_variables + τ (var_of_pair_inl f) + 2 * k * s ≤ γ) :
    p_adic_dependent_variable_condition (Ideal.span (extended_set S z β (2 * k))) var_zero_case_type_variables k' τ γ := by
  intro p _ hp x₀ hx₀
  classical
  have := Fintype.ofFinite ζ
  have option_ext_witt_vector : nonarchimedean_log_bound p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 := (iterate_satisfies_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2).2.2.2.2
  have h_iterated_exp_prop : pullback_properties p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 := (iterate_satisfies_property p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2).2.2.2.1
  let place_log_bound : WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := (frobenius (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).comp WittVector.constantCoeff
  have hbw : ∀ a, place_log_bound a = a.coeff 0 ^ p := fun a => by
    simp [place_log_bound, frobenius_def, WittVector.constantCoeff_apply]
  have hθ : ∀ x : tree_truncation_data p (case_type_variables ζ φ ⊕ case_type_two ι φ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), aeval x (def_A_polynomial (2 * k)) =
      ∑ f : φ × Bool, x (.inl (var_of_pair_inl f)) * x (.inl (case_inl_pair f true)) ^ (2 * k) *
        x (.inr (index_var_inr f.1)) := fun x => by
    simp [def_A_polynomial]
  have second_deriv_bound_2 : ∀ x : tree_truncation_data p (case_type_variables ζ φ ⊕ case_type_two ι φ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span (extended_set S z β (2 * k))) x →
      ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span S) (fun l => x (.inr (index_var_inl l))) ∧
      (∀ f s, x (.inl (case_inl_pair f s)) * x (.inr (index_var_pair f s)) = 1) ∧
      (∀ f, x (.inr (index_var_inr f)) * x (.inr (index_var_inl (β f))) = 1) ∧
      (∀ f s i, x (.inl (case_inr_inl_triple f s i)) =
        x (.inl (case_inl_pair f s)) * x (.inr (index_var_inl (z f.1 i)))) ∧
      x (.inl var_one_case_type_variables) * x (.inr index_var_zero) = 1 ∧
      x (.inr index_var_one) * aeval x (def_A_polynomial (2 * k)) = 1 ∧
      x (.inl var_one_case_type_variables) * aeval x (def_A_polynomial (2 * k)) = x (.inl var_zero_case_type_variables) *
        (∑ f : φ × Bool, x (.inl (var_of_pair_inr f)) * x (.inl (case_inl_pair f false)) ^ (2 * k) *
          x (.inr (index_var_inr f.1)) + x (.inl var_two_case_type_variables) * aeval x (def_A_polynomial (2 * k))) := by
    intro x hx
    obtain ⟨hS, h⟩ := (extended_vanishing_iff x).1 ((vanishes_iff_eval _ x).1 hx)
    refine ⟨(vanishes_iff_eval _ _).2 hS, fun f s => ?_, fun f => ?_, fun f s i => ?_, ?_, ?_, ?_⟩
    · simpa [relation_polynomials, sub_eq_zero] using h (.inr (.inl (f, s)))
    · simpa [relation_polynomials, sub_eq_zero] using h (.inl f)
    · simpa [relation_polynomials, sub_eq_zero] using h (.inr (.inr (.inr (.inl (f, s, i)))))
    · simpa [relation_polynomials, sub_eq_zero] using h (.inr (.inr (.inl false)))
    · simpa [relation_polynomials, sub_eq_zero] using h (.inr (.inr (.inl true)))
    · simpa [relation_polynomials, sub_eq_zero] using h (.inr (.inr (.inr (.inr ()))))
  have hβ : ∀ x : tree_truncation_data p (case_type_variables ζ φ ⊕ case_type_two ι φ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span (extended_set S z β (2 * k))) x →
      ∀ f, (x (.inr (index_var_inl (β f)))).coeff 0 ≠ 0 := fun x hx f =>
    witt_vector_unit_coeff_nonzero ((mul_comm _ _).trans ((second_deriv_bound_2 x hx).2.2.1 f))
  have hkp : k < p := by omega
  obtain ⟨R, h_sign_order_bounds, r_exists_3, h_inductive_r⟩ := h_bound_97 p hkp _ (second_deriv_bound_2 x₀ hx₀).1 (hβ x₀ hx₀)
  choose R' h_witt_eval h_r_prime_prop h_chosen_property using fun f => option_ext_witt_vector k (R f) two_pos (h_sign_order_bounds f)
  let Q : φ × Bool → Bool → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_type_variables ζ φ => 2 :=
    fun f s => pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (option_elim_injection_map f s) (R' f.1)
  have h_forall_x : ∀ x : tree_truncation_data p (case_type_variables ζ φ ⊕ case_type_two ι φ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span (extended_set S z β (2 * k))) x → ∀ f s,
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (Q f s) =
        place_log_bound (x (.inl (case_inl_pair f s))) ^ (2 * k) * place_log_bound (x (.inr (index_var_inr f.1))) *
          witt_vector_coefficient_evaluation p z β R (fun l => x (.inr (index_var_inl l))) f.1 := by
    intro x hx f s
    obtain ⟨-, hden, h_product_rule, H_product_rule, -⟩ := second_deriv_bound_2 x hx
    have hb := congrArg place_log_bound (h_product_rule f.1)
    rw [map_mul, map_one] at hb
    have h1 := (h_iterated_exp_prop _ (option_elim_injection_map_injective (ζ := ζ) f s)).2.2.1 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (fun l => x (.inl l)) (R' f.1)
    have h2 := h_chosen_property f.1 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((fun l => x (.inl l)) ∘ option_elim_injection_map f s)
      (fun i => x (.inr (index_var_inl (z f.1 i)))) (witt_vector_unit_coeff_nonzero (hden f s)) (H_product_rule f s)
    have left_cancellation_x : ∀ c b t e : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, b * t = 1 → c * e = c * b * (t * e) := fun c b t e h => by
      linear_combination (-(c * e)) * h
    change ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (pull p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (option_elim_injection_map f s) (R' f.1)) = _
    rw [h1, h2, witt_vector_coefficient_evaluation, show p ^ (2 - 1) = p by norm_num]
    simp only [hbw] at hb ⊢
    exact left_cancellation_x _ _ _ _ hb
  obtain ⟨f₀⟩ : Nonempty φ := by
    by_contra hφ
    rw [not_nonempty_iff] at hφ
    have h := (second_deriv_bound_2 x₀ hx₀).2.2.2.2.2.1
    simp [hθ] at h
  have hsum : ∀ x : tree_truncation_data p (case_type_variables ζ φ ⊕ case_type_two ι φ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (Ideal.span (extended_set S z β (2 * k))) x →
      ∀ (c : φ × Bool → case_type_variables ζ φ) (s : Bool),
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) (∑ f, witt_vector_coefficient_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (c f) * Q f s) =
        (∑ f : φ × Bool, place_log_bound (x (.inl (c f))) * place_log_bound (x (.inl (case_inl_pair f s))) ^ (2 * k) *
          place_log_bound (x (.inr (index_var_inr f.1)))) *
          witt_vector_coefficient_evaluation p z β R (fun l => x (.inr (index_var_inl l))) f₀ := by
    intro x hx c s
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul, ev_ghost_component, ← hbw, h_forall_x x hx f s,
      h_inductive_r _ (second_deriv_bound_2 x hx).1 (hβ x hx) f.1 f₀]
    ring
  have valuation_ring_prop : ∀ x : tree_truncation_data p (case_type_variables ζ φ ⊕ case_type_two ι φ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      place_log_bound (aeval x (def_A_polynomial (2 * k))) = ∑ f : φ × Bool, place_log_bound (x (.inl (var_of_pair_inl f))) *
        place_log_bound (x (.inl (case_inl_pair f true))) ^ (2 * k) * place_log_bound (x (.inr (index_var_inr f.1))) := fun x => by
    rw [hθ]
    simp only [map_sum, map_mul, map_pow]
  have h_tau_9 : ∀ f, Q f true ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (s * ((2 * k : ℕ) : ℝ)) := fun f =>
    (h_iterated_exp_prop _ (option_elim_injection_map_injective f true)).1 τ _ _ (height_set_monotone_bound (fun o => by
      cases o with
      | none => exact (h_tendsto_8 f).1
      | some i => exact (h_tendsto_8 f).2 i) (h_witt_eval f.1))
  have h_q_ge_one : ∀ f s, Q f s ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    (h_iterated_exp_prop _ (option_elim_injection_map_injective f s)).1 1 _ _ (height_set_monotone_bound (fun _ => le_rfl) (h_witt_eval f.1))
  have k_prime_lower : (2 * k + 3 : ℝ) ≤ k' := by exact_mod_cast hk'
  have total_coeff_degree : ∀ f s, witt_vector_coefficient_power p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (var_of_pair_inl f) * Q f s ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (1 + 1 * ((2 * k : ℕ) : ℝ)) := fun f s =>
    mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coeff_in_ideal 1 _) (h_q_ge_one f s)
  refine ⟨witt_vector_coefficient_power p _ var_one_case_type_variables * ∑ f, witt_vector_coefficient_power p _ (var_of_pair_inl f) * Q f true,
    ∑ f, witt_vector_coefficient_power p _ (var_of_pair_inr f) * Q f false +
      witt_vector_coefficient_power p _ var_two_case_type_variables * ∑ f, witt_vector_coefficient_power p _ (var_of_pair_inl f) * Q f true, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => height_set_monotone_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coeff_in_ideal τ _)
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coeff_in_ideal τ _) (h_tau_9 f))) ?_
    have := congruence_bound_3 f
    push_cast
    linarith
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun f _ => height_set_monotone_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coeff_in_ideal 1 _) (total_coeff_degree f true)) ?_
    push_cast
    simp only [Pi.one_apply]
    linarith
  · refine add_mem (Submodule.sum_mem _ fun f _ =>
      height_set_monotone_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coeff_in_ideal 1 _) (h_q_ge_one f false)) ?_) ?_
    · push_cast
      simp only [Pi.one_apply]
      linarith
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ =>
        height_set_monotone_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_vector_coeff_in_ideal 1 _) (total_coeff_degree f true)) ?_
      push_cast
      simp only [Pi.one_apply]
      linarith
  · obtain ⟨-, -, -, -, infimum_related_value, hinv, -⟩ := second_deriv_bound_2 x₀ hx₀
    have hM := congrArg place_log_bound infimum_related_value
    have hΘ := congrArg place_log_bound hinv
    rw [map_mul, map_one] at hM hΘ
    rw [valuation_ring_prop] at hΘ
    rw [map_mul, ev_ghost_component, ← hbw, hsum x₀ hx₀]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hM)
      (mul_ne_zero (right_ne_zero_of_mul_eq_one hΘ) (r_exists_3 f₀))
  · intro x hx
    have hrel := congrArg place_log_bound (second_deriv_bound_2 x hx).2.2.2.2.2.2
    simp only [map_mul, map_add, map_sum, map_pow, valuation_ring_prop] at hrel
    rw [map_mul, map_add, map_mul, ev_ghost_component, ev_ghost_component, ← hbw, ← hbw, ← hbw,
      hsum x hx, hsum x hx]
    linear_combination witt_vector_coefficient_evaluation p z β R (fun l => x (.inr (index_var_inl l))) f₀ * hrel

section sizes
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

omit [Fintype φ]

private theorem poly_degree_monotone_algebraic_independence_bounding (h : g ≤ g') (hP : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem degree_of_variable (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

private theorem constant_one_genericity : bounded_height_number_field_structure 0 (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.2.1 1 (by norm_num)

private theorem bounded_degree_subtraction (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact (bounded_poly_closure_properties_holds σ σ g g P (-Q)).2.2.2.2.2.1 hP ((bounded_poly_closure_properties_holds σ σ g g Q Q).2.2.2.2.1 hQ)

private theorem height_bound_addition_bound_increases (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g Q) : bounded_height_number_field_structure (g + 1) (P + Q) :=
  (bounded_poly_closure_properties_holds σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem valuation_mul_ball_containment_transcendence (hP : bounded_height_number_field_structure g P) (hQ : bounded_height_number_field_structure g' Q) : bounded_height_number_field_structure (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem monomial_ball_containment_transcendence (a b c : σ) (A : ℕ) :
    bounded_height_number_field_structure (A + 2) (X a * X b ^ A * X c : MvPolynomial σ ℤ) := by
  have h := valuation_mul_ball_containment_transcendence (valuation_mul_ball_containment_transcendence (degree_of_variable a)
    ((bounded_poly_closure_properties_holds σ σ 1 1 (X b) (X b)).2.2.2.2.2.2.2.1 (degree_of_variable b) A)) (degree_of_variable c)
  exact poly_degree_monotone_algebraic_independence_bounding (by omega) h

private theorem height_finset_sum_number_field_approximation_and_witt_vectors {τ : Type} [Fintype τ] (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i, bounded_height_number_field_structure g (f i)) : bounded_height_number_field_structure (g + Fintype.card τ) (∑ i, f i) :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f (fun i _ => hf i) |>.1

end sizes

theorem growth_ball_containment_transcendence {S : Set (MvPolynomial ι ℤ)} {z : φ → ζ → ι} {β : φ → ι}
    {A g g' : ℕ} (hS : set_has_degree_bound g S) (hg : g ≤ g')
    (hA : A + Fintype.card (φ × Bool) + 6 ≤ g') : set_has_degree_bound g' (extended_set S z β A) := by
  set c := Fintype.card (φ × Bool)
  have hθ : bounded_height_number_field_structure (A + 2 + c)
      (def_A_polynomial A : MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ) :=
    height_finset_sum_number_field_approximation_and_witt_vectors _ fun _ => monomial_ball_containment_transcendence _ _ _ A
  have H_product_rule : ∀ a b : case_type_variables ζ φ ⊕ case_type_two ι φ, bounded_height_number_field_structure 2 (X a * X b : MvPolynomial _ ℤ) :=
    fun a b => valuation_mul_ball_containment_transcendence (degree_of_variable a) (degree_of_variable b)
  have hunit : ∀ a b : case_type_variables ζ φ ⊕ case_type_two ι φ,
      bounded_height_number_field_structure g' (X a * X b - 1 : MvPolynomial _ ℤ) := fun a b =>
    poly_degree_monotone_algebraic_independence_bounding (by omega) (bounded_degree_subtraction (H_product_rule a b) (poly_degree_monotone_algebraic_independence_bounding (by omega) constant_one_genericity))
  rintro _ (⟨q, hq, rfl⟩ | ⟨r, rfl⟩)
  · exact poly_degree_monotone_algebraic_independence_bounding hg ((bounded_poly_closure_properties_holds ι _ g g q q).2.2.2.2.2.2.2.2.2.1 (hS q hq) _)
  rcases r with f | q | (_ | _) | q | _
  · exact hunit _ _
  · exact hunit _ _
  · exact hunit _ _
  · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (bounded_degree_subtraction (valuation_mul_ball_containment_transcendence (degree_of_variable _) hθ)
      (poly_degree_monotone_algebraic_independence_bounding (by omega) constant_one_genericity))
  · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (bounded_degree_subtraction (poly_degree_monotone_algebraic_independence_bounding (by omega) (degree_of_variable _))
      (H_product_rule _ _))
  · have hsum : bounded_height_number_field_structure (A + 2 + c) (∑ f : φ × Bool, X (.inl (var_of_pair_inr f)) *
        X (.inl (case_inl_pair f false)) ^ A * X (.inr (index_var_inr f.1)) :
          MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ) :=
      height_finset_sum_number_field_approximation_and_witt_vectors _ fun _ => monomial_ball_containment_transcendence _ _ _ A
    have h_mu_bound_2 : bounded_height_number_field_structure (1 + (A + 2 + c)) (X (.inl var_two_case_type_variables) * def_A_polynomial A :
        MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ) := valuation_mul_ball_containment_transcendence (degree_of_variable _) hθ
    have opaque_X_property_from_group_data := height_bound_addition_bound_increases (poly_degree_monotone_algebraic_independence_bounding (show A + 2 + c ≤ 1 + (A + 2 + c) by omega) hsum) h_mu_bound_2
    have hU := valuation_mul_ball_containment_transcendence (degree_of_variable (σ := case_type_variables ζ φ ⊕ case_type_two ι φ) (.inl var_zero_case_type_variables)) opaque_X_property_from_group_data
    have hM : bounded_height_number_field_structure (1 + (A + 2 + c)) (X (.inl var_one_case_type_variables) * def_A_polynomial A :
        MvPolynomial (case_type_variables ζ φ ⊕ case_type_two ι φ) ℤ) := valuation_mul_ball_containment_transcendence (degree_of_variable _) hθ
    have h := bounded_degree_subtraction (poly_degree_monotone_algebraic_independence_bounding (show 1 + (A + 2 + c) ≤ 1 + (1 + (A + 2 + c) + 1) by omega)
      hM) hU
    simp only [relation_polynomials]
    exact poly_degree_monotone_algebraic_independence_bounding (by omega) h

omit [Fintype φ] in
theorem card_sum_formula [Fintype ι] [Fintype ζ] [Fintype φ] :
    Fintype.card (case_type_variables ζ φ) + Fintype.card (case_type_two ι φ) =
      13 * Fintype.card φ + 4 * Fintype.card φ * Fintype.card ζ + Fintype.card ι + 5 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
