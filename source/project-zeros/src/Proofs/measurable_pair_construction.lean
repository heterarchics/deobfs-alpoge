module

public import Proofs.product_modulus_lift
public import Proofs.modular_measure_approximation

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.crt_injectivity_measurable_constructions
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem chinese_remainder_injectivity_crt_injectivity_measurable_constructions {h N : ℕ} [NeZero h] [NeZero N] {v v' : vec_mod_q D (h ^ 2)} {y y' : vec_mod_q D N}
    (he : (fun j => (((v j).val * N + (y j).val : ℕ) : ZMod (N * h ^ 2))) =
      fun j => (((v' j).val * N + (y' j).val : ℕ) : ZMod (N * h ^ 2))) : v = v' ∧ y = y' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have k : ∀ j, v j = v' j ∧ y j = y' j := fun j => by
    have e := congrFun he j
    have := modular_arithmetic_and_measure_bounds.zmod_inj_of_lt_modular_arithmetic_and_measure_bounds (modular_arithmetic_and_measure_bounds.mul_add_lt (ZMod.val_lt (v j)) (y j).val_lt)
      (modular_arithmetic_and_measure_bounds.mul_add_lt (ZMod.val_lt (v' j)) (y' j).val_lt) e
    obtain ⟨h1, h2⟩ := modular_arithmetic_and_measure_bounds.div_mod_unique_2 hN (y j).val_lt (y' j).val_lt this
    exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩
  exact ⟨funext fun j => (k j).1, funext fun j => (k j).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q exponent_bound n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

theorem lift_v0_component (X : product_finite_type → ∀ α, vec_mod_q D (q α)) (Rx : product_finite_type → ∀ α, Γ α)
    (U : product_finite_type → ∀ α, vec_mod_q D (exponent_bound α)) (V₀ : product_finite_type → ∀ _ : ι, vec_mod_q D (h ^ 2)) (H : product_finite_type → ∀ _ : ι, vec_mod_q D h)
    (Lt : product_finite_type → ∀ α, vec_mod_q D (n α)) (Y₀ : product_finite_type → ∀ α, vec_mod_q D (n α))
    (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt))) Y₀))) :
    uniform_random_variable (fun ω α => (X ω α, combine_V0_Y0_mod_DH2 (fun _ => h) n V₀ Y₀ ω α)) := by
  let select_prime_by_index : ∀ α, vec_mod_q D (h ^ 2) → vec_mod_q D (n α) → vec_mod_q D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, vec_mod_q D (q α)) × (∀ α, Γ α)) × (((∀ α, vec_mod_q D (exponent_bound α)) × ((∀ _ : ι, vec_mod_q D (h ^ 2)) ×
      ((∀ _ : ι, vec_mod_q D h) × (∀ α, vec_mod_q D (n α))))) × (∀ α, vec_mod_q D (n α))) →
      (∀ α, vec_mod_q D (q α) × vec_mod_q D (n α * h ^ 2)) × ((∀ α, Γ α) × ((∀ α, vec_mod_q D (exponent_bound α)) ×
        ((∀ _ : ι, vec_mod_q D h) × (∀ α, vec_mod_q D (n α))))) := fun p =>
    (fun α => (p.1.1 α, select_prime_by_index α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, psi_beta, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', u'_eq_u, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_infimum, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ psi_beta α = u'_eq_u α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := chinese_remainder_injectivity_crt_injectivity_measurable_constructions e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_mul_self_sqrt : psi_beta = u'_eq_u := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_infimum hl hx h_mul_self_sqrt hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map boolean_component_weight (Equiv.ofBijective f hf))

theorem lift_u_component (b : Module.Basis D ℤ O) (π : O) (X : product_finite_type → ∀ α, vec_mod_q D (q α)) (Rx : product_finite_type → ∀ α, Γ α)
    (U : product_finite_type → ∀ α, vec_mod_q D (exponent_bound α)) (V₀ : product_finite_type → ∀ _ : ι, vec_mod_q D (h ^ 2)) (H : product_finite_type → ∀ _ : ι, vec_mod_q D h)
    (Lt : product_finite_type → ∀ α, vec_mod_q D (n α)) (Y₀ : product_finite_type → ∀ α, vec_mod_q D (n α))
    (boolean_component_weight : uniform_random_variable (shifted_pair (shifted_pair X Rx) (shifted_pair (shifted_pair U (shifted_pair V₀ (shifted_pair H Lt))) Y₀))) :
    uniform_random_variable (fun ω α => (adjust_X_mod_q b q exponent_bound (fun _ => h) n (fun _ => π) X U (combine_V0_Y0_mod_DH2 (fun _ => h) n V₀ Y₀) ω α,
      U ω α - basis_repr_to_zmod b (exponent_bound α) (π * lift_vec_to_O b (combine_V0_Y0_mod_DH2 (fun _ => h) n V₀ Y₀ ω α)),
      combine_V0_Y0_mod_DH2 (fun _ => h) n V₀ Y₀ ω α)) := by
  let select_prime_by_index : ∀ α, vec_mod_q D (h ^ 2) → vec_mod_q D (n α) → vec_mod_q D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, vec_mod_q D (q α)) × (∀ α, Γ α)) × (((∀ α, vec_mod_q D (exponent_bound α)) × ((∀ _ : ι, vec_mod_q D (h ^ 2)) ×
      ((∀ _ : ι, vec_mod_q D h) × (∀ α, vec_mod_q D (n α))))) × (∀ α, vec_mod_q D (n α))) →
      (∀ α, vec_mod_q D (q α) × vec_mod_q D (exponent_bound α) × vec_mod_q D (n α * h ^ 2)) × ((∀ α, Γ α) ×
        ((∀ _ : ι, vec_mod_q D h) × (∀ α, vec_mod_q D (n α)))) := fun p =>
    (fun α => (p.1.1 α + basis_repr_to_zmod b (q α) (π * lift_vec_to_O b (select_prime_by_index α (p.2.1.2.1 α) (p.2.2 α))) -
        basis_repr_to_zmod b (q α) (lift_vec_to_O b (p.2.1.1 α)),
      p.2.1.1 α - basis_repr_to_zmod b (exponent_bound α) (π * lift_vec_to_O b (select_prime_by_index α (p.2.1.2.1 α) (p.2.2 α))),
      select_prime_by_index α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, psi_beta, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', u'_eq_u, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, h_infimum, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ psi_beta α = u'_eq_u α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, C_eps_plus_T_pow_plus_r2_term_plus_exp, teichmuller_lift_one_teichmuller_lift_aggregation⟩ := e
        obtain ⟨e1, e2⟩ := chinese_remainder_injectivity_crt_injectivity_measurable_constructions teichmuller_lift_one_teichmuller_lift_aggregation
        rw [e1, e2] at eZ C_eps_plus_T_pow_plus_r2_term_plus_exp
        have exists_derivative_operator := sub_left_inj.1 C_eps_plus_T_pow_plus_r2_term_plus_exp
        rw [exists_derivative_operator] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), exists_derivative_operator, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have h_mul_self_sqrt : psi_beta = u'_eq_u := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr h_infimum hl hx hu h_mul_self_sqrt hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact independent_family_measure.indep_fst (independent_family_measure.indep_equiv_map boolean_component_weight (Equiv.ofBijective f hf))

end additive_combinatorics_sieve.Field.crt_injectivity_measurable_constructions
