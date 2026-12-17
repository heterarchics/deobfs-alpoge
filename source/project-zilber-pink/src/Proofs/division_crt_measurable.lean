module

public import Proofs.product_modulus_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.crt_injectivity_measurable_constructions
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field product_modulus_lift_construction

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q exponent_bound n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (exponent_bound α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

private theorem division_algorithm_uniqueness {m a b x y : ℕ} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (he : a * m + x = b * m + y) : a = b ∧ x = y := by
  have h1 : (a * m + x) / m = (b * m + y) / m := by rw [he]
  have h2 : (a * m + x) % m = (b * m + y) % m := by rw [he]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

private theorem mul_add_lt_mul_crt_injectivity_measurable_constructions {m k a x : ℕ} (ha : a < k) (hx : x < m) : a * m + x < k * m := by
  have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  nlinarith

private theorem zmod_inj_of_lt_crt_injectivity_measurable_constructions {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

private theorem zmod_crt_injectivity_crt_injectivity_measurable_constructions {k m N : ℕ} [NeZero k] [NeZero m] (hN : k * m ≤ N) {a a' : ZMod k}
    {l l' : ZMod m} (he : ((a.val * m + l.val : ℕ) : ZMod N) = ((a'.val * m + l'.val : ℕ) : ZMod N)) :
    a = a' ∧ l = l' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have := zmod_inj_of_lt_crt_injectivity_measurable_constructions (lt_of_lt_of_le (mul_add_lt_mul_crt_injectivity_measurable_constructions a.val_lt l.val_lt) hN)
    (lt_of_lt_of_le (mul_add_lt_mul_crt_injectivity_measurable_constructions a'.val_lt l'.val_lt) hN) he
  obtain ⟨h1, h2⟩ := division_algorithm_uniqueness hm l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem product_process_measurable (X : saturation_set → ∀ α, uniform_ball D (q α)) (Rx : saturation_set → ∀ α, Γ α)
    (U : saturation_set → ∀ α, uniform_ball D (exponent_bound α)) (V₀ : saturation_set → ∀ _ : ι, uniform_ball D (h ^ 2)) (H : saturation_set → ∀ _ : ι, uniform_ball D h)
    (Lt : saturation_set → ∀ α, uniform_ball D (n α)) (Y₀ : saturation_set → ∀ α, uniform_ball D (n α))
    (boolean_component_weight : proper_analytic_action_data (pair_height_add (pair_height_add X Rx) (pair_height_add (pair_height_add U (pair_height_add V₀ (pair_height_add H Lt))) Y₀))) :
    proper_analytic_action_data (fun ω α => (X ω α, combine_H_L_Y0_mod_HD (fun _ => h) n H Lt Y₀ ω α)) := by
  let f : ((∀ α, uniform_ball D (q α)) × (∀ α, Γ α)) × (((∀ α, uniform_ball D (exponent_bound α)) × ((∀ _ : ι, uniform_ball D (h ^ 2)) ×
      ((∀ _ : ι, uniform_ball D h) × (∀ α, uniform_ball D (n α))))) × (∀ α, uniform_ball D (n α))) →
      (∀ α, uniform_ball D (q α) × uniform_ball D (h * n α)) × ((∀ α, Γ α) × ((∀ α, uniform_ball D (exponent_bound α)) ×
        ((∀ _ : ι, uniform_ball D (h ^ 2)) × (∀ α, uniform_ball D (n α))))) := fun p =>
    (fun α => (p.1.1 α, fun j => (((p.2.1.2.2.1 α j).val * n α + (p.2.1.2.2.2 α j).val : ℕ) :
        ZMod (h * n α)) - (((p.2.2 α j).val : ℕ) : ZMod (h * n α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, abs_ev, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', u'_eq_u, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_mul_self_sqrt, hy⟩ := he
      subst hr hu h_mul_self_sqrt hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        have mul_decompose_succ : ∀ j, hh α j = hh' α j ∧ l α j = l' α j := fun j =>
          zmod_crt_injectivity_crt_injectivity_measurable_constructions le_rfl (sub_left_inj.1 (congrFun e.2 j))
        exact ⟨e.1, funext fun j => (mul_decompose_succ j).1, funext fun j => (mul_decompose_succ j).2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_shifted_eval : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx h_shifted_eval hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact independent_family_measure.joint_valid_implies_component_valid (independent_family_measure.equiv_preserves_valid_config boolean_component_weight (Equiv.ofBijective f hf))

theorem zmod_combination_measurable {U : saturation_set → ∀ α, uniform_ball D (exponent_bound α)} {V₀ : saturation_set → ∀ _ : ι, uniform_ball D (h ^ 2)}
    {H : saturation_set → ∀ _ : ι, uniform_ball D h} {Lt : saturation_set → ∀ α, uniform_ball D (n α)} (hG : proper_analytic_action_data (pair_height_add U (pair_height_add V₀ (pair_height_add H Lt)))) :
    proper_analytic_action_data fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  let f : ((∀ α, uniform_ball D (exponent_bound α)) × ((∀ _ : ι, uniform_ball D (h ^ 2)) × ((∀ _ : ι, uniform_ball D h) ×
      (∀ α, uniform_ball D (n α))))) → (∀ α, uniform_ball D (n α * h ^ 2)) × ((∀ α, uniform_ball D (exponent_bound α)) × (∀ _ : ι, uniform_ball D h)) :=
    fun p => (fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (h ^ 2))).val * n α +
      (p.2.2.2 α j).val : ℕ) : ZMod (n α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, h_shifted_eval⟩ := he
      subst hu h_shifted_eval
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        obtain ⟨h1, h2⟩ := zmod_crt_injectivity_crt_injectivity_measurable_constructions (mul_comm (h ^ 2) (n α)).le e1
        exact ⟨add_right_cancel h1, h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => funext fun j => (key α j).1, trivial,
        funext fun α => funext fun j => (key α j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact independent_family_measure.joint_valid_implies_component_valid (independent_family_measure.equiv_preserves_valid_config hG (Equiv.ofBijective f hf))

end additive_combinatorics_sieve.Field.crt_injectivity_measurable_constructions
