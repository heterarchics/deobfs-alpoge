module
public import Proofs.sieve_weighted_indicator
public import Proofs.crt_fiber_bijection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.path_x
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.normalization_structure
private def mk (N m : ℕ) (p : ZMod m × Fin (N / m) × ZMod N) : ZMod N :=
  if N / m * m ≤ p.2.2.val then p.2.2 else ((p.1.val + m * (p.2.1 : ℕ) : ℕ) : ZMod N)
private theorem zmod_mixed_repr_bound {N m : ℕ} [NeZero m] (e : ZMod m) (t : Fin (N / m)) :
    e.val + m * (t : ℕ) < N / m * m := by
  have he := ZMod.val_lt e
  have ht := t.isLt
  calc e.val + m * (t : ℕ) < m + m * (t : ℕ) := Nat.add_lt_add_right he _
    _ = m * ((t : ℕ) + 1) := by ring
    _ ≤ m * (N / m) := Nat.mul_le_mul_left _ ht
    _ = N / m * m := Nat.mul_comm _ _
private theorem zmod_mixed_repr_val_eq {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : (mk N m p).val = p.1.val + m * (p.2.1 : ℕ) := by
  simp only [mk, h, ↓reduceIte, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((zmod_mixed_repr_bound _ _).trans_le (Nat.div_mul_le_self N m))
private theorem zmod_below_threshold_card (N m : ℕ) [NeZero N] :
    Fintype.card {v : ZMod N // ¬ N / m * m ≤ v.val} = N / m * m := by
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  exact
    { toFun := fun v => ⟨v.1.val, by have := v.2; omega⟩
      invFun := fun i => ⟨(i.1 : ZMod N), by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)]; have := i.2; omega⟩
      left_inv := fun v => Subtype.ext (ZMod.natCast_zmod_val v.1)
      right_inv := fun i => Fin.ext (ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)) }
private theorem mk_satisfies_uniform_fiber_cardinality (N m : ℕ) [NeZero N] [NeZero m] : uniform_fiber_cardinality (mk N m) := by
  classical
  intro c
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  by_cases hc : N / m * m ≤ c.val
  · have e : {p // mk N m p = c} ≃ ZMod m × Fin (N / m) :=
      { toFun := fun p => (p.1.1, p.1.2.1)
        invFun := fun r => ⟨(r.1, r.2, c), by simp [mk, hc]⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have boolean_component_weight : v = c := by
            by_cases boolean_component_weight : N / m * m ≤ v.val
            · simpa [mk, boolean_component_weight] using hp
            · exfalso
              have h1 := zmod_mixed_repr_val_eq (p := (e, t, v)) boolean_component_weight
              rw [hp] at h1
              have := zmod_mixed_repr_bound (N := N) e t
              simp only at h1
              omega
          subst boolean_component_weight
          rfl
        right_inv := fun r => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c.val < N / m * m := by omega
    have hm : 0 < m := Nat.pos_of_ne_zero   (NeZero.ne m)
    have log_height_division_bound : c.val / m < N / m := by
      rw [Nat.div_lt_iff_lt_mul hm]; exact  nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have e : {p // mk N m p = c} ≃ {v :     ZMod N // ¬ N / m * m ≤ v.val} :=
      { toFun := fun p => ⟨p.1.2.2, by
          intro boolean_component_weight
          have := p.2
          simp only [mk, boolean_component_weight, ite_true] at this
          exact hc (this ▸ boolean_component_weight)⟩
        invFun := fun v => ⟨(((c.val % m    : ℕ) : ZMod m), ⟨c.val / m, log_height_division_bound⟩, v.1), by
          have h1 := zmod_mixed_repr_val_eq (p := (((c.val % m : ℕ) : ZMod m), ⟨c.val / m, log_height_division_bound⟩, v.1)) v.2
          apply ZMod.val_injective
          rw [h1]
          simp only [ZMod.val_natCast, Nat.mod_mod]
          exact Nat.mod_add_div _ _⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have boolean_component_weight : ¬ N / m * m ≤ v.val := by
            intro boolean_component_weight
            simp only [mk, boolean_component_weight, ite_true] at hp
            exact hc (hp ▸ boolean_component_weight)
          have h1 := zmod_mixed_repr_val_eq (p := (e,      t, v)) boolean_component_weight
          rw [hp] at h1
          simp only at h1
          have he : e.val < m := ZMod.val_lt e
          have infimum_related_value : c.val % m = e.val  := by
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
          have h_forall_k_j : c.val / m = (t : ℕ) := by
            rw [h1, Nat.add_mul_div_left    _ _ hm, Nat.div_eq_of_lt he, zero_add]
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext (Fin.ext h_forall_k_j) rfl)
          show ((c.val % m : ℕ) : ZMod m)   = e
          rw [infimum_related_value, ZMod.natCast_zmod_val]
        right_inv := fun v => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, zmod_below_threshold_card]
    ring
private theorem zmod_large_value_probability {N m : ℕ} [NeZero N] [NeZero m] {V : product_finite_type → ZMod N} (hV : uniform_random_variable V) :
    probability_x (fun o => N / m * m ≤ (V o).val) ≤ (m : ℝ) / N := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrm : N - N / m * m < m := by
    have h1 : m * (N / m) + N % m = N := Nat.div_add_mod N m
    have h2 : N % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  rw [probability_of_preimage hV (fun x : ZMod N => N / m * m ≤ x.val), gl_index_type.probability_x, ZMod.card]
  have hc : (Finset.univ.filter fun x : ZMod N => N / m * m ≤ x.val).card = N - N / m * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
      (fun x : ZMod N => N / m * m ≤ x.val)
    have h2 : (Finset.univ.filter fun x : ZMod N => ¬ N / m * m ≤ x.val).card = N / m * m := by
      have h3 := zmod_below_threshold_card N m
      rw [Fintype.card_subtype] at h3
      exact h3
    rw [h2, Finset.card_univ, ZMod.card] at h1
    omega
  calc _ = ((N - N / m * m : ℕ) : ℝ) / N := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        exact_mod_cast hrm.le
private theorem zmod_shifted_filter_card (N : ℕ) [NeZero N] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => N - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective N (by omega)
    _ = x := Finset.card_range x
private theorem sum_zmod_vals_times_two_le_q_sq (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have h_zero_locus_prop : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← h_zero_locus_prop, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
private theorem measure_bound_sum_zmod_vals {Q q : ℕ} [NeZero Q] [NeZero q] {V : product_finite_type → ZMod Q × ZMod q} (hV : uniform_random_variable V) :
    probability_x (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card * 2 ≤ q * q := by
    have hsplit : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card =
        ∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc (∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card) * 2
        ≤ (∑ x : ZMod q, x.val) * 2 :=
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => zmod_shifted_filter_card Q x.val)
      _ ≤ q * q := sum_zmod_vals_times_two_le_q_sq q
  rw [probability_of_preimage hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), gl_index_type.probability_x, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hc : ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast hcard
  calc _ = ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) /
        ((Q : ℝ) * q) := by
        congr 1
        · congr 1
          convert rfl
        · push_cast; ring
    _ ≤ (q : ℝ) / (2 * Q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
private theorem zmod_add_val_eq_when_small {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]
private theorem prod_map_preserves_injective {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : uniform_fiber_cardinality f) (hg : uniform_fiber_cardinality g) : uniform_fiber_cardinality (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring
private theorem pi_map_preserves_injective {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, uniform_fiber_cardinality (f α)) :
    uniform_fiber_cardinality (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)
private theorem injective_map_composition {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, product_finite_type → Γ α} (h : mutually_independent Z)
    (f : ∀ α, Γ α → Δ α) : mutually_independent fun α o => f α (Z α o) := by
  classical
  obtain ⟨g, I, hd, not_indep_x⟩ := h.cardinality_injection_bound
  have h1 : mutually_independent fun α => loc_action g (fun o => f α (Z α o)) :=
    mutually_indep_of_disjoint_supports (fun α => depends_on_rename (not_indep_x α) (loc_composed_measurable _ _)) hd
  have hL : ∀ α, Loc fun o => f α (Z α o) := fun α => Loc.pair_relation_base (h.1 α) (loc_composed_measurable _ _)
  refine ⟨hL, fun c => ?_⟩
  have e := h1.2 c
  have hA : Loc fun o => ∀ α, f α (Z α o) = c α :=
    Loc.pair_relation_base (Loc.iInf_mem_x h.1) fun o o' ho => by
      have : ∀ α, Z α o = Z α o' := fun α => congrFun ho α
      simp only [this]
  rw [show (fun ω => ∀ α, loc_action g (fun o => f α (Z α o)) ω = c α) =
      loc_action g (fun o => ∀ α, f α (Z α o) = c α) from rfl, prob_action_invariant g hA] at e
  rw [e]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hA' : Loc fun o => f α (Z α o) = c α := Loc.pair_relation_base (hL α) fun o o' ho => by rw [ho]
  exact prob_action_invariant g hA'
private theorem filter_measure_monotone_filter_measure_lattice {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B :=
  measureReal_mono fun o ho => h o ho
private theorem mk_mod_m_eq_first_component {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : ((((mk N m p).val : ℤ)) : ZMod m) = p.1 := by
  rw [zmod_mixed_repr_val_eq h]
  push_cast
  simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
theorem main_construction_existence_zmod_approximation_bounds (m : ℕ) [NeZero m] (integrality_iff_real_cast : ∀ α, m ≤ q α) (h_mem_3 : ∀ α, q α ≤ Q α) :
    ∃ (A : product_finite_type → ∀ α, ZMod (Q α)) (X : product_finite_type → ∀ α, ZMod (q α)) (E_le_A combined_approximation_property_number_theoretic_transfer : product_finite_type → σ → ZMod m)
      (T : product_finite_type → ∀ α, Fin (q α / m)),
      uniform_random_variable (fun o => (A o, X o)) ∧ uniform_random_variable (fun o => (E_le_A o, combined_approximation_property_number_theoretic_transfer o)) ∧
      (∀ α, probability_x (fun o => E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, probability_x (fun o => combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      (∀ α, probability_x (fun o => E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α)) ∧
      Indep (fun o => (E_le_A o, combined_approximation_property_number_theoretic_transfer o)) T ∧ uniform_random_variable (shifted_pair combined_approximation_property_number_theoretic_transfer T) ∧
      mutually_independent (fun α => shifted_pair (fun o => X o α) (shifted_pair (fun o => combined_approximation_property_number_theoretic_transfer o α) (fun o => T o α))) ∧
      ∀ α, probability_x (fun o => lift_vec_to_O (fun o => X o α) o ≠ lift_vec_to_O (fun o => combined_approximation_property_number_theoretic_transfer o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
        (m : ℝ) / q α := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : ∀ α, NeZero (Q α / m) := fun α => ⟨(Nat.div_pos ((integrality_iff_real_cast α).trans (h_mem_3 α)) hm0).ne'⟩
  have : ∀ α, NeZero (q α / m) := fun α => ⟨(Nat.div_pos (integrality_iff_real_cast α) hm0).ne'⟩
  obtain ⟨W, hW, -⟩ := exists_independent_rename
    (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α)))
    (Z := fun _ : product_finite_type => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨h_dvd_factor, h_w_le_truncation⟩ := (indep_pi_iff (E := fun α o => W o α)).1 hW
  have h_mul_le_16 : uniform_random_variable (fun o => ((fun α => mk (Q α) m (W o α).1 : ∀ α, ZMod (Q α)),
      (fun α => mk (q α) m (W o α).2 : ∀ α, ZMod (q α)))) := by
    have h1 := hW.comp (pi_map_preserves_injective (f := fun α (b : (ZMod m × Fin (Q α / m) × ZMod (Q α)) ×
      (ZMod m × Fin (q α / m) × ZMod (q α))) => Prod.map (mk (Q α) m) (mk (q α) m) b)
      fun α => prod_map_preserves_injective (mk_satisfies_uniform_fiber_cardinality _ _) (mk_satisfies_uniform_fiber_cardinality _ _))
    let e : (∀ α, ZMod (Q α) × ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
        invFun := fun r => fun α => (r.1 α, r.2 α)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact indep_equiv_map h1 e
  let e2 : (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
      (((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m))) ×
        (∀ α, (Fin (Q α / m) × ZMod (Q α)) × ZMod (q α)) :=
    { toFun := fun w => (((fun α => (w α).1.1, fun α => (w α).2.1), fun α => (w α).2.2.1),
        fun α => (((w α).1.2.1, (w α).1.2.2), (w α).2.2.2))
      invFun := fun r => fun α => ((r.1.1.1 α, (r.2 α).1.1, (r.2 α).1.2), (r.1.1.2 α, r.1.2 α, (r.2 α).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : uniform_random_variable (shifted_pair (fun o => ((fun α => (W o α).1.1 : σ → ZMod m), (fun α => (W o α).2.1 : σ → ZMod m)))
      (fun o α => (W o α).2.2.1)) :=
    indep_fst (E' := fun o α => (((W o α).1.2.1, (W o α).1.2.2), (W o α).2.2.2)) (indep_equiv_map hW e2)
  obtain ⟨h_idempotent, -, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h2
  have proper_analytic_data_9 : uniform_random_variable (shifted_pair (fun o α => (W o α).2.1) (fun o α => (W o α).2.2.1)) := by
    let eval_rename_sum_inr_eq_aeval_map : ((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m)) ≃
        ((σ → ZMod m) × (∀ α, Fin (q α / m))) × (σ → ZMod m) :=
      { toFun := fun r => ((r.1.2, r.2), r.1.1)
        invFun := fun r => ((r.2, r.1.1), r.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact indep_fst (E' := fun o α => (W o α).1.1) (indep_equiv_map h2 eval_rename_sum_inr_eq_aeval_map)
  have dvr_unique : ∀ α, uniform_random_variable fun o => (W o α).1.2.2 := fun α => by
    let bounded_rational_projection_from_linear_map : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (Q α) × ((ZMod m × Fin (Q α / m)) × (ZMod m × Fin (q α / m) × ZMod (q α))) :=
      { toFun := fun b => (b.1.2.2, ((b.1.1, b.1.2.1), b.2))
        invFun := fun r => ((r.2.1.1, r.2.1.2, r.1), r.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact indep_fst (E' := fun o => (((W o α).1.1, (W o α).1.2.1), (W o α).2)) (indep_equiv_map (h_dvd_factor α) bounded_rational_projection_from_linear_map)
  have poly_inequality : ∀ α, uniform_random_variable fun o => (W o α).2.2.2 := fun α => by
    let bounded_rational_projection_from_linear_map : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (q α) × ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m))) :=
      { toFun := fun b => (b.2.2.2, (b.1, (b.2.1, b.2.2.1)))
        invFun := fun r => (r.2.1, (r.2.2.1, r.2.2.2, r.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact indep_fst (E' := fun o => ((W o α).1, ((W o α).2.1, (W o α).2.2.1))) (indep_equiv_map (h_dvd_factor α) bounded_rational_projection_from_linear_map)
  refine ⟨fun o α => mk (Q α) m (W o α).1, fun o α => mk (q α) m (W o α).2, fun o α => (W o α).1.1,
    fun o α => (W o α).2.1, fun o α => (W o α).2.2.1, h_mul_le_16, h_idempotent, ?_, ?_, ?_, h_ae_linear, proper_analytic_data_9,
    injective_map_composition h_w_le_truncation (fun α b => (mk (q α) m b.2, (b.2.1, b.2.2.1))), ?_⟩
  · intro α
    refine (filter_measure_monotone_filter_measure_lattice fun o ho => ?_).trans (zmod_large_value_probability (dvr_unique α))
    by_contra hb
    exact ho (mk_mod_m_eq_first_component hb).symm
  · intro α
    refine (filter_measure_monotone_filter_measure_lattice fun o ho => ?_).trans (zmod_large_value_probability (poly_inequality α))
    by_contra hb
    exact ho (mk_mod_m_eq_first_component hb).symm
  · intro α
    set A : product_finite_type → ∀ α, ZMod (Q α) := fun o α => mk (Q α) m (W o α).1 with normalized_cross_term
    set X : product_finite_type → ∀ α, ZMod (q α) := fun o α => mk (q α) m (W o α).2 with h_deriv_continuous
    set E_le_A : product_finite_type → σ → ZMod m := fun o α => (W o α).1.1 with e_le_a_def
    set combined_approximation_property_number_theoretic_transfer : product_finite_type → σ → ZMod m := fun o α => (W o α).2.1 with approx_transfer
    obtain ⟨hA, hX, h_bounds⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_mul_le_16
    have h_weight_drop : ∀ α, uniform_random_variable fun o => A o α := ((indep_pi_iff (E := fun α o => A o α)).1 hA).1
    have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := ((indep_pi_iff (E := fun α o => X o α)).1 hX).1
    have hI : Indep (fun o => A o α) (fun o => X o α) :=
      h_bounds.mono (independent_family_measure.loc_composed_measurable A fun a => a α) (independent_family_measure.loc_composed_measurable X fun x => x α)
    have hP : uniform_random_variable (shifted_pair (fun o => A o α) (fun o => X o α)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_weight_drop α, proper_analytic_action_4 α, hI⟩
    have subalgebra_le_e : probability_x (fun o => E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α := by
      refine (filter_measure_monotone_filter_measure_lattice fun o ho => ?_).trans (zmod_large_value_probability (dvr_unique α))
      by_contra hb
      exact ho (mk_mod_m_eq_first_component hb).symm
    have h_eval_ne_prob : probability_x (fun o => combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α := by
      refine (filter_measure_monotone_filter_measure_lattice fun o ho => ?_).trans (zmod_large_value_probability (poly_inequality α))
      by_contra hb
      exact ho (mk_mod_m_eq_first_component hb).symm
    have hsub : {o | E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [slice_by_fixed_q, zmod_shift_add]
      rw [zmod_add_val_eq_when_small _ _ h3]
      push_cast
      rfl
    calc probability_x (fun o => E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o)
        = well_typed_assignment.real {o | E_le_A o α + combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((zmod_shift_add (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ well_typed_assignment.real (({o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ well_typed_assignment.real ({o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o}) +
          well_typed_assignment.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ well_typed_assignment.real {o | E_le_A o α ≠ slice_by_fixed_q m (fun o' => ((A o' α).val : ℤ)) o} +
          well_typed_assignment.real {o | combined_approximation_property_number_theoretic_transfer o α ≠ slice_by_fixed_q m (fun o' => ((X o' α).val : ℤ)) o} +
          well_typed_assignment.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add subalgebra_le_e h_eval_ne_prob) (measure_bound_sum_zmod_vals hP)
  · intro α
    refine (filter_measure_monotone_filter_measure_lattice fun o ho => ?_).trans (zmod_large_value_probability (poly_inequality α))
    by_contra hb
    apply ho
    simp only [lift_vec_to_O]
    rw [zmod_mixed_repr_val_eq hb]
    push_cast
    ring

end spectral_character_approximation.path_x
