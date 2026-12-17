module

public import Proofs.bounded_encoding_sum

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace sign_decomposition_obstruction
variable {𝓦 : gate_structure} {V P Λ Λ' U U₀ : Type} [Fintype V] [Fintype P] [Fintype U] [Fintype U₀] {N z : ℕ}
  {en : P → Bool → V} {n : P → ℕ}

lemma polynomial_invariance_under_index_map {g : (V → Λ → 𝓦.W) → p_adic_condition} (h : lie_algebra_data N en n g) (e : Λ → Λ') :
    lie_algebra_data N en n fun x : V → Λ' → 𝓦.W => g fun v l => x v (e l) := by
  obtain ⟨Θ, C, _, _, k, hc, A, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Θ, C, _, _, k, hc, fun c w => A c (w ∘ Sum.map e id), h1, h2, fun c => gate_structure.comp (h3 c) _,
    fun c x θ θ' ht => ?_, fun x => ?_⟩ <;> simp only [Sum.elim_comp_map, Function.comp_id]
  exacts [h4 c (x ∘ e) θ θ' ht, h5 _]

lemma sum_decomposition_over_sum_type {W : Type} [Fintype W] (Φ : (V → U ⊕ U₀ → W) → p_adic_condition) :
    ∑ y, Φ y = ∑ y : V → U → W, ∑ y' : V → U₀ → W, Φ fun v => Sum.elim (y v) (y' v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun y => (fun v u => y v (.inl u), fun v u => y v (.inr u)),
    fun p v => Sum.elim (p.1 v) (p.2 v), fun y => by ext v (u | u) <;> rfl, fun _ => rfl⟩ _ _
    fun y => congrArg Φ (by ext v (u | u) <;> rfl)

lemma polynomial_decomposition_with_weighted_sum {g : (V → Λ ⊕ U₀ → 𝓦.W) → p_adic_condition} (h : lie_algebra_data N en n g) (hn : ∀ p, n p ≤ z) (hN : N ≤ z)
    (e : U₀ ↪ U)
    (T : (V → U₀ → 𝓦.W) → Prop) {f : (V → Λ → 𝓦.W) → p_adic_condition}
    (hf : ∀ x, f x = ∑ y : V → U₀ → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) * lift_equiv (T y)) :
    ∃ lv, ∃ op : V → Fin z → _, weighted_sum_decomposition_def (U := U ⊕ (P × Fin z ⊕ Fin z)) (card V * (card U₀ + N)) f
      (fun w => fast_growing_structure en n (fun v s => w v (.inr (.inr (.inl s)))) ∧
        T fun v u => w v (.inr (.inl (e u)))) lv op := by
  obtain ⟨lv, op, h1, h2, h3⟩ := (polynomial_invariance_under_index_map h (Sum.map id e)).bound_witness hn hN
  beta_reduce at h3
  refine ⟨fun v => Sum.elim (fun u => ∃ u₀, e u₀ = u) (lv v),
    fun v c (w : Λ ⊕ U ⊕ (P × Fin z ⊕ Fin z) → 𝓦.W) => op v c (w ∘ Sum.elim (Sum.map id .inl)
        (.inr ∘ .inr)),
    fun v c => gate_structure.comp (h1 v c) _, ?_, fun x => ?_⟩
  · calc _ ≤ ∑ v, (card U₀ + (count_in_set (lv v) + count_in_set (op v · ≠ 1))) := sum_le_sum fun v _ => by
          simp only [count_sum_decomposition, Sum.elim_inl, Sum.elim_inr, ← add_assoc]; gcongr
          · exact (le_k_sq e fun u ⟨u₀, hu⟩ => ⟨u₀, trivial, hu⟩).trans (by simp)
          · exact count_monotonicity fun c hc h' => hc (funext fun w => by simp [h'])
      _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_add]; omega
  rw [hf]
  conv_lhs => rw [← sum_curry_pair_type, ← sum_extend_by_default 0 (Prod.map id e)
      (Function.injective_id.prodMap e.injective)]
  conv_rhs => rw [sum_decomposition_over_sum_type, ← sum_curry_pair_type]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [show (fun v => Sum.elim (x v) fun u => a (Prod.map id e (v, u))) =
    fun v l => Sum.elim (x v) (fun u => a (v, u)) (Sum.map id e l) from by ext v (l | l) <;> rfl,
        h3, sum_mul, mul_sum]
  refine Fintype.sum_congr _ _ fun y => ?_
  beta_reduce
  simp only [Sum.comp_elim, Sum.elim_comp_map, Function.comp_id, ← Function.comp_assoc,
      Sum.elim_comp_inl,
    Sum.elim_comp_inr, Prod.map_apply, id_eq, prod_mul_distrib, indicator_prod_eq_forall, Sum.forall, Sum.elim_inl,
        Sum.elim_inr,
    forall_and, ← prop_to_field_indicator_mul, Prod.forall, Prod.exists, Prod.mk.injEq, exists_and_left, exists_eq_left]
  ring

variable {H G₁ : Type} [Fintype H] [Fintype G₁] [AddCommGroup H] {f₁ : G₁ → Equiv.Perm H}
    {d β ld lam : ℕ}

abbrev closure_weighted_set (z β : ℕ) (H G₁ : Type) := ((Fin z × H) × Bool × Fin β) ⊕ ((H × G₁) × Fin z ⊕ Fin z)

def encoding_existence_property {P₀ : Type} [Fintype P₀] (f₁ : G₁ → Equiv.Perm H) (term_zoifiv : P₀ → Bool → H) (β C : ℕ)
    (al : P₀ → ℕ) (r : ℕ)
    (be : H × G₁ → ℕ) : Prop :=
  ∀ (𝓦 : gate_structure) (Λ : Type) (z : ℕ) (cl : P₀ → Bool → Fin z → Λ), (∀ p, al p ≤ z) → C * (∑ p, al p +
      1) ≤ z →
    ∃ lv, ∃ op : H → Fin z → _, weighted_sum_decomposition_def (𝓦 := 𝓦) (U := closure_weighted_set z β H G₁)
      (card H * (2 * β * card H + 1) * (C * (∑ p, al p + 1)))
      (fun x : H → Λ → 𝓦.W => lift_equiv (∀ p (j : Fin z), j < al p →
        x (term_zoifiv p false) (cl p false j) = x (term_zoifiv p true) (cl p true j)))
      (fun w => fast_growing_structure (perm_apply_cond f₁) be (fun v s => w v (.inr (.inr (.inl s)))) ∧
        consistent_indexing (fun _ u t => Sum.inr (Sum.inl (u, t))) r w) lv op

lemma existence_of_bound_constants {P₀ : Type} [Fintype P₀] {term_zoifiv : P₀ → Bool → H} {h : ℕ} (hC : compatible_subring_structure f₁ d β ld lam)
    (hh : ∀ b u, #{p | term_zoifiv p b = u} ≤ h) : ∃ C : ℕ, ∀ al : P₀ → ℕ, ∃ (r : ℕ) (be : H × G₁ → ℕ),
    r ≤ C * (∑ p, al p + 1) ∧ (∀ p, be p ≤ C * (∑ p, al p + 1)) ∧
    card G₁ * ∑ u, ∑ i, be (u, i) ^ 2 + d * (card H * (d * (r * card H * ld) ^ 2)) ≤
      2 * lam * h * ∑ p, al p ^ 2 + C ∧ encoding_existence_property f₁ term_zoifiv β C al r be := by
  obtain ⟨c, hc⟩ := hC
  refine ⟨c, fun al => ?_⟩
  obtain ⟨r, nn, hr, hn, hq, hg⟩ := hc (Σ p, Fin (al p)) (fun j => term_zoifiv j.1 false) (fun j =>
      term_zoifiv j.1 true)
  simp only [Fintype.card_sigma, Fintype.card_fin] at hr hn hg
  have total_coeff_degree : ∀ b, ∑ u, count_in_set (fun j : Σ p, Fin (al p) => term_zoifiv j.1 b = u) ^ 2 ≤ h * ∑ p, al p ^ 2 :=
      fun b => by
    have e1 : ∀ u, count_in_set (fun j : Σ p, Fin (al p) => term_zoifiv j.1 b = u) = ∑ p with term_zoifiv p b = u, al p :=
        fun u => by
      rw [card_eq_sum_indicator, Fintype.sum_sigma, sum_filter]
      exact sum_congr rfl fun p _ => by by_cases hp : term_zoifiv p b = u <;> simp [hp]
    simp only [e1]
    exact (sum_le_sum fun u _ => sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _
        (hh b u))).trans
      (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_fiberwise _ _ _).le)
  refine ⟨r, nn, hr, hn, hq.trans ?_, fun 𝓦 Λ z cl implies_hecke_eigenvec_and_sl2_triple_3 hz => ?_⟩
  · linarith [Nat.mul_le_mul_left lam (add_le_add (total_coeff_degree false) (total_coeff_degree true))]
  obtain ⟨g, hR, boolean_component_weight⟩ := hg 𝓦 Λ (fun j => cl j.1 false (Fin.castLE (implies_hecke_eigenvec_and_sl2_triple_3 j.1) j.2))
    (fun j => cl j.1 true (Fin.castLE (implies_hecke_eigenvec_and_sl2_triple_3 j.1) j.2))
  have hr' := hr.trans hz
  obtain ⟨lv, op, h1, h2, h3⟩ := polynomial_decomposition_with_weighted_sum hR (fun p => (hn p).trans hz) hz
    (((Fin.castLEEmb hr').prodMap (.refl H)).prodMap (.refl (Bool × Fin β)))
    (fun y => ∀ (q : Fin r × H) v t, y v (q, true, t) = y (v + q.2) (q, false, t))
    (f := fun x : H → Λ → 𝓦.W => lift_equiv (∀ p (j : Fin z), j < al p →
        x (term_zoifiv p false) (cl p false j) = x (term_zoifiv p true) (cl p true j)))
    fun x => (prop_to_field_indicator_iff ⟨fun h (j : Σ p, Fin (al p)) => h j.1 _ j.2.2, fun h p (j : Fin z) hj => h
        ⟨p, j, hj⟩⟩).trans
      ((boolean_component_weight x).trans (sum_congr rfl fun y _ => by rw [indicator_prod_eq_forall]))
  refine ⟨lv, op, h1, h2.trans ?_, fun x => (h3 x).trans (sum_congr rfl fun y _ => congrArg _
      (prop_to_field_indicator_iff
    (and_congr_right' ⟨fun h u hu v t => h (⟨u.1, hu⟩, u.2) v t, fun h q v t => h
        (Fin.castLE hr' q.1, q.2) q.1.2 v t⟩)))⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.mul_le_mul_right (card H * card H * (2 * β)) hr]

lemma approximate_composition_preserves_property [Fact (2 ≤ z)] {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z} {R T α : Type} {c : ℕ} {ν : (R → F) → T}
    (h : with_gamma_bound Γ c ν)
    {p : T → Prop} (hp : ∀ ω, p (ν ω)) (g : ∀ s, p s → α) : with_gamma_bound Γ c fun ω => g (ν ω) (hp ω) :=
  (h.map fun s => if hs : p s then g s hs else g _ (hp 0)).congr fun ω => (dif_pos (hp ω)).symm

lemma encoding_lift_lemma {P₀ : Type} [Fintype P₀] {term_zoifiv : P₀ → Bool → H} {C : ℕ} {zeta_norm_bounds : (P₀ → ℕ) → ℕ}
    {be : (P₀ → ℕ) → H × G₁ → ℕ} (hp : ∀ al, encoding_existence_property f₁ term_zoifiv β C al (zeta_norm_bounds al) (be al)) {𝒜 : augmented_filter_structure}
        {X X' R Λ : Type}
    [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) {c c₁ N N' : ℕ} {hypothesis_structure_nonzero_weights : (R →
        F) → Prop}
    {V : (R → F) → (𝒜.auxiliary_structure_hypotheses_transcendence_flatness_framework → 𝒜.W) → p_adic_condition} {q : (R → F) → (X → Λ → 𝒜.W) → Prop} {al : X' → (R → F) → P₀ →
        ℕ}
    (ho : ∀ o, with_gamma_bound 𝒜.Γ c₁ (al o)) {cl : X' → P₀ → Bool → Fin 𝒜.z → Λ} (h1 : ∀ o ω p, al o ω p ≤ 𝒜.z)
    (h2 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ 𝒜.z) (hN : ∀ ω, hypothesis_structure_nonzero_weights ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ N')
    (h : good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 c N hypothesis_structure_nonzero_weights V fun ω a => lift_equiv (q ω a ∧ ∀ o p (j : Fin 𝒜.z), j < al o ω p →
      a (ε (o, term_zoifiv p false)) (cl o p false j) = a (ε (o, term_zoifiv p true)) (cl o p true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (μ : Λ → Λ') (matrix_to_complex : H → (H × G₁) × Fin 𝒜.z → Λ')
      (wronskian_growth_bound : H → Fin 𝒜.z × H → Bool × Fin β → Λ'),
      good_tuple_structure_polynomial_representation_and_determinant_solvers 𝒜 (c + c₁ + (2 * card H + 2 * β + card (H × G₁) + 9)) (N + card H * (2 * β * card H + 1) *
          N') hypothesis_structure_nonzero_weights V
        fun ω (a : X → Λ' → 𝒜.W) => lift_equiv ((q ω (fun x l => a x (μ l)) ∧
          ∀ o, fast_growing_structure (perm_apply_cond f₁) (be (al o ω)) fun v s => a (ε (o, v)) (matrix_to_complex v s)) ∧
          ∀ o, consistent_indexing wronskian_growth_bound (zeta_norm_bounds (al o ω)) fun v => a (ε (o, v))) := by
  choose lv op h_gen_bound using fun o (s : P₀ → ℕ) (hs : (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z) =>
    hp s 𝒜.augmented_at_level Λ 𝒜.z (cl o) hs.1 hs.2
  let P : (P₀ → ℕ) → Prop := fun s => (∀ p, s p ≤ 𝒜.z) ∧ C * (∑ p, s p + 1) ≤ 𝒜.z
  have hs : ∀ o ω, P (al o ω) := fun o ω => ⟨h1 o ω, h2 o ω⟩
  have := good_tuple_structure_polynomial_representation_and_determinant_solvers.congruence_with_auxiliary_decomposition (Q := Unit) (theta_function_properties_trace_identities_and_valuation_bounds.height_sum_le_bounded_arithmetic_instances_3 (theta_function_properties_trace_identities_and_valuation_bounds.height_prod_le (theta_function_properties_trace_identities_and_valuation_bounds.height_prod_le theta_function_properties_trace_identities_and_valuation_bounds.fin (theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements H)) (theta_function_properties_trace_identities_and_valuation_bounds.height_prod_le (theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements Bool)
      (theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements (Fin β))))
      (theta_function_properties_trace_identities_and_valuation_bounds.height_sum_le_bounded_arithmetic_instances_3 (theta_function_properties_trace_identities_and_valuation_bounds.height_prod_le (theta_function_properties_trace_identities_and_valuation_bounds.ring_hom_agreement_on_vanishing_elements (H × G₁)) theta_function_properties_trace_identities_and_valuation_bounds.fin) theta_function_properties_trace_identities_and_valuation_bounds.fin)) (theta_function_properties_trace_identities_and_valuation_bounds.fin.mono (by omega)) (fun _ v o => ε
          (o, v))
    (fun _ v o o' e => congrArg Prod.fst (ε.injective e))
    (fun _ o v u => approximate_composition_preserves_property (ho o) (hs o) fun s hs => lv o s hs v u)
    (fun _ o v u => approximate_composition_preserves_property (ho o) (hs o) fun s hs => op o s hs v u)
    (fun _ o ω => h_gen_bound o _ (hs o ω)) (N' := card H * (2 * β * card H + 1) * N')
    (fun ω hω => by simpa only [Fintype.sum_unique, ← mul_sum] using
      Nat.mul_le_mul_left (card H * (2 * β * card H + 1)) (hN ω hω))
    (germ_data_structure := fun ω a => lift_equiv (q ω a)) (h.congr fun ω a => by simp only [Fintype.prod_unique, indicator_prod_eq_forall,
                         prop_to_field_indicator_mul])
  refine ⟨Λ ⊕ (Unit × H) × closure_weighted_set 𝒜.z β H G₁, inferInstance, Sum.inl, fun v s => .inr (((), v), .inr
      (.inl s)),
    fun v u t => .inr (((), v), .inl (u, t)), (this.mono (by simp; omega) le_rfl).congr fun ω a =>
        ?_⟩
  rw [prop_to_field_indicator_mul]
  exact prop_to_field_indicator_iff ⟨fun ⟨⟨hq, hG⟩, hT⟩ => ⟨hq, fun _ o => ⟨hG o, hT o⟩⟩,
    fun ⟨hq, h⟩ => ⟨⟨hq, fun o => (h () o).1⟩, fun o => (h () o).2⟩⟩

end sign_decomposition_obstruction

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
