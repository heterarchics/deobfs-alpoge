module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.independence_measure_action
public import Proofs.measurable_independence_transfer
public import Proofs.equidistribution_height_bound
public import Proofs.zmod_equidistribution
public import Proofs.distance_weight_triangle_bounds
public import Proofs.entropy_distance_bounds
public import Proofs.weighted_integral_cone
public import Proofs.equidistribution_density
public import Proofs.sieve_weighted_measure
public import Proofs.transport_shift_bounds
public import Proofs.zmod_lift_independence
public import Proofs.error_amplification_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_surjectivity_counting_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem swap_pair_eqv_reverse (q' : σ → ℕ) [∀ α, NeZero (q' α)] :
    uniform_fiber_cardinality (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmod_shift_add d.2 d.1) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmod_shift_add a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun X => ⟨(X, fun α => c α - ((X α).val : ZMod (q α))), by
        funext α; simp [zmod_shift_add]⟩
      left_inv := by
        rintro ⟨⟨X, A⟩, h⟩
        subst h
        ext α <;> simp [zmod_shift_add]
      right_inv := fun X => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem decompose_element_via_swap (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    product_structure_qprime_q 1 q' y = approximation_data_field_sieve_construction.cycle_add (preimage_2 _ (swap_pair_eqv_reverse q') y)
      (preimage_2 Prod.snd prod_snd_is_valid (approximation_data_field_sieve_construction.scaled_cycle 1)) := by
  unfold product_structure_qprime_q approximation_data_field_sieve_construction.cycle_add preimage_2 approximation_data_field_sieve_construction.preimage_2 approximation_data_field_sieve_construction.scaled_cycle
  congr

private theorem triple_product_surjective {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] (q' : σ → ℕ) [∀ α, NeZero (q' α)] :
    uniform_fiber_cardinality (fun z : (∀ α, ZMod (Q₀ α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
      fun α => (z.1 α, z.2.2 α)) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) //
      (fun α => (z.1 α, z.2.2 α)) = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun z => z.1.2.1
      invFun := fun X => ⟨(fun α => (c α).1, (X, fun α => (c α).2)), by funext α; rfl⟩
      left_inv := by
        rintro ⟨⟨a, X, A⟩, h⟩
        subst h
        rfl
      right_inv := fun X => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_mul_distrib]
  ring

private theorem two_mod_sub_map_surjective (M m : ℕ) [NeZero M] [NeZero m] :
    uniform_fiber_cardinality (fun z : ZMod M × ZMod m => z.1 - ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 - ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c + ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem crt_approximation_bound_crt_surjectivity_counting_bounds {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0} (q' : σ → ℕ)
    [∀ α, NeZero (q' α)] (J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (a α)) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (h_tau_nonneg : 0 ≤ τ₀)
    (h_mem_3 : ∀ α, (q α : ℝ) ≤ τ₀ * Q₀ α) (h_q_exists_3 : ∀ α, Real.log (q α) ≤ sc.T) :
    Le (fun (B : ∀ α, ZMod (Q₀ α)) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        fun α => B α - (((d.2 α).val : ℕ) : ZMod (Q₀ α)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (preimage_2 Prod.snd prod_snd_is_valid (approximation_data_field_sieve_construction.scaled_cycle 1))
      (Fintype.card σ * (70 * sc.e + 40 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => ?_, ?_⟩
  · exact (Equiv.subRight (fun α => (((d.2 α).val : ℕ) : ZMod (Q₀ α)))).bijective
  intro A V mem_v_all
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have hU : uniform_random_variable fun ω α => (A ω α, (V ω).2 α) := uniform_random_variable.comp mem_v_all (triple_product_surjective (Q₀ := Q₀) (q := q) q')
  obtain ⟨hV1, -⟩ := indep_pi_iff.1 hU
  have hX' : ∀ α, uniform_random_variable fun ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    uniform_random_variable.comp (hV1 α) (two_mod_sub_map_surjective (Q₀ α) (q α))
  have hΔ : ∀ α, Real.log (Fintype.card (ZMod (q α))) ≤ sc.T := fun α => by
    rw [ZMod.card]; exact h_q_exists_3 α
  have hκ : ∀ α (d : ZMod (q α)), |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ τ₀ * Q₀ α := fun α d => by
    have hd : (d.val : ℝ) ≤ q α := by exact_mod_cast (ZMod.val_lt d).le
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact hd.trans (h_mem_3 α)
  have hpr : ∀ α, probability_x (fun ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)) ≠
      shift_label (fun ω => A ω α) (fun ω => -((((V ω).2 α).val : ℕ) : ℤ)) ω) ≤ τ₀ :=
    fun α => (modular_update_probability.prob_of_false fun ω h => h (by simp [shift_label, sub_eq_add_neg])).trans_le h_tau_nonneg
  have key := w.filter_shifted_sum_distance_bound J₀ (fun α ω => A ω α) (fun α ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)))
    (fun α ω => (V ω).2 α) hΔ hU hX' (fun α d => -((d.val : ℕ) : ℤ)) h_tau0_nonneg hκ hpr
  rw [dist_comm]
  change dist (w.multi_sieve_apply J₀ (fun α ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
      (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => (V ω).2 α))
    (w.multi_sieve_apply J₀ (fun α ω => A ω α) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω α => (V ω).2 α)) ≤ _
  rw [one]
  exact key

private theorem add_comm' {Γ : Type} [Fintype Γ] (y p : approximation_data_field_sieve_construction w Γ) : add y p = add p y := by
  unfold add approximation_data_field_sieve_construction.cycle_add
  congr 1
  funext X
  exact normed_smul_metric_space.op_commutativity _ _

theorem crt_approximation_bound_general {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0} (q' : σ → ℕ)
    [∀ α, NeZero (q' α)] (J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (a α)) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {δ₁ τ₀ : ℝ}
    (left_kernel_of_one_minus_eps : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y δ₁) (h_tau0_nonneg : τ₀ ≤ 1 / 4) (h_tau_nonneg : 0 ≤ τ₀)
    (h_mem_3 : ∀ α, (q α : ℝ) ≤ τ₀ * Q₀ α) (h_q_exists_3 : ∀ α, Real.log (q α) ≤ sc.T) :
    Le (fun (B : ∀ α, ZMod (Q₀ α)) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        fun α => zmod_shift_add B (zmod_shift_add d.2 d.1) α - (((d.2 α).val : ℕ) : ZMod (Q₀ α)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (product_structure_qprime_q 1 q' y)
      (δ₁ + Fintype.card σ * (70 * sc.e + 40 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T)) := by
  have h1 := le_monotone_under_add_right (le_map_index left_kernel_of_one_minus_eps (swap_pair_eqv_reverse q'))
    (preimage_2 Prod.snd prod_snd_is_valid (approximation_data_field_sieve_construction.scaled_cycle 1))
  have h2 := le_monotone_under_add_right (crt_approximation_bound_crt_surjectivity_counting_bounds q' J₀ h_tau0_nonneg h_tau_nonneg h_mem_3 h_q_exists_3)
    (preimage_2 _ (swap_pair_eqv_reverse q') y)
  rw [add_comm'] at h2
  rw [decompose_element_via_swap]
  exact le_compose h1 h2

open Classical in
private theorem surjection_fiber_cardinality_identity {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : uniform_fiber_cardinality f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem surjection_composition {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : uniform_fiber_cardinality f) (hg : uniform_fiber_cardinality g) : uniform_fiber_cardinality (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := surjection_fiber_cardinality_identity hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem surjection_prod_map {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Γ'} {g : Δ → Δ'} (hf : uniform_fiber_cardinality f) (hg : uniform_fiber_cardinality g) : uniform_fiber_cardinality (Prod.map f g) := by
  intro c
  have e : {x : Γ × Δ // Prod.map f g x = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), by ext <;> simp [y.1.2, y.2.2]⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod]
  have := hf c.1; have := hg c.2
  calc Nat.card {a // f a = c.1} * Nat.card {b // g b = c.2} * (Fintype.card Γ' * Fintype.card Δ')
      = (Nat.card {a // f a = c.1} * Fintype.card Γ') * (Nat.card {b // g b = c.2} * Fintype.card Δ') := by ring
    _ = _ := by rw [hf c.1, hg c.2]

private theorem surjective_projection {Γ : σ → Type} [∀ α, Fintype (Γ α)] (α : σ) :
    uniform_fiber_cardinality (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

open Classical in
private theorem zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (n m : ℕ) [NeZero n] [NeZero m] (hnm : n ≤ m) :
    (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val).card ≤ n * n := by
  have hsub : (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val) ⊆
      (Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
    have := ZMod.val_lt z.1
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, ZMod.card]
  refine Nat.mul_le_mul_left _ ?_
  have hinj : Set.InjOn (fun a : ZMod m => a.val - (m - n))
      (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val : Finset (ZMod m)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    exact ZMod.val_injective m (by omega)
  have := Finset.card_le_card_of_injOn (fun a : ZMod m => a.val - (m - n)) (t := Finset.range n)
    (fun a ha => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_range, Set.mem_Iio]
      have := ZMod.val_lt a
      omega) hinj
  simpa using this

private theorem ratio_bound_eight {c s n m N : ℝ} (hn : 0 < n) (hm : 0 < m) (h : c * (n * m) = s * N)
    (hs : s ≤ n * n) (hN : 0 ≤ N) : c ≤ n / m * N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have : n * (c * m) ≤ n * (n * N) := by nlinarith
  exact le_of_mul_le_mul_left this hn

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] in
private theorem crt_carry_identity {Q₀ Q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (q' α)]
    (W : ∀ α, ZMod (Q₀ α)) (b : ∀ α, ZMod (Q α)) (X : ∀ α, ZMod (q' α)) (A : ∀ α, ZMod (q α)) (α : σ)
    (h1 : (A α).val + (X α).val < q α) (h2 : (b α).val + (X α).val < Q α) :
    zmod_shift_add (zmod_shift_add W b) (zmod_shift_add A X) α - (((A α).val : ℕ) : ZMod (Q₀ α)) = zmod_shift_add W (zmod_shift_add b X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (A α + (((X α).val : ℕ) : ZMod (q α))).val = (A α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (b α + (((X α).val : ℕ) : ZMod (Q α))).val = (b α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [zmod_shift_add, e1, e2]
  push_cast
  ring

open Classical in
theorem crt_collision_bound {Q₀ Q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) ×
        ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (fun α => zmod_shift_add (zmod_shift_add p.1 p.2.1) (zmod_shift_add p.2.2.2 p.2.2.1) α -
          (((p.2.2.2 α).val : ℕ) : ZMod (Q₀ α))) ≠ zmod_shift_add p.1 (zmod_shift_add p.2.1 p.2.2.1)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card (∀ α, ZMod (Q₀ α)) * Fintype.card (∀ α, ZMod (Q α)) *
        Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))) := by
  set zmod_product_type := (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
  set N : ℝ := Fintype.card (∀ α, ZMod (Q₀ α)) * Fintype.card (∀ α, ZMod (Q α)) *
    Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
  have hN : (Fintype.card zmod_product_type : ℝ) = N := by
    simp only [zmod_product_type, N, Fintype.card_prod]; push_cast; ring
  let period_matrix_col0 : σ → Finset zmod_product_type := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.2 α).val + (p.2.2.1 α).val
  let geodesic_triangle_bound : σ → Finset zmod_product_type := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1 α).val + (p.2.2.1 α).val
  have hsub : (Finset.univ.filter fun p : zmod_product_type =>
        (fun α => zmod_shift_add (zmod_shift_add p.1 p.2.1) (zmod_shift_add p.2.2.2 p.2.2.1) α -
          (((p.2.2.2 α).val : ℕ) : ZMod (Q₀ α))) ≠ zmod_shift_add p.1 (zmod_shift_add p.2.1 p.2.2.1)) ⊆
      Finset.univ.biUnion fun α => period_matrix_col0 α ∪ geodesic_triangle_bound α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, period_matrix_col0, geodesic_triangle_bound,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact crt_carry_identity p.1 p.2.1 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
  have valuation_bound_submodule_2 : 0 ≤ N := by positivity
  have h_eq_q : ∀ α, q' α ≤ q α := fun α => by
    have h := hq α
    have : (q' α : ℝ) ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have h_mem_3 : ∀ α, q' α ≤ Q α := fun α => by
    have h := hQ α
    have : (q' α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have hw1 : ∀ α, ((period_matrix_col0 α).card : ℝ) ≤ (q' α / q α) * N := by
    intro α
    have hb : uniform_fiber_cardinality (Prod.map (fun a : ∀ β, ZMod (q' β) => a α) (fun a : ∀ β, ZMod (q β) => a α) ∘
        (Prod.snd ∘ Prod.snd : zmod_product_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))) :=
      surjection_composition (surjection_composition prod_snd_is_valid prod_snd_is_valid)
        (surjection_prod_map (surjective_projection α) (surjective_projection α))
    have hc := surjection_fiber_cardinality_identity hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (q' α) (q α) (h_eq_q α)
    have norm_inv_two_complex_le_one : ((period_matrix_col0 α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      simp only [Fintype.card_prod, ZMod.card] at this
      push_cast at this
      try simp only [Function.comp] at this
      convert this using 4 <;> (ext; simp [period_matrix_col0])
    exact ratio_bound_eight (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) norm_inv_two_complex_le_one (by exact_mod_cast hw) valuation_bound_submodule_2
  have exists_lift_with_decomposition : ∀ α, ((geodesic_triangle_bound α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    have hb : uniform_fiber_cardinality (fun p : zmod_product_type => (p.2.2.1 α, p.2.1 α)) := by
      have h1 : uniform_fiber_cardinality (Prod.map (id : (∀ β, ZMod (Q β)) → _) (Prod.fst :
          (∀ β, ZMod (q' β)) × (∀ β, ZMod (q β)) → _)) :=
        surjection_prod_map (matrix_word_data.equiv_is_valid (Equiv.refl _)) prod_fst_is_valid
      have h2 := surjection_composition (surjection_composition (prod_snd_is_valid (Φ := ∀ β, ZMod (Q₀ β))) h1)
        (matrix_word_data.equiv_is_valid (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β))))
      exact surjection_composition h2 (surjection_prod_map (surjective_projection (Γ := fun β => ZMod (q' β)) α)
        (surjective_projection (Γ := fun β => ZMod (Q β)) α))
    have hc := surjection_fiber_cardinality_identity hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (q' α) (Q α) (h_mem_3 α)
    have norm_inv_two_complex_le_one : ((geodesic_triangle_bound α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      simp only [Fintype.card_prod, ZMod.card] at this
      push_cast at this
      try simp only [Function.comp] at this
      convert this using 4
      ext; simp
    exact ratio_bound_eight (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) norm_inv_two_complex_le_one (by exact_mod_cast hw) valuation_bound_submodule_2
  have cumulative_implication : (0 : ℝ) < T ^ 4 := by positivity
  have hr : ∀ α, (q' α : ℝ) / q α + q' α / Q α ≤ 2 * (T ^ 4)⁻¹ := by
    intro α
    have h1 : (q' α : ℝ) / q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ cumulative_implication]
      exact hq α
    have h2 : (q' α : ℝ) / Q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ cumulative_implication]
      exact hQ α
    linarith
  calc _ ≤ ((Finset.univ.biUnion fun α => period_matrix_col0 α ∪ geodesic_triangle_bound α).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((period_matrix_col0 α).card + (geodesic_triangle_bound α).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun α _ => Finset.card_union_le _ _)
    _ ≤ ∑ α : σ, (2 * (T ^ 4)⁻¹ * N) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have := hr α
        nlinarith [hw1 α, exists_lift_with_decomposition α]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end spectral_character_approximation.crt_surjectivity_counting_bounds
