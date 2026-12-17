module

public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.measurable_independence_transfer
public import Proofs.crt_sieve_counting_bounds
public import Proofs.zmod_product_counting_2
public import Proofs.normed_cone_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.surjection_cardinality_and_zmod_shift

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.crt_surjectivity_counting_bounds

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]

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


omit [Fintype σ] [DecidableEq σ] in
private theorem cross_swap {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (B : ∀ α, ZMod (Q₀ α)) (B' : ∀ α, ZMod (Q α)) (Z : ∀ α, ZMod (q α)) (X : ∀ α, ZMod (q' α)) (α : σ)
    (h1 : (Z α).val + (X α).val < q α) (h2 : (B' α).val + (X α).val < Q α) :
    zmod_shift_add (zmod_shift_add B B') (zmod_shift_add Z X) α = zmod_shift_add (zmod_shift_add B Z) (zmod_shift_add B' X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (Z α + (((X α).val : ℕ) : ZMod (q α))).val = (Z α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (B' α + (((X α).val : ℕ) : ZMod (Q α))).val = (B' α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [zmod_shift_add, e1, e2]
  push_cast
  ring

open Classical in
theorem noncommutativity_cardinality_bound {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) ×
        ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        zmod_shift_add (zmod_shift_add p.2.1.1 p.2.1.2) (zmod_shift_add p.2.2.1 p.2.2.2) ≠
          zmod_shift_add (zmod_shift_add p.2.1.1 p.2.2.1) (zmod_shift_add p.2.1.2 p.2.2.2)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card Unit *
        Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
        Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) := by
  set Ω := Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  set N : ℝ := Fintype.card Unit * Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
    Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  have hN : (Fintype.card Ω : ℝ) = N := by
    simp only [Ω, N, Fintype.card_prod]; push_cast; ring
  let period_matrix_col0 : σ → Finset Ω := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.1 α).val + (p.2.2.2 α).val
  let geodesic_triangle_bound : σ → Finset Ω := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1.2 α).val + (p.2.2.2 α).val
  have hsub : (Finset.univ.filter fun p : Ω =>
        zmod_shift_add (zmod_shift_add p.2.1.1 p.2.1.2) (zmod_shift_add p.2.2.1 p.2.2.2) ≠
          zmod_shift_add (zmod_shift_add p.2.1.1 p.2.2.1) (zmod_shift_add p.2.1.2 p.2.2.2)) ⊆
      Finset.univ.biUnion fun α => period_matrix_col0 α ∪ geodesic_triangle_bound α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, period_matrix_col0, geodesic_triangle_bound,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact cross_swap p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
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
    let f : Ω → ZMod (q' α) × ZMod (q α) := fun p => (p.2.2.2 α, p.2.2.1 α)
    have hb : uniform_fiber_cardinality f :=
      surjection_composition (surjection_composition (surjection_composition (prod_snd_is_valid (Φ := Unit)) prod_snd_is_valid)
        (matrix_word_data.equiv_is_valid (Equiv.prodComm (∀ β, ZMod (q β)) (∀ β, ZMod (q' β)))))
        (surjection_prod_map (surjective_projection (Γ := fun β => ZMod (q' β)) α)
          (surjective_projection (Γ := fun β => ZMod (q β)) α))
    have hc := surjection_fiber_cardinality_identity hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (q' α) (q α) (h_eq_q α)
    have norm_inv_two_complex_le_one : ((period_matrix_col0 α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [period_matrix_col0, f])
    exact ratio_bound_eight (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) norm_inv_two_complex_le_one (by exact_mod_cast hw) valuation_bound_submodule_2
  have exists_lift_with_decomposition : ∀ α, ((geodesic_triangle_bound α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    let f : Ω → ZMod (q' α) × ZMod (Q α) := fun p => (p.2.2.2 α, p.2.1.2 α)
    have hb : uniform_fiber_cardinality f :=
      surjection_composition (surjection_composition (surjection_composition (prod_snd_is_valid (Φ := Unit))
          (surjection_prod_map (prod_snd_is_valid (Φ := ∀ β, ZMod (Q₀ β))) (prod_snd_is_valid (Φ := ∀ β, ZMod (q β)))))
        (matrix_word_data.equiv_is_valid (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β)))))
        (surjection_prod_map (surjective_projection (Γ := fun β => ZMod (q' β)) α)
          (surjective_projection (Γ := fun β => ZMod (Q β)) α))
    have hc := surjection_fiber_cardinality_identity hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := zmod_pair_cardinality_bound_surjection_cardinality_and_zmod_shift (q' α) (Q α) (h_mem_3 α)
    have norm_inv_two_complex_le_one : ((geodesic_triangle_bound α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [geodesic_triangle_bound, f])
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

private theorem le_act_congruence {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ index_map_x : approximation_data_field_sieve_construction w Γ} {y y' : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = index_map_x.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act index_map_x y' δ := by
  refine ⟨h.1, fun A X h_mul_le_16 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X h_mul_le_16

private theorem le_act_equivariance {Γ Δ Θ tiling_type : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype tiling_type]
    {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → tiling_type) (b : tiling_type → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (perturbed_element_construction ρ φ ξ) (perturbed_element_construction ρ ψ y) δ := by
  have h' := le_additivity h (le_entropy_transfer h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine le_act_congruence h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [midpoint_zero_left]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [midpoint_zero_left]
    rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem injectivity_of_crt_map {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => zmod_shift_add a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [zmod_shift_add] at h'
  exact add_right_cancel h'

omit [DecidableEq σ] in
private theorem chinese_remainder_bijectivity_zmod_equidistribution_main {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : ∀ α, ZMod (Q α) => zmod_shift_add a d := by
  rw [← Finite.injective_iff_bijective]
  exact injectivity_of_crt_map d

omit [DecidableEq σ] in
private theorem bijectivity_of_crt_map {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (injectivity_of_crt_map d.1 h.1) (injectivity_of_crt_map d.2 h.2)

theorem transfer_le_bound (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q Q₀ Q' q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    [∀ α, NeZero (q' α)] {a : σ → ℕ → ℝ → ℝ≥0} (pair_second_component : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (a α)) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {δ₁ S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) (hτ1 : 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ ≤ 1)
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α) (θ : ℝ≥0)
    (left_kernel_of_one_minus_eps : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) y δ₁) :
    Le zmod_shift_add (push_product_fst_snd θ Q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (push_product_fst_snd θ q' y)
      (δ₁ + Fintype.card σ * sc.T ^ (-10 : ℝ) +
        100 * Fintype.card σ * √sc.T * sqrt_three_tau_power_plus_tau_h (2 * Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h1 := le_map_index left_kernel_of_one_minus_eps (product_map_surjective_zmod_product_counting_bound (Q₀ := q) (Q := q'))
  have hj : uniform_fiber_cardinality (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => zmod_shift_add p.2.1 p.2.2) :=
    surjection_composition (prod_snd_is_valid (Φ := Unit)) (product_map_surjective_zmod_product_counting_bound (Q₀ := Q₀) (Q := Q'))
  have hn : corner_distance_structure (perturbed_element_construction 1 Prod.fst (preimage_2 _ hj (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (perturbed_element_construction 1 Prod.fst (preimage_2 Prod.snd prod_snd_is_valid
        (preimage_2 _ (product_map_surjective_zmod_product_counting_bound (Q₀ := Q₀) (Q := Q')) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := noncommutativity_cardinality_bound (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') analytic_approx hq hQ
  have h2 := matrix_word_data.action_transfer_le_property (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (zmod_shift_add p.1 d.1, zmod_shift_add p.2 d.2))
    bijectivity_of_crt_map hj 1 hn (sieve_bound_with_log_sum hT hσ pair_second_component J₀ hS) (by positivity) hτ1
    (by convert hc using 4) h1
  have h3 := le_act_equivariance h2 θ Prod.snd Prod.snd (fun e x => zmod_shift_add x e) (fun e => injectivity_of_crt_map e)
    (fun _ _ => rfl)
  have h4 := le_act_equivariance h3 2 Prod.fst Prod.fst (fun e x => zmod_shift_add x e) (fun e => injectivity_of_crt_map e)
    (fun _ _ => rfl)
  have h5 := le_act_equivariance h4 2 Prod.snd Prod.snd (fun e x => zmod_shift_add x e) (fun e => injectivity_of_crt_map e)
    (fun _ _ => rfl)
  have reduction_coordinate_height_dichotomy := le_truncation h5 2
  have h7 := le_product_projection (fst_projection_fn := zmod_shift_add) (fun d => chinese_remainder_bijectivity_zmod_equidistribution_main d) (fun _ _ => rfl) reduction_coordinate_height_dichotomy
  refine le_monotone_in_delta (le_act_congruence h7 (fun A => rfl) (fun X => rfl)) (le_of_eq ?_)
  ring

end spectral_character_approximation.surjection_cardinality_and_zmod_shift
