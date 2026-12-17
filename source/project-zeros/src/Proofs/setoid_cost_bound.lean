module

public import Proofs.setoid_quotient_weighted

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
open Flat (eval_subst_valuation)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem image_card_factorization [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : setoid_respects_action Γ σ) (hσ' : setoid_respects_action Γ σ')
    (ht : setoid_irreducible Γ σ') (h : σ ≤ σ') :
    ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ function_from_p ρ + function_from_p σ' ≤ function_from_p σ := by
  obtain ⟨x₀⟩ : Nonempty Ω := inferInstance
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ (g : Γ) a, π (hσ.equiv_index g a) = hσ'.equiv_index g (π a) := fun g a =>
    Quotient.inductionOn a fun _ => rfl
  have hg : ∀ b : Quotient σ', ∃ g : Γ, hσ'.equiv_index g b = ⟦x₀⟧ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ => Quotient.sound
  choose g hg using hg
  let Fib := {a // π a = ⟦x₀⟧}
  let r : Quotient σ → Fib := fun a => ⟨hσ.equiv_index (g (π a)) a, by rw [hπ, hg]⟩
  let f : Ω → Fib := fun x => r ⟦x⟧
  refine ⟨Setoid.ker f, fun x x' hx => congrArg r (Quotient.sound hx), fun x x' hx => ?_, ?_⟩
  · have e := congrArg Subtype.val hx.2
    change hσ.equiv_index (g (π ⟦x⟧)) ⟦x⟧ = hσ.equiv_index (g (π ⟦x'⟧)) ⟦x'⟧ at e
    rw [show π ⟦x⟧ = π ⟦x'⟧ from Quotient.sound hx.1] at e
    exact Quotient.exact ((hσ.equiv_index _).injective e)
  have hb : ∀ b (a : Fib), π (hσ.equiv_index (g b)⁻¹ a) = b := fun b a => by
    rw [hπ, a.2, ← hg b, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply]
  have hinj : Function.Injective fun p : Quotient σ' × Quotient (Setoid.ker f) =>
      hσ.equiv_index (g p.1)⁻¹ (Setoid.kerLift f p.2).1 := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ e
    obtain rfl : b = b' := (hb b _).symm.trans ((congrArg π e).trans (hb b' _))
    exact Prod.ext rfl (Setoid.kerLift_injective f (Subtype.ext ((hσ.equiv_index _).injective e)))
  have hC := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hC
  haveI : Nonempty (Quotient σ') := ⟨⟦x₀⟧⟩
  haveI : Nonempty (Quotient (Setoid.ker f)) := ⟨⟦x₀⟧⟩
  have h1 : (0 : ℝ) < Nat.card (Quotient (Setoid.ker f)) := Nat.cast_pos.2 Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (Quotient σ') := Nat.cast_pos.2 Nat.card_pos
  rw [function_from_p, function_from_p, function_from_p, ← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (by rw [mul_comm]; exact_mod_cast hC)

omit [Fintype Ω] in
theorem top_setoid_cost_zero [Nonempty Ω] : function_from_p (⊤ : Setoid Ω) = 0 := by
  rw [function_from_p, Nat.card_eq_one_iff_unique.2
    ⟨Quotient.subsingleton_iff.2 rfl, ⟨⟦Classical.arbitrary Ω⟧⟩⟩]
  simp

open Pointwise in
theorem variance_of_sum_on_product (y : V → euclidean_plane) (k : A → euclidean_plane) {D : Finset V} {M : Finset A} (hD : D.Nonempty)
    (hM : M.Nonempty) :
    lub_value (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = lub_value y D + lub_value k M := by
  rw [lub_value, lub_value, lub_value, ← diameter_add_add (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def germ_dilation (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → euclidean_plane) (k : A ⊕ C → euclidean_plane) {s : V → Setoid Ω}
  {B : Finset V}

private theorem cost_inequality_via_setoid_step [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω}
    (hs : setoid_respects_action Γ (s u)) (hσ' : setoid_respects_action Γ σ') (ht : setoid_irreducible Γ σ') (h : s u ≤ σ')
    (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    flat_evaluation G w (fun p => y p.1 + k p.2) (germ_dilation s B (s u)) + (eval_subst_valuation k - eval_subst_valuation (k ∘ .inl)) * function_from_p σ' ≤
      flat_evaluation G w (fun p => y p.1 + k p.2) (germ_dilation s B σ') + (eval_subst_valuation k - eval_subst_valuation (k ∘ .inl)) * function_from_p (s u) := by
  classical
  haveI : Nonempty V := ⟨u⟩
  obtain ⟨ρ, h_lt_rho, hρ, fiber_ratio_result⟩ := image_card_factorization hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  let M : Finset (A ⊕ C) := univ.image Sum.inl
  have h_coeff_mul_inv : u ∈ D := mem_filter.2 ⟨hu, le_rfl⟩
  have hM : M.Nonempty := univ_nonempty.image _
  have hle : ∀ p ∈ D ×ˢ M, germ_dilation s B σ' p ≤ ρ := by
    simp only [M, mem_product, mem_image]
    rintro ⟨v, c⟩ ⟨boolean_component_weight, a, -, rfl⟩
    exact (mem_filter.1 boolean_component_weight).2.trans h_lt_rho
  have tell := general_meet_weighted_bound G w (fun p => y p.1 + k p.2)
    ⟨(u, hM.choose), mem_product.2 ⟨h_coeff_mul_inv, hM.choose_spec⟩⟩ hle (D ×ˢ univ)
  rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), variance_of_sum_on_product y k ⟨u, h_coeff_mul_inv⟩
    univ_nonempty, variance_of_sum_on_product y k ⟨u, h_coeff_mul_inv⟩ hM] at tell
  have e1 : lub_value k univ = eval_subst_valuation k := by rw [eq_range, lub_value, coe_univ, Set.image_univ]
  have e2 : lub_value k M = eval_subst_valuation (k ∘ (Sum.inl : A → A ⊕ C)) := by
    show lub_value k (univ.image Sum.inl) = _
    rw [eq_range, lub_value, coe_image, coe_univ, Set.image_image, Set.image_univ]; try rfl
  have hc : eval_subst_valuation (k ∘ (Sum.inl : A → A ⊕ C)) ≤ eval_subst_valuation k :=
    convex_hull_monotone_indexed_norm_entropy_fiber_3 _ _ fun a => subset_convexHull ℝ _ ⟨_, rfl⟩
  have hk : ∀ p : V × (A ⊕ C), meet_respects_action (germ_dilation s B σ') (D ×ˢ univ) ρ p ≤ germ_dilation s B (s u) p := by
    rintro ⟨v, c | c⟩
    · exact meet_refine_le_original _ _ _ _
    by_cases boolean_component_weight : v ∈ B
    swap
    · simp [germ_dilation, boolean_component_weight]
    by_cases hvu : s v ≤ s u
    · simpa [meet_respects_action, D, germ_dilation, boolean_component_weight, hvu, sup_eq_right.2 (hvu.trans h)] using hρ
    have h' := (hnext v boolean_component_weight).resolve_left hvu
    simp [meet_respects_action, D, germ_dilation, boolean_component_weight, hvu, sup_eq_left.2 h', sup_eq_left.2 (h.trans h')]
  have anti := antitone_in_setoid_family G w (fun p => y p.1 + k p.2) hk
  have hcb := mul_le_mul_of_nonneg_left fiber_ratio_result (sub_nonneg.2 hc)
  rw [e1, e2] at tell
  linarith

theorem cost_bound_by_top_setoid [Nonempty Ω] [Nonempty A] (hs : ∀ v, setoid_respects_action Γ (s v)) (ht : ∀ v ∈ B, setoid_irreducible Γ (s v))
    (ξ : V → ℝ) (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    flat_evaluation G w (fun p => y p.1 + k p.2) (germ_dilation s B (s u)) ≤
      flat_evaluation G w (fun p => y p.1 + k p.2) (germ_dilation s B ⊤) + (eval_subst_valuation k - eval_subst_valuation (k ∘ .inl)) * function_from_p (s u) := by
  classical
  induction hn : (B.filter fun v => ¬ s v ≤ s u).card using Nat.strong_induction_on
    generalizing u with
  | _ n ih =>
    rcases (B.filter fun v => ¬ s v ≤ s u).eq_empty_or_nonempty with hE | hE
    · have := cost_inequality_via_setoid_step G w y k hu (hs u) top_setoid_transitive_under_group ((ht u hu).mono le_top) le_top fun v boolean_component_weight =>
        .inl (not_not.1 (filter_eq_empty_iff.1 hE boolean_component_weight))
      rw [top_setoid_cost_zero] at this
      linarith
    obtain ⟨u', h_u_prime_mem, exists_orthogonal_nilpotent_element⟩ := exists_min_image _ ξ hE
    obtain ⟨mem_witness, hu'⟩ := mem_filter.1 h_u_prime_mem
    have hle : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' mem_witness) fun h' =>
      absurd (hξ u' mem_witness u hu h') hu'
    have hlt : (B.filter fun v => ¬ s v ≤ s u').card < n := hn ▸ card_lt_card
      ⟨fun v boolean_component_weight => mem_filter.2 ⟨(mem_filter.1 boolean_component_weight).1, fun h' => (mem_filter.1 boolean_component_weight).2 (h'.trans hle)⟩,
        fun h' => (mem_filter.1 (h' h_u_prime_mem)).2 le_rfl⟩
    have ih' := ih _ hlt (u := u') mem_witness rfl
    have step := cost_inequality_via_setoid_step G w y k hu (hs u) (hs u') (ht u' mem_witness) hle fun v boolean_component_weight => by
      by_cases hc : s v ≤ s u
      · exact .inl hc
      · exact .inr (hξ u' mem_witness v boolean_component_weight (exists_orthogonal_nilpotent_element v (mem_filter.2 ⟨boolean_component_weight, hc⟩)))
    linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.setoid_quotient_action
