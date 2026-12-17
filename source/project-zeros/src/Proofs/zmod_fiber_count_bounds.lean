module

public import Proofs.diophantine_approximation_stability

@[expose] public section

noncomputable section
open scoped BigOperators
namespace spectral_character_approximation.main_structure_spectral_character_approximation.fiber_count_zmod_approx

theorem fiber_count_equivalence_bound {α β C : Type} [Fintype α] [Fintype β] [Fintype C] [DecidableEq C]
    (fa : α → C) (fb : β → C) (h : Fintype.card α = Fintype.card β) :
    ∃ e : α ≃ β, (Finset.univ.filter fun a => fb (e a) ≠ fa a).card ≤
      ∑ c, ((Finset.univ.filter fun a => fa a = c).card - (Finset.univ.filter fun b => fb b = c).card) := by
  classical
  set m : C → ℕ := fun c =>
    min (Finset.univ.filter fun a => fa a = c).card (Finset.univ.filter fun b => fb b = c).card
  have hA : ∀ c, ∃ t ⊆ Finset.univ.filter (fun a => fa a = c), t.card = m c :=
    fun c => Finset.exists_subset_card_eq (min_le_left _ _)
  have hB : ∀ c, ∃ t ⊆ Finset.univ.filter (fun b => fb b = c), t.card = m c :=
    fun c => Finset.exists_subset_card_eq (min_le_right _ _)
  choose exponential_map_definition htA obtain_pair using hA
  choose auxiliary_expr_a23 h_teichmuller_zero h_aux_bound_3 using hB
  let analytic_apply_shift : α → Prop := fun a => a ∈ exponential_map_definition (fa a)
  let pB : β → Prop := fun b => b ∈ auxiliary_expr_a23 (fb b)
  have fiber_card_eq_mc : ∀ c, Fintype.card {x : {a // analytic_apply_shift a} // fa x.1 = c} = m c := by
    intro c
    rw [← obtain_pair c, Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter analytic_apply_shift (fun a => fa a = c)),
      Fintype.card_subtype]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, analytic_apply_shift]
    constructor
    · rintro ⟨h1, rfl⟩; exact h1
    · intro h2
      have h3 := (Finset.mem_filter.1 (htA c h2)).2
      exact ⟨h3 ▸ h2, h3⟩
  have h_fiber_card_eq : ∀ c, Fintype.card {x : {b // pB b} // fb x.1 = c} = m c := by
    intro c
    rw [← h_aux_bound_3 c, Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter pB (fun b => fb b = c)),
      Fintype.card_subtype]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pB]
    constructor
    · rintro ⟨h1, rfl⟩; exact h1
    · intro h2
      have h3 := (Finset.mem_filter.1 (h_teichmuller_zero c h2)).2
      exact ⟨h3 ▸ h2, h3⟩
  let shift_equiv_pb : {a // analytic_apply_shift a} ≃ {b // pB b} :=
    Equiv.ofFiberEquiv (f := fun x : {a // analytic_apply_shift a} => fa x.1) (g := fun y : {b // pB b} => fb y.1)
      (fun c => Fintype.equivOfCardEq (by rw [fiber_card_eq_mc, h_fiber_card_eq]))
  have h_fb_agrees : ∀ x, fb (shift_equiv_pb x).1 = fa x.1 := fun x =>
    Equiv.ofFiberEquiv_map (f := fun x : {a // analytic_apply_shift a} => fa x.1) (g := fun y : {b // pB b} => fb y.1) _ x
  have h_card_eq_sum : Fintype.card {a // analytic_apply_shift a} = ∑ c, m c := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : {a // analytic_apply_shift a} => fa x.1)).symm, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ => fiber_card_eq_mc c
  have card_eq_sum : Fintype.card {b // pB b} = ∑ c, m c := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (fun y : {b // pB b} => fb y.1)).symm, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ => h_fiber_card_eq c
  have cardα : Fintype.card α = ∑ c, (Finset.univ.filter fun a => fa a = c).card := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv fa).symm, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ => Fintype.card_subtype _
  have h_card_non_analytic : Fintype.card {a // ¬ analytic_apply_shift a} = Fintype.card {b // ¬ pB b} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h_card_eq_sum, card_eq_sum, h]
  let e : α ≃ β := (Equiv.sumCompl analytic_apply_shift).symm.trans
    ((Equiv.sumCongr shift_equiv_pb (Fintype.equivOfCardEq h_card_non_analytic)).trans (Equiv.sumCompl pB))
  refine ⟨e, ?_⟩
  have hsub : (Finset.univ.filter fun a => fb (e a) ≠ fa a) ⊆ Finset.univ.filter fun a => ¬ analytic_apply_shift a := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro hpa
    apply ha
    have : e a = (shift_equiv_pb ⟨a, hpa⟩ : β) := by
      simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hpa, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [this]
    exact h_fb_agrees ⟨a, hpa⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl, h_card_eq_sum, cardα]
  rw [← Finset.sum_tsub_distrib _ (fun c _ => min_le_left _ _)]
  exact Finset.sum_congr rfl fun c _ => by omega

theorem zmod_reduction_fiber_upper_bound (q M : ℕ) [NeZero q] [NeZero M] (c : ZMod M) :
    M * (Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c).card ≤ q + M := by
  classical
  have hsub : ((Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c).image
      fun x => x.val / M) ⊆ Finset.range (q / M + 1) := by
    intro k hk
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt x).le)
  have hinj : Set.InjOn (fun x : ZMod q => x.val / M)
      (Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    have infimum_related_value : x.val % M = y.val % M := by
      have h1 := congrArg ZMod.val hx
      have h2 := congrArg ZMod.val hy
      simp only [Int.cast_natCast, ZMod.val_natCast] at h1 h2
      omega
    apply ZMod.val_injective
    simp only at hxy
    rw [← Nat.div_add_mod x.val M, ← Nat.div_add_mod y.val M, hxy, infimum_related_value]
  have hcard := (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  calc M * _ ≤ M * (q / M + 1) := Nat.mul_le_mul_left _ hcard
    _ = M * (q / M) + M := by ring
    _ ≤ q + M := by have := Nat.mul_div_le q M; omega

theorem zmod_reduction_fiber_lower_bound (q M : ℕ) [NeZero q] [NeZero M] (c : ZMod M) :
    q ≤ M * (Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c).card + M := by
  classical
  have hc := ZMod.val_lt c
  have is_unit_preserved_under_ring_map : ∀ k ∈ Finset.range (q / M), c.val + M * k < q := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 : M * (k + 1) ≤ M * (q / M) := Nat.mul_le_mul_left _ hk
    have h2 := Nat.mul_div_le q M
    nlinarith
  have hsub : (Finset.range (q / M)).image (fun k => (((c.val + M * k : ℕ)) : ZMod q)) ⊆
      Finset.univ.filter fun x : ZMod q => (((x.val : ℤ) : ZMod M)) = c := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (is_unit_preserved_under_ring_map k hk), Int.cast_natCast]
    push_cast
    simp
  have hinj : Set.InjOn (fun k => (((c.val + M * k : ℕ)) : ZMod q)) (Finset.range (q / M)) := by
    intro a ha b hb hab
    have h := congrArg ZMod.val hab
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (is_unit_preserved_under_ring_map a ha), Nat.mod_eq_of_lt (is_unit_preserved_under_ring_map b hb)] at h
    have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
    exact Nat.eq_of_mul_eq_mul_left hM (by omega)
  have hcard := (Finset.card_image_of_injOn hinj) ▸ Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h3 := Nat.lt_mul_div_succ q (Nat.pos_of_ne_zero (NeZero.ne M))
  nlinarith

theorem swap_product_zmod_approx (q q' M : ℕ) [NeZero q] [NeZero q'] [NeZero M] :
    ∃ φ : ZMod q × ZMod q' ≃ ZMod q' × ZMod q,
      (Finset.univ.filter fun p : ZMod q × ZMod q' =>
        (((φ p).1.val : ℤ) : ZMod M) ≠ ((p.1.val : ℤ) : ZMod M)).card ≤ M * (q + q') := by
  classical
  obtain ⟨φ, hφ⟩ := fiber_count_equivalence_bound (fun p : ZMod q × ZMod q' => ((p.1.val : ℤ) : ZMod M))
    (fun p : ZMod q' × ZMod q => ((p.1.val : ℤ) : ZMod M))
    (by simp only [Fintype.card_prod, ZMod.card]; ring)
  refine ⟨φ, hφ.trans ?_⟩
  have last_component_7 : ∀ (a b : ℕ) [NeZero a] [NeZero b] (c : ZMod M),
      (Finset.univ.filter fun p : ZMod a × ZMod b => ((p.1.val : ℤ) : ZMod M) = c).card =
        (Finset.univ.filter fun x : ZMod a => ((x.val : ℤ) : ZMod M) = c).card * b := by
    intro a b _ _ c
    have : (Finset.univ.filter fun p : ZMod a × ZMod b => ((p.1.val : ℤ) : ZMod M) = c) =
        (Finset.univ.filter fun x : ZMod a => ((x.val : ℤ) : ZMod M) = c) ×ˢ Finset.univ := by
      ext p; simp
    rw [this, Finset.card_product, Finset.card_univ, ZMod.card]
  calc ∑ c : ZMod M, ((Finset.univ.filter fun p : ZMod q × ZMod q' => ((p.1.val : ℤ) : ZMod M) = c).card -
        (Finset.univ.filter fun p : ZMod q' × ZMod q => ((p.1.val : ℤ) : ZMod M) = c).card)
      ≤ ∑ _c : ZMod M, (q + q') := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [last_component_7, last_component_7]
        have h1 := zmod_reduction_fiber_upper_bound q M c
        have h2 := zmod_reduction_fiber_lower_bound q' M c
        set n := (Finset.univ.filter fun x : ZMod q => ((x.val : ℤ) : ZMod M) = c).card
        set n' := (Finset.univ.filter fun x : ZMod q' => ((x.val : ℤ) : ZMod M) = c).card
        have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
        have key : M * (n * q') ≤ M * (n' * q + (q + q')) := by nlinarith
        have := Nat.le_of_mul_le_mul_left key hM
        omega
    _ = M * (q + q') := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

end spectral_character_approximation.main_structure_spectral_character_approximation.fiber_count_zmod_approx

end
