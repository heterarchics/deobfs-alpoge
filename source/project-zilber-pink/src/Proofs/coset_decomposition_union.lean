import Proofs.connectedness_defect

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.separating_model_data
open Set Pointwise
variable {G A ι : Type} [Group G] {Λ Γ H : Subgroup G} {T T' : Finset G} {j j' δ m : ℕ}

theorem finite_coset_representatives_connected_decomposition_group_action (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) : ∃ (Q : Type) (_ : Fintype Q) (o : Q → G), Fintype.card Q ≤ T.card ∧
    (Γ.subgroupOf Λ).index = Fintype.card Q ∧ (∀ q, o q ∈ Λ) ∧ (∀ μ ∈ Λ, ∃ q, (o q)⁻¹ * μ ∈ Γ) ∧ ∀ q q', (o q)⁻¹ * o q' ∈ Γ → q = q' := by
  have k : ∀ q q' : Λ ⧸ Γ.subgroupOf Λ, (q.out.1)⁻¹ * q'.out.1 ∈ Γ → q = q' := fun q q' e =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (by exact e)).trans (QuotientGroup.out_eq' q'))
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => k q q' (by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rwa [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)
  let _ := Fintype.ofInjective _ i
  exact ⟨_, inferInstance, fun q : Λ ⧸ Γ.subgroupOf Λ => q.out.1, (Fintype.card_le_of_injective _ i).trans_eq (Fintype.card_coe T),
    Nat.card_eq_fintype_card, fun q => q.out.2, fun μ u => ⟨QuotientGroup.mk ⟨μ, u⟩, (QuotientGroup.eq.1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨μ, u⟩ : Λ ⧸ Γ.subgroupOf Λ)) :)⟩, k⟩
theorem prod_card_bound (a : Γ ≤ H) (b : Λ ≤ H) (n : ∀ γ ∈ H, ∀ β ∈ Λ, γ * β * γ⁻¹ ∈ Λ) :
    ∃ P, Γ ≤ P ∧ Λ ≤ P ∧ P ≤ H ∧ ∀ μ ∈ P, ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ :=
  ⟨⟨⟨⟨{μ | ∃ β ∈ Λ, ∃ γ ∈ Γ, μ = β * γ}, by
      rintro _ _ ⟨β, u, γ, v, rfl⟩ ⟨β', u', γ', v', rfl⟩
      exact ⟨_, mul_mem u (n γ (a v) β' u'), _, mul_mem v v', by group⟩⟩, 1, one_mem _, 1, one_mem _, (one_mul 1).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact ⟨_, n _ (a (inv_mem v)) _ (inv_mem u), _, inv_mem v, by group⟩⟩,
    fun γ v => ⟨1, one_mem _, γ, v, (one_mul γ).symm⟩, fun β u => ⟨β, u, 1, one_mem _, (mul_one β).symm⟩, by
      rintro _ ⟨β, u, γ, v, rfl⟩
      exact mul_mem (b u) (a v), fun _ => id⟩
def mwise_intersection_union [Fintype ι] (f : ι → Set A) (m : ℕ) : Set A := ⋃ B ∈ (Finset.univ : Finset ι).powersetCard m, ⋂₀ (f '' (B : Set ι))
theorem mwise_intersection_union_membership [Fintype ι] {f : ι → Set A} {x : A} : x ∈ mwise_intersection_union f m ↔ ∃ B : Finset ι, B.card = m ∧ ∀ i ∈ B, x ∈ f i := by simp [mwise_intersection_union]
theorem mwise_intersection_union_relation_transfer [Fintype ι] {f : ι → Set A} {x x' : A} (R : ι → ι → Prop) (a : ∀ i, x ∈ f i → ∃ i', R i i' ∧ x' ∈ f i')
    (b : ∀ i₁ i₂ i', R i₁ i' → R i₂ i' → i₁ = i₂) (h : x ∈ mwise_intersection_union f m) : x' ∈ mwise_intersection_union f m := by
  classical
  obtain ⟨B, rfl, k⟩ := mwise_intersection_union_membership.1 h
  choose! φ p q using a
  exact mwise_intersection_union_membership.2 ⟨B.image φ, Finset.card_image_of_injOn fun i u i' v e => b _ _ _ (p i (k i u)) (e ▸ p i' (k i' v)),
    Finset.forall_mem_image.2 fun i u => q i (k i u)⟩
variable [MulAction G A] {C C' C₁ S S' S₁ : Set A → Prop} {K K' K₁ : ℕ → Set A → Prop} {V W Y Z y : Set A}
theorem galois_span_le (l : Γ ≤ Λ) : galois_span Γ W ⊆ galois_span Λ W := fun _ ⟨γ, a, b⟩ => ⟨γ, l a, b⟩
namespace equivariance_data
variable (q : equivariance_data Λ T j C C' S S' K K')
include q
theorem finite_union_closure_property (s : Finset ι) {f : ι → Set A} (h : ∀ i ∈ s, C (f i)) :
    C (⋃ i ∈ s, f i) ∧ ∀ W, nat_le_mul_class C W → W ⊆ ⋃ i ∈ s, f i → ∃ i ∈ s, W ⊆ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using q.emp, fun W w l => absurd (by simpa using l) w.2.1.ne_empty⟩
  | insert a s _ i =>
    obtain ⟨c, k⟩ := i fun i m => h i (Finset.mem_insert_of_mem m)
    have m := Finset.mem_insert_self a s
    rw [Finset.set_biUnion_insert]
    exact ⟨q.un _ _ (h a m) c, fun W w l => (w.2.2 _ _ (h a m) c l).elim (fun l => ⟨a, m, l⟩) fun l =>
      (k W w l).imp fun _ u => ⟨Finset.mem_insert_of_mem u.1, u.2⟩⟩
theorem is_exp_matrices_commute (w : nat_le_mul_class C y) (c : nat_le_mul_class C' Y) (l : y ⊆ Y) : ∃ u, nat_le_mul_class C u ∧ y ⊆ u ∧ galois_span Λ u = Y := by
  obtain ⟨u, a, rfl⟩ := q.swap_sum_components c
  obtain ⟨t, m, g⟩ := q.ite_choice w a.1 l
  exact ⟨_, q.C_compact_preserved_under_action (q.t t m) a, g, orbit_invariant (q.t t m)⟩
theorem transpose_2 (w : nat_le_mul_class C y) (c : nat_le_mul_class C Y) (e : galois_span Λ y = galois_span Λ Y) : ∃ t ∈ T, y = t • Y := (q.ite_choice w c.1 (subset_group_action_span.trans_eq e)).imp fun t k =>
  ⟨k.1, k.2.antisymm (q.inj (q.C_compact_preserved_under_action (q.t t k.1) c) w.1 k.2 ((orbit_invariant (q.t t k.1)).trans e.symm).subset)⟩
theorem lift (v : C' V) (o : growth_bound_structure C' S' V W) : ∃ y, growth_bound_structure C S V y ∧ galois_span Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.swap_sum_components o.1
  exact ⟨y, ⟨a, subset_group_action_span.trans o.2.1, fun W' b c d => q.codim_relative_least_subspace a ▸ q.codim_relative_least_subspace b ▸ o.2.2 _ (q.sbo b) (q.lower_tail_sup b a.1 c) ((orbit_monotone_connected_decomposition_group_action d).trans (q.inv v))⟩, rfl⟩
theorem orbit_is_least_element (w : nat_le_mul_class C y) (l : IsLeast {Y | S Y ∧ y ⊆ Y} Z) : IsLeast {Y | S' Y ∧ galois_span Λ y ⊆ Y} (galois_span Λ Z) :=
  ⟨⟨(q.sp _).2 ⟨_, l.1.1, rfl⟩, orbit_monotone_connected_decomposition_group_action l.1.2⟩, fun Y ⟨a, b⟩ => by
    obtain ⟨Y₀, c, rfl⟩ := (q.sp _).1 a
    obtain ⟨t, h, g⟩ := q.ite_choice w (q.property_B_monotone_in_R c).1 (subset_group_action_span.trans b)
    exact (orbit_monotone_connected_decomposition_group_action (l.2 ⟨(q.property_B_monotone_in_R c).2 t (q.t t h), g⟩)).trans_eq (orbit_invariant (q.t t h))⟩
theorem finite_intersection_property {f : ι → Set A} (k : ∀ i, K δ (f i)) {B : Finset ι} (n : 0 < B.card) : K δ (⋂₀ (f '' (B : Set ι))) :=
  q.inverse_mul_self_eq_one_conjugate_transpose_eigenvalue ((Finset.card_pos.1 n).to_set.image _) (by rintro _ ⟨i, -, rfl⟩; exact k i)
theorem opt [Fintype ι] {f : ι → Set A} (k : ∀ i, K δ (f i)) (i₀ : ι) (o : growth_bound_structure C S (f i₀) y) (v : ∀ m, galois_span Λ (mwise_intersection_union f m) ⊆ mwise_intersection_union f m) :
    ∃ m, 0 < m ∧ m ≤ Fintype.card ι ∧ growth_bound_structure C' S' (mwise_intersection_union f m) (galois_span Λ y) := by
  classical
  obtain ⟨B₀, b₀⟩ : ∃ B₀ : Finset ι, ∀ i, i ∈ B₀ ↔ y ⊆ f i := ⟨Finset.univ.filter (y ⊆ f ·), by simp⟩
  have n := Finset.card_pos.2 ⟨i₀, (b₀ _).2 o.2.1⟩
  refine ⟨B₀.card, n, B₀.card_le_univ, q.sbo o.1, (orbit_monotone_connected_decomposition_group_action fun x h => mwise_intersection_union_membership.2 ⟨B₀, rfl, fun i m => (b₀ i).1 m h⟩).trans (v _),
    fun Y c d e => ?_⟩
  obtain ⟨u, u1, g, rfl⟩ := q.is_exp_matrices_commute o.1 c (subset_group_action_span.trans d.1)
  obtain ⟨B, b, l⟩ := (q.finite_union_closure_property _ fun B b => q.c.derivation_vanishes_on_k0 (q.finite_intersection_property k (n.trans_eq (Finset.mem_powersetCard.1 b).2.symm))).2 _ u1 (subset_group_action_span.trans e)
  obtain rfl : B = B₀ := Finset.eq_of_subset_of_card_le (fun i h => (b₀ i).2 (g.trans (l.trans (sInter_subset_of_mem ⟨i, h, rfl⟩))))
    (Finset.mem_powersetCard.1 b).2.ge
  rw [q.codim_relative_least_subspace o.1, q.codim_relative_least_subspace u1]
  exact o.2.2 _ u1 ⟨g, fun z => d.2 (orbit_monotone_connected_decomposition_group_action z)⟩ (l.trans (sInter_subset_of_mem ⟨i₀, (b₀ _).2 o.2.1, rfl⟩))
theorem comp (p : equivariance_data Γ T' j' C C₁ S S₁ K K₁) (w : nat_le_mul_class C y) (le : Γ ≤ Λ) (z : ∀ Y, C₁ Y → Y ⊆ Z → galois_span Λ Y ⊆ Z)
    (h : Maximal (fun Y => nat_le_mul_class C' Y ∧ Y ⊆ Z) (galois_span Λ y)) : Maximal (fun Y => nat_le_mul_class C₁ Y ∧ Y ⊆ Z) (galois_span Γ y) :=
  ⟨⟨p.sbo w, (galois_span_le le).trans h.1.2⟩, fun Y c d => by
    obtain ⟨u, u1, g, rfl⟩ := p.is_exp_matrices_commute w c.1 (subset_group_action_span.trans d)
    exact orbit_monotone_connected_decomposition_group_action (q.inj u1 w.1 g (h.2 ⟨q.sbo u1, (orbit_monotone_connected_decomposition_group_action subset_group_action_span).trans (z _ c.1.1 c.2)⟩ (orbit_monotone_connected_decomposition_group_action g)))⟩
theorem finsupp_of_tuple {𝒪 : Set (Set A)} {U : ℕ → Set A} {c ω : ℕ}
    (a : ∀ W ∈ 𝒪, ∃ y, nat_le_mul_class C y ∧ galois_span Γ y = W ∧ ∃ m ∈ Finset.Icc 1 c, growth_bound_structure C' S' (U m) (galois_span Λ y))
    (h : ∀ m ∈ Finset.Icc 1 c, {W | growth_bound_structure C' S' (U m) W}.Finite ∧ {W | growth_bound_structure C' S' (U m) W}.ncard ≤ ω) :
    𝒪.Finite ∧ 𝒪.ncard ≤ c * (T.card * ω) := by
  classical
  choose! f f1 f2 using fun W => q.swap_sum_components (W := W)
  choose! s hs using fun m l => (h m l).1.exists_finset_coe
  have l : 𝒪 ⊆ (Finset.Icc 1 c).biUnion fun m => T.image₂ (fun t W => galois_span Γ (t • f W)) (s m) := fun W o => by
    obtain ⟨y, w, rfl, m, b, e⟩ := a W o
    obtain ⟨t, u, g⟩ := q.transpose_2 w (f1 _ e.1) (f2 _ e.1).symm
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨m, b, Finset.mem_image₂.2 ⟨t, u, _, (hs m b).ge e, congrArg _ g.symm⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans
    ((Finset.card_biUnion_le_card_mul _ _ (T.card * ω) fun m b => (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans_eq
      (by simp))⟩
  rw [← ncard_coe_finset, hs m b]
  exact (h m b).2
end equivariance_data
end fast_growing_bounds_algebraic.B.separating_model_data
