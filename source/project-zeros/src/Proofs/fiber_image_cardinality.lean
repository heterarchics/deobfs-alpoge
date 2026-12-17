module

public import Mathlib

@[expose] public section

open Finset
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.uniform_fiber_cardinality_2

variable {X X' Z Z' G : Type*} [DecidableEq Z] [DecidableEq Z']

private theorem image_card_le_of_fiber_refinement {s : Finset X} {f : X → Z} {f' : X → Z'}
    (h : ∀ a ∈ s, ∀ b ∈ s, f' a = f' b → f a = f b) : #(s.image f) ≤ #(s.image f') :=
  calc #(s.image f) = #((s.image fun a => (f a, f' a)).image Prod.fst) := by rw [image_image]; rfl
    _ ≤ #(s.image fun a => (f a, f' a)) := card_image_le
    _ = #((s.image fun a => (f a, f' a)).image Prod.snd) := by
      refine (card_image_of_injOn ?_).symm
      simp only [Set.InjOn, coe_image, Set.mem_image, mem_coe, forall_exists_index, and_imp]
      rintro _ a ha rfl _ b hb rfl (e : f' a = f' b)
      rw [h a ha b hb e, e]
    _ = #(s.image f') := by rw [image_image]; rfl

theorem image_card_eq_of_equivalence {s : Finset X} {f : X → Z} {f' : X → Z'}
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b) :
    #(s.image f) = #(s.image f') :=
  (image_card_le_of_fiber_refinement fun a ha b hb => (h a ha b hb).2).antisymm
    (image_card_le_of_fiber_refinement fun a ha b hb => (h a ha b hb).1)

variable [Fintype X] [Group G] [MulAction G X]

def equivariance_preserving (G : Type*) [Group G] [MulAction G X] (L : X → Z) : Prop :=
  ∀ (g : G) ω ω', L (g • ω) = L (g • ω') ↔ L ω = L ω'

def lead_from_matrix (L L' : X → Z) (z : Z) : Finset Z := image L {ω | L' ω = z}

theorem fiber_card_group_invariant {L L' : X → Z} (hL : equivariance_preserving G L) (hL' : equivariance_preserving G L') (g : G)
    (ω : X) : #(lead_from_matrix L L' (L' (g • ω))) = #(lead_from_matrix L L' (L' ω)) := by
  classical
  have : ({η | L' η = L' (g • ω)} : Finset X) = image (g • ·) {η | L' η = L' ω} := by
    ext η
    simp only [mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun e => ⟨g⁻¹ • η, ?_, smul_inv_smul g η⟩, ?_⟩
    · rwa [← hL' g, smul_inv_smul]
    · rintro ⟨η, e, rfl⟩
      exact (hL' g η ω).2 e
  unfold lead_from_matrix
  rw [this, image_image]
  exact image_card_eq_of_equivalence fun a _ b _ => hL g a b

omit [Group G] [MulAction G X] in
theorem image_card_sum_fiber_decomposition {L L' : X → Z} (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    #(univ.image L) = ∑ z ∈ univ.image L', #(lead_from_matrix L L' z) := by
  rw [← card_biUnion]
  · congr 1
    ext x
    simp only [lead_from_matrix, mem_image, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, e⟩ => ⟨_, ⟨a, rfl⟩, a, rfl, e⟩, fun ⟨_, _, b, _, e⟩ => ⟨b, e⟩⟩
  · intro z _ z' _ hz
    simp only [lead_from_matrix, disjoint_left, mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    exact hz (ha ▸ hb ▸ h _ _ e.symm)

omit [DecidableEq Z] in
theorem exists_injection_to_finite_nat (s : Finset Z) : ∃ φ : Z → ℕ, Set.InjOn φ s ∧ ∀ z ∈ s, φ z < #s := by
  classical
  refine ⟨fun z => if h : z ∈ s then (s.equivFin ⟨z, h⟩ : ℕ) else 0, fun a ha b hb e => ?_,
    fun z hz => by simp [hz]⟩
  simp only [mem_coe.1 ha, mem_coe.1 hb, dite_true] at e
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext e))

variable [MulAction.IsPretransitive G X] [Nonempty X]

theorem image_card_factorization {L L' : X → Z} (hL : equivariance_preserving G L) (hL' : equivariance_preserving G L')
    (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    ∃ (n : ℕ) (f : X → Fin n), #(univ.image L) = n * #(univ.image L') ∧
      ∀ ω ω', L ω = L ω' ↔ L' ω = L' ω' ∧ f ω = f ω' := by
  obtain ⟨omega_singleton⟩ := ‹Nonempty X›
  choose φ hφ h_cone_near_bound using fun z => exists_injection_to_finite_nat (lead_from_matrix L L' z)
  have hn ω : #(lead_from_matrix L L' (L' ω)) = #(lead_from_matrix L L' (L' omega_singleton)) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G omega_singleton ω
    exact fiber_card_group_invariant hL hL' g omega_singleton
  have mem ω ω' (e : L' ω = L' ω') : L ω ∈ lead_from_matrix L L' (L' ω') :=
    mem_image_of_mem L (by simpa using e)
  refine ⟨_, fun ω => ⟨φ (L' ω) (L ω), (h_cone_near_bound _ _ (mem ω ω rfl)).trans_eq (hn ω)⟩,
    (image_card_sum_fiber_decomposition h).trans ((sum_const_nat fun z hz => ?_).trans (mul_comm _ _)),
    fun ω ω' => ?_⟩
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
    exact hn ω
  simp only [Fin.mk.injEq]
  refine ⟨fun e => ⟨h _ _ e, by rw [e, h _ _ e]⟩, fun ⟨e', e⟩ => ?_⟩
  rw [e'] at e
  exact hφ _ (mem ω ω' e') (mem ω' ω' rfl) e

theorem exists_extension_mod_p_pow {q : ℕ} (L : Fin (q + 1) → X → Z) (hL : ∀ m, equivariance_preserving G (L m))
    (h : ∀ (i : Fin q) ω ω', L i.castSucc ω = L i.castSucc ω' → L i.succ ω = L i.succ ω')
    (h0 : Function.Injective (L 0)) (hq : ∀ ω ω', L (Fin.last q) ω = L (Fin.last q) ω') :
    ∃ (n : Fin q → ℕ) (e : X ≃ ∀ i, Fin (n i)),
      (∀ i, #(univ.image (L i.castSucc)) = n i * #(univ.image (L i.succ))) ∧
      ∀ m ω ω', L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  choose n f hcard hiff using fun i : Fin q => image_card_factorization (hL i.castSucc) (hL i.succ) (h i)
  have key {i j : Fin q} : i.castSucc ≤ j.castSucc ↔ j = i ∨ i.succ ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have almost_every m ω ω' : L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → f i ω = f i ω' := by
    induction m using Fin.reverseInduction generalizing ω ω' with
    | last => exact iff_of_true (hq ω ω') fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))
    | cast i ih =>
      simp [hiff, ih, key, or_imp, forall_and, and_comm]
  have hc m : #(univ.image (L m)) = ∏ i ∈ univ.filter (fun i : Fin q => m ≤ i.castSucc), n i := by
    induction m using Fin.reverseInduction with
    | last =>
      obtain ⟨omega_singleton⟩ := ‹Nonempty X›
      rw [filter_false_of_mem fun i _ => (Fin.castSucc_lt_last i).not_ge, prod_empty, card_eq_one]
      exact ⟨_, eq_singleton_iff_unique_mem.2
        ⟨mem_image_of_mem _ (mem_univ omega_singleton), by simpa using (hq · omega_singleton)⟩⟩
    | cast i ih =>
      rw [hcard, ih, show univ.filter (fun j : Fin q => i.castSucc ≤ j.castSucc) =
        insert i (univ.filter fun j => i.succ ≤ j.castSucc) by ext j; simp [key],
        prod_insert (by simp [Fin.le_def])]
  have inj : Function.Injective fun ω (i : Fin q) => f i ω := fun ω ω' e =>
    h0 ((almost_every 0 ω ω').2 fun i _ => congrFun e i)
  have bij := (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by
    rw [← card_univ, ← card_image_of_injective univ h0, hc 0,
      filter_true_of_mem fun i _ => Fin.zero_le _, Fintype.card_pi]
    simp⟩
  exact ⟨n, Equiv.ofBijective _ bij, hcard, almost_every⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.uniform_fiber_cardinality_2
