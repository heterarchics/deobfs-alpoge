module

public import Proofs.subadditive_function_bounds

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

open Algebra

variable {M : Type*} [AddCommMonoid M]

def uniform_shift_bound_section_bundle_quotient (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem uniform_shift_bound_section_bundle_quotient.norm_self_le (q : M → ℝ) (a : M) : uniform_shift_bound_section_bundle_quotient q a a 0 := fun u => by rw [add_zero]

theorem uniform_shift_bound_section_bundle_quotient.add (h : uniform_shift_bound_section_bundle_quotient q a b c) (h' : uniform_shift_bound_section_bundle_quotient q a' b' c') :
    uniform_shift_bound_section_bundle_quotient q (a + a') (b + b') (c + c') := fun u => by
  have := h (a' + u)
  have := h' (b + u)
  abel_nf at *
  linarith

theorem uniform_shift_bound_section_bundle_quotient.le_add_left_2 (h : uniform_shift_bound_section_bundle_quotient q a b c) (z : M) : uniform_shift_bound_section_bundle_quotient q (z + a) (z + b) c := fun u => by
  have := h (z + u)
  abel_nf at *
  linarith

theorem grothendieck_of_eq_iff_exists_z :
    GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨z, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨⟨z, trivial⟩, h⟩⟩

theorem grothendieck_group_surj_of (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨x, hx⟩ := (AddLocalization.addMonoidOf ⊤).surj ξ
  exact ⟨x.1, x.2, hx⟩

theorem q_bound_via_relation (h_subadditive : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ}
    (hw : ∀ u, q u + r ≤ q (w + u)) (h : uniform_shift_bound_section_bundle_quotient q (a + w) w c) : q a ≤ c := by
  have hn (n : ℕ) : q (w + n • a) ≤ q w + n * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', add_left_comm, ← add_assoc]
      push_cast
      linarith [h (n • a)]
  have hk (k : ℕ) : 2 ^ k * q a ≤ q (2 ^ k • a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_two, mul_two, add_nsmul]
      linarith [h_subadditive (2 ^ k • a)]
  by_contra! hlt
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk'
  have := hn (2 ^ k)
  push_cast at this
  linarith [hw (2 ^ k • a), hk k]

theorem grothendieck_extension_exists (hsub : ∀ a b, q (a + b) ≤ q a + q b)
    (h_subadditive : ∀ a, 2 * q a ≤ q (a + a)) (ideal_restriction_norm_bound : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, subadditive_section_bundle_quotient_2 p ∧
      (∀ a b c, uniform_shift_bound_section_bundle_quotient q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  obtain ⟨S, hS⟩ : ∃ S : GrothendieckAddGroup M → Set ℝ, ∀ ξ c, c ∈ S ξ ↔
      ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ uniform_shift_bound_section_bundle_quotient q a b c :=
    ⟨fun ξ c => ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ uniform_shift_bound_section_bundle_quotient q a b c,
      fun _ _ => Iff.rfl⟩
  have kernel_nonzero_2 (ξ) : (S ξ).Nonempty := by
    obtain ⟨a, b, hab⟩ := grothendieck_group_surj_of ξ
    obtain ⟨r, hr⟩ := ideal_restriction_norm_bound b
    exact ⟨q a - r, (hS _ _).2 ⟨a, b, hab, fun u => by linarith [hsub a u, hr u]⟩⟩
  have bound_add_diophantine_approximation_bounds_7 {ξ η c c'} (hc : c ∈ S ξ) (hc' : c' ∈ S η) : c + c' ∈ S (ξ + η) := by
    obtain ⟨a, b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨a', b', hab', h'⟩ := (hS _ _).1 hc'
    exact (hS _ _).2 ⟨_, _, by rw [map_add, map_add, ← hab, ← hab']; abel, h.add h'⟩
  have hbdd (ξ) : BddBelow (S ξ) := by
    obtain ⟨c', hc'⟩ := kernel_nonzero_2 (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := bound_add_diophantine_approximation_bounds_7 hc hc'
    rw [add_neg_cancel, hS] at this
    obtain ⟨a, b, hab, h⟩ := this
    rw [zero_add, eq_comm, grothendieck_of_eq_iff_exists_z] at hab
    obtain ⟨z, hz⟩ := hab
    have := h.le_add_left_2 z 0
    rw [hz] at this
    linarith
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_,
    fun a b c h => csInf_le (hbdd _) ((hS _ _).2 ⟨a, b, sub_add_cancel _ _, h⟩),
    fun a => le_csInf (kernel_nonzero_2 _) fun c hc => ?_⟩
  · exact sub_le_iff_le_add.1 (le_csInf (kernel_nonzero_2 ξ) fun c hc => sub_le_comm.1
      (le_csInf (kernel_nonzero_2 η) fun c' hc' => sub_le_iff_le_add'.2 (csInf_le (hbdd _) (bound_add_diophantine_approximation_bounds_7 hc hc'))))
  · obtain ⟨a', b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨z, hz⟩ := grothendieck_of_eq_iff_exists_z.1 ((map_add _ _ _).trans hab)
    obtain ⟨r, hr⟩ := ideal_restriction_norm_bound (z + b)
    refine q_bound_via_relation h_subadditive hr fun u => ?_
    have := h.le_add_left_2 z u
    rw [← hz] at this
    abel_nf at this ⊢
    linarith

def stab_u_alpha (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section stab_u_alpha
variable {X : AddSubmonoid (M × ℝ)}
  (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem infimum_extension_le_each_term (a : M) {x : M × ℝ} (hx : x ∈ X) : stab_u_alpha X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem uniform_shift_bound_section_bundle_quotient.stab_u_alpha (h : uniform_shift_bound_section_bundle_quotient q a b c) : uniform_shift_bound_section_bundle_quotient (stab_u_alpha X q) a b c := fun u =>
  sub_le_iff_le_add.1 (le_ciInf fun x => by
    have := h (u + x.1.1)
    simp only [← add_assoc] at this
    linarith [infimum_extension_le_each_term hb (a + u) x.2])

theorem subadditive_section_bundle_quotient_3 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    stab_u_alpha X q (a + b) ≤ stab_u_alpha X q a + stab_u_alpha X q b :=
  sub_le_iff_le_add.1 (le_ciInf fun x => sub_le_comm.1 (le_ciInf fun y => by
    have h1 := infimum_extension_le_each_term hb (a + b) (add_mem x.2 y.2)
    have := hsub (a + x.1.1) (b + y.1.1)
    rw [add_add_add_comm] at this
    simp only [Prod.fst_add, Prod.snd_add] at h1
    linarith))

theorem doubling (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_subadditive : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * stab_u_alpha X q a ≤ stab_u_alpha X q (a + a) :=
  le_ciInf fun x => by
    have := h_subadditive (a + x.1.1)
    rw [add_add_add_comm, ← add_assoc] at this
    linarith [hsub (a + a + x.1.1) x.1.1, hX _ x.2, infimum_extension_le_each_term hb a x.2]

theorem lower_bound_section_bundle_quotient {x : M × ℝ} (hx : x ∈ X) (u : M) : stab_u_alpha X q u + x.2 ≤ stab_u_alpha X q (x.1 + u) :=
  le_ciInf fun y => by
    have := infimum_extension_le_each_term hb u (add_mem hx y.2)
    simp only [Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    rw [add_comm u] at this
    linarith

end stab_u_alpha

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient
