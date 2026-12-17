module

public import Proofs.subadditive_function_bounds

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

open Algebra

variable {M : Type*} [AddCommMonoid M]

def uniform_shift_bound_section_bundle_quotient (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem uniform_shift_bound_section_bundle_quotient.Le_refl (q : M → ℝ) (a : M) : uniform_shift_bound_section_bundle_quotient q a a 0 := fun u => by simp

theorem uniform_shift_bound_section_bundle_quotient.add (h : uniform_shift_bound_section_bundle_quotient q a b c) (h' : uniform_shift_bound_section_bundle_quotient q a' b' c') : uniform_shift_bound_section_bundle_quotient q (a + a') (b + b') (c + c') := fun u => by
  have h₁ := h (a' + u)
  have h₂ := h' (b + u)
  rw [add_left_comm a', add_left_comm b'] at h₂
  rw [add_assoc, add_assoc]
  linarith

theorem uniform_shift_bound_section_bundle_quotient.le_add_left_2 (h : uniform_shift_bound_section_bundle_quotient q a b c) (z : M) : uniform_shift_bound_section_bundle_quotient q (z + a) (z + b) c := by
  simpa using (uniform_shift_bound_section_bundle_quotient.Le_refl q z).add h

theorem grothendieck_of_injective_iff : GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists (x := a) (y := b)).trans (by simp)

theorem grothendieck_group_surjective_difference (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨⟨a, b⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj ξ
  exact ⟨a, b, h⟩

theorem entropy_bound_with_cancellation (h_subadditive : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ} (hw : ∀ u, q u + r ≤ q (w + u))
    (h : uniform_shift_bound_section_bundle_quotient q (a + w) w c) : q a ≤ c := by
  have iter : ∀ n : ℕ, q (w + n • a) ≤ q w + n * c := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h (n • a)
      rw [succ_nsmul', ← add_assoc, add_comm w a]
      push_cast
      linarith
  have pow : ∀ k : ℕ, 2 ^ k * q a ≤ q (2 ^ k • a) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h_subadditive (2 ^ k • a)
      rw [pow_succ' 2 k, pow_succ' 2 k, mul_smul, two_smul]
      linarith
  by_contra hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hk
  have h₁ := iter (2 ^ k)
  push_cast at h₁
  linarith [pow k, hw (2 ^ k • a)]

theorem grothendieck_extension_main (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_subadditive : ∀ a, 2 * q a ≤ q (a + a))
    (ideal_restriction_norm_bound : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, subadditive_section_bundle_quotient_2 p ∧
      (∀ a b c, uniform_shift_bound_section_bundle_quotient q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  let S : GrothendieckAddGroup M → Set ℝ := fun ξ =>
    {c | ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ uniform_shift_bound_section_bundle_quotient q a b c}
  have kernel_nonzero_3 : ∀ ξ, (S ξ).Nonempty := fun ξ => by
    obtain ⟨a, b, h⟩ := grothendieck_group_surjective_difference ξ
    obtain ⟨r, hr⟩ := ideal_restriction_norm_bound b
    exact ⟨q a - r, a, b, h, fun u => by linarith [hsub a u, hr u]⟩
  have bound_add_diophantine_approximation_bounds_7 : ∀ ξ η, ∀ c ∈ S ξ, ∀ c' ∈ S η, c + c' ∈ S (ξ + η) := by
    rintro ξ η c ⟨a, b, h, hr⟩ c' ⟨a', b', h', hr'⟩
    exact ⟨a + a', b + b', by rw [map_add, map_add, ← h, ← h', add_add_add_comm], hr.add hr'⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ c ∈ S 0, 0 ≤ c := by
    rintro c ⟨a, b, h, hr⟩
    obtain ⟨z, hz⟩ := grothendieck_of_injective_iff.1 ((zero_add _).symm.trans h)
    have := hr.le_add_left_2 z 0
    rw [hz] at this
    linarith
  have hb : ∀ ξ, BddBelow (S ξ) := fun ξ => by
    obtain ⟨c', hc'⟩ := kernel_nonzero_3 (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := bound_add_diophantine_approximation_bounds_7 _ _ c hc c' hc'
    rw [add_neg_cancel] at this
    linarith [house_zero_eq_zero_house_function_and_theta_polynomials _ this]
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_, fun a b c h => ?_, fun a => ?_⟩
  · have h : ∀ c ∈ S ξ, sInf (S (ξ + η)) - c ≤ sInf (S η) := fun c hc =>
      le_csInf (kernel_nonzero_3 _) fun c' hc' => by linarith [csInf_le (hb _) (bound_add_diophantine_approximation_bounds_7 _ _ c hc c' hc')]
    have : sInf (S (ξ + η)) - sInf (S η) ≤ sInf (S ξ) := le_csInf (kernel_nonzero_3 _) fun c hc => by linarith [h c hc]
    linarith
  · exact csInf_le (hb _) ⟨a, b, sub_add_cancel _ _, h⟩
  · refine le_csInf (kernel_nonzero_3 _) ?_
    rintro c ⟨a', b, h, hr⟩
    rw [← map_add] at h
    obtain ⟨z, hz⟩ := grothendieck_of_injective_iff.1 h
    obtain ⟨r, hw⟩ := ideal_restriction_norm_bound (z + b)
    refine entropy_bound_with_cancellation h_subadditive hw ?_
    rw [add_left_comm, hz]
    exact hr.le_add_left_2 z

def stab_u (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section stab_u
variable {X : AddSubmonoid (M × ℝ)} (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem infimum_extension_le_each_term (a : M) {x : M × ℝ} (hx : x ∈ X) : stab_u X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem uniform_shift_bound_section_bundle_quotient.stab_u (h : uniform_shift_bound_section_bundle_quotient q a b c) : uniform_shift_bound_section_bundle_quotient (stab_u X q) a b c := fun u => by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun x => ?_
  have h₁ := infimum_extension_le_each_term hb (a + u) x.2
  have h₂ := h (u + x.1.1)
  rw [← add_assoc, ← add_assoc] at h₂
  linarith

theorem infimum_extension_subadditive (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    stab_u X q (a + b) ≤ stab_u X q a + stab_u X q b := by
  refine le_ciInf_add_ciInf fun x y => (infimum_extension_le_each_term hb _ (X.add_mem x.2 y.2)).trans ?_
  have := hsub (a + x.1.1) (b + y.1.1)
  rw [Prod.fst_add, Prod.snd_add, add_add_add_comm]
  linarith

theorem infimum_extension_doubling_bound (hsub : ∀ a b, q (a + b) ≤ q a + q b) (h_subadditive : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * stab_u X q a ≤ stab_u X q (a + a) := by
  refine le_ciInf fun x => ?_
  have h₁ := infimum_extension_le_each_term hb a x.2
  have h₂ := h_subadditive (a + x.1.1)
  have h₃ := hsub (a + a + x.1.1) x.1.1
  rw [add_add_add_comm, ← add_assoc] at h₂
  linarith [hX _ x.2]

theorem infimum_extension_lower_bound {x : M × ℝ} (hx : x ∈ X) (u : M) : stab_u X q u + x.2 ≤ stab_u X q (x.1 + u) := by
  refine le_ciInf fun y => ?_
  have := infimum_extension_le_each_term hb u (X.add_mem hx y.2)
  rw [Prod.fst_add, Prod.snd_add, ← add_assoc, add_comm u] at this
  linarith

end stab_u

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient
