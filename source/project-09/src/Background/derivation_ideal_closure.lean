import Mathlib
import Background.differential_ideal_closure

namespace ideal_sheaf_smooth_resolution

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def derivations_stabilizing_ideal (P : Ideal S) : Submodule S (Derivation k S S) where
  carrier := {D : Derivation k S S | ∀ x ∈ P, D x ∈ P}
  add_mem' := by
    intro D D' hD hD' x hx
    have h := P.add_mem (hD x hx) (hD' x hx)
    simpa using h
  zero_mem' := by
    intro x _
    simp
  smul_mem' := by
    intro a D hD x hx
    have h := Ideal.mul_mem_left P a (hD x hx)
    simpa [smul_eq_mul] using h

theorem derivations_stabilizing_ideal_iff (P : Ideal S) (D : Derivation k S S) :
    D ∈ derivations_stabilizing_ideal k P ↔ ∀ x ∈ P, D x ∈ P := Iff.rfl

theorem smul_deriv_stabilizes_ideal (P : Ideal S) {p : S} (hp : p ∈ P)
    (D : Derivation k S S) : p • D ∈ derivations_stabilizing_ideal k P := by
  rw [derivations_stabilizing_ideal_iff]
  intro x _
  have h := Ideal.mul_mem_right (D x) P hp
  simpa [smul_eq_mul] using h

theorem deriv_stabilizes_principal_iff (x : S) (D : Derivation k S S) :
    D ∈ derivations_stabilizing_ideal k (Ideal.span ({x} : Set S)) ↔
      D x ∈ Ideal.span ({x} : Set S) := by
  rw [derivations_stabilizing_ideal_iff]
  constructor
  · intro hD
    exact hD x (Ideal.subset_span (Set.mem_singleton x))
  · intro hD y hy
    refine derivation_span_membership_ideal_sheaf_smooth_resolution D le_rfl ?_ hy
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hD

theorem deriv_stabilizes_top_is_top :
    derivations_stabilizing_ideal k (⊤ : Ideal S) = (⊤ : Submodule S (Derivation k S S)) := by
  refine eq_top_iff.mpr ?_
  intro D _
  rw [derivations_stabilizing_ideal_iff]
  intro x _
  exact Submodule.mem_top

def deriv_closure_of_ideal (P J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D ∈ derivations_stabilizing_ideal k P, ∃ y ∈ J, D y = x}

private theorem deriv_closure_of_ideal_unfold (P J : Ideal S) :
    deriv_closure_of_ideal k P J =
      J ⊔ Ideal.span {x : S | ∃ D ∈ derivations_stabilizing_ideal k P, ∃ y ∈ J, D y = x} := rfl

theorem deriv_closure_contains_J (P J : Ideal S) : J ≤ deriv_closure_of_ideal k P J := by
  rw [deriv_closure_of_ideal_unfold]
  exact le_sup_left

theorem deriv_image_in_closure (P J : Ideal S) (D : Derivation k S S)
    (hD : D ∈ derivations_stabilizing_ideal k P) {x : S} (hx : x ∈ J) :
    D x ∈ deriv_closure_of_ideal k P J := by
  rw [deriv_closure_of_ideal_unfold]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, hD, x, hx, rfl⟩)

theorem colon_mem_iff (P J K : Ideal S) :
    deriv_closure_of_ideal k P J ≤ K ↔
      J ≤ K ∧ ∀ D ∈ derivations_stabilizing_ideal k P, ∀ x ∈ J, D x ∈ K := by
  rw [deriv_closure_of_ideal_unfold, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D hD x hx => h2 ⟨D, hD, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, hD, y, hy, rfl⟩
    exact h2 D hD y hy

theorem colon_monotone (P : Ideal S) : Monotone (deriv_closure_of_ideal k P : Ideal S → Ideal S) := by
  intro I J h
  rw [colon_mem_iff]
  refine ⟨h.trans (deriv_closure_contains_J k P J), fun D hD x hx => ?_⟩
  exact deriv_image_in_closure k P J D hD (h hx)

theorem colon_mono_ideal_sheaf_smooth_resolution (P : Ideal S) {I J : Ideal S} (h : I ≤ J) :
    deriv_closure_of_ideal k P I ≤ deriv_closure_of_ideal k P J :=
  colon_monotone k P h

theorem colon_le_sat (P J : Ideal S) :
    deriv_closure_of_ideal k P J ≤ derivation_closure_ideal k J := by
  rw [colon_mem_iff]
  refine ⟨differential_ideal_contains_original k J, fun D _ x hx => ?_⟩
  exact derivation_maps_into_differential_ideal k J D hx

theorem colon_top_eq_sat (J : Ideal S) :
    deriv_closure_of_ideal k (⊤ : Ideal S) J = derivation_closure_ideal k J := by
  refine le_antisymm (colon_le_sat k ⊤ J) ?_
  rw [differential_ideal_le_iff]
  refine ⟨deriv_closure_contains_J k ⊤ J, fun D x hx => ?_⟩
  refine deriv_image_in_closure k ⊤ J D ?_ hx
  rw [derivations_stabilizing_ideal_iff]
  intro y _
  exact Submodule.mem_top

theorem colon_top_second (P : Ideal S) : deriv_closure_of_ideal k P (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (deriv_closure_contains_J k P ⊤)

theorem colon_bot_second (P : Ideal S) : deriv_closure_of_ideal k P (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [colon_mem_iff]
  refine ⟨le_rfl, fun D _ x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem colon_sup (P I J : Ideal S) :
    deriv_closure_of_ideal k P (I ⊔ J) = deriv_closure_of_ideal k P I ⊔ deriv_closure_of_ideal k P J := by
  refine le_antisymm ?_ ?_
  · rw [colon_mem_iff]
    refine ⟨sup_le (le_sup_of_le_left (deriv_closure_contains_J k P I))
      (le_sup_of_le_right (deriv_closure_contains_J k P J)), ?_⟩
    intro D hD x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have h1 : D a ∈ deriv_closure_of_ideal k P I := deriv_image_in_closure k P I D hD ha
    have h2 : D b ∈ deriv_closure_of_ideal k P J := deriv_image_in_closure k P J D hD hb
    have h3 := Submodule.add_mem_sup h1 h2
    simpa using h3
  · exact sup_le (colon_monotone k P le_sup_left) (colon_monotone k P le_sup_right)

theorem colon_iSup_le {ι : Sort*} (P : Ideal S) (J : ι → Ideal S) :
    deriv_closure_of_ideal k P (⨆ i, J i) ≤ ⨆ i, deriv_closure_of_ideal k P (J i) := by
  rw [colon_mem_iff]
  refine ⟨iSup_mono fun i => deriv_closure_contains_J k P (J i), ?_⟩
  intro D hD x hx
  refine Submodule.iSup_induction
    (motive := fun z : S => D z ∈ ⨆ i, deriv_closure_of_ideal k P (J i)) J hx ?_ ?_ ?_
  · intro i y hy
    exact le_iSup (fun i => deriv_closure_of_ideal k P (J i)) i
      (deriv_image_in_closure k P (J i) D hD hy)
  · simpa only [map_zero] using Submodule.zero_mem (⨆ i, deriv_closure_of_ideal k P (J i))
  · intro a b ha hb
    simpa only [map_add] using Submodule.add_mem (⨆ i, deriv_closure_of_ideal k P (J i)) ha hb

theorem P_mul_sat_le_colon (P J : Ideal S) :
    P * derivation_closure_ideal k J ≤ deriv_closure_of_ideal k P J := by
  refine Ideal.mul_le.mpr ?_
  intro p hp d hd
  have h_ih_result_4 : derivation_closure_ideal k J
      = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl
  rw [h_ih_result_4] at hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hd
  clear hd h_ih_result_4
  rw [mul_add]
  refine Ideal.add_mem _ (deriv_closure_contains_J k P J (Ideal.mul_mem_left J p ha)) ?_
  clear ha
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨D, y, hy, rfl⟩ := hx
      have h2 := deriv_image_in_closure k P J (p • D)
        (smul_deriv_stabilizes_ideal k P hp D) hy
      simpa [smul_eq_mul] using h2
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [mul_add]
      exact Ideal.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [smul_eq_mul, ← mul_assoc, mul_comm p c, mul_assoc]
      exact Ideal.mul_mem_left _ c ihx

def colon_iterate (P : Ideal S) : ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => deriv_closure_of_ideal k P (colon_iterate P r J)

theorem colon_iterate_zero (P J : Ideal S) : colon_iterate k P 0 J = J := rfl

theorem colon_iterate_succ (P : Ideal S) (r : ℕ) (J : Ideal S) :
    colon_iterate k P (r + 1) J = deriv_closure_of_ideal k P (colon_iterate k P r J) := rfl

theorem colon_iterate_one (P J : Ideal S) :
    colon_iterate k P 1 J = deriv_closure_of_ideal k P J := rfl

theorem colon_iterate_add (P : Ideal S) (r s : ℕ) (J : Ideal S) :
    colon_iterate k P (r + s) J =
      colon_iterate k P r (colon_iterate k P s J) := by
  induction r with
  | zero => rw [Nat.zero_add, colon_iterate_zero]
  | succ r ih => rw [Nat.succ_add, colon_iterate_succ, colon_iterate_succ, ih]

theorem le_colon_iterate (P : Ideal S) (r : ℕ) (J : Ideal S) :
    J ≤ colon_iterate k P r J := by
  induction r with
  | zero => exact (colon_iterate_zero k P J).ge
  | succ r ih =>
      rw [colon_iterate_succ]
      exact ih.trans (deriv_closure_contains_J k P _)

theorem monotone_in_ideal_arg (P : Ideal S) (r : ℕ) :
    Monotone (colon_iterate k P r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [colon_iterate_zero, colon_iterate_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [colon_iterate_succ, colon_iterate_succ]
      exact colon_monotone k P (ih h)

theorem monotone_in_exponent_ideal_sheaf_smooth_resolution (P : Ideal S) {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    colon_iterate k P r J ≤ colon_iterate k P r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, colon_iterate_add]
  exact le_colon_iterate k P d _

theorem le_succ_exponent (P : Ideal S) (r : ℕ) (J : Ideal S) :
    colon_iterate k P r J ≤ colon_iterate k P (r + 1) J := by
  rw [colon_iterate_succ]
  exact deriv_closure_contains_J k P _

theorem top_ideal_simplifies (r : ℕ) (J : Ideal S) :
    colon_iterate k (⊤ : Ideal S) r J = jacobic_iterate k r J := by
  induction r with
  | zero => rw [colon_iterate_zero, jacobic_iterate_zero]
  | succ r ih =>
      rw [colon_iterate_succ, jacobic_iterate_succ, ih, colon_top_eq_sat]

theorem le_ideal_sheaf_smooth_resolution (P : Ideal S) (r : ℕ) (J : Ideal S) :
    colon_iterate k P r J ≤ jacobic_iterate k r J := by
  induction r with
  | zero => rw [colon_iterate_zero, jacobic_iterate_zero]
  | succ r ih =>
      rw [colon_iterate_succ, jacobic_iterate_succ]
      exact (colon_le_sat k P _).trans (differential_ideal_monotone k ih)

theorem distributes_over_sup_ideal_sheaf_smooth_resolution {ι : Sort*} (P : Ideal S) (r : ℕ) (J : ι → Ideal S) :
    colon_iterate k P r (⨆ i, J i) ≤ ⨆ i, colon_iterate k P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [colon_iterate_succ]
      refine le_trans (colon_monotone k P ih) ?_
      refine le_trans (colon_iSup_le k P fun i => colon_iterate k P r (J i)) ?_
      exact iSup_mono fun i => le_of_eq (colon_iterate_succ k P r (J i)).symm

end ideal_sheaf_smooth_resolution
