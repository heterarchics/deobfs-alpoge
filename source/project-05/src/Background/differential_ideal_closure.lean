import Mathlib

namespace ideal_sheaf_smooth_resolution

theorem derivation_span_membership_ideal_sheaf_smooth_resolution {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (D : Derivation k S S) {G : Set S} {T : Ideal S} (subordinate_pair_2 : Ideal.span G ≤ T)
    (hD : ∀ g ∈ G, D g ∈ T) {x : S} (hx : x ∈ Ideal.span G) : D x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hD g hg
  | zero => simp
  | add a b _ _ iha ihb => simpa using Submodule.add_mem T iha ihb
  | smul a b hb ihb =>
      have hb' : b ∈ T := subordinate_pair_2 hb
      have hD' : D (a • b) = a • D b + b • D a := by
        rw [smul_eq_mul, D.leibniz]
      rw [hD', smul_eq_mul, smul_eq_mul]
      exact Submodule.add_mem T (Ideal.mul_mem_left T a ihb) (Ideal.mul_mem_right (D a) T hb')

def derivation_closure_ideal (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x}

private theorem derivation_closure_ideal_unfold (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    derivation_closure_ideal k J = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl

theorem differential_ideal_contains_original (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : J ≤ derivation_closure_ideal k J := by
  rw [derivation_closure_ideal_unfold]
  exact le_sup_left

theorem derivation_maps_into_differential_ideal (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) {x : S} (hx : x ∈ J) :
    D x ∈ derivation_closure_ideal k J := by
  rw [derivation_closure_ideal_unfold]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, x, hx, rfl⟩)

theorem differential_ideal_le_iff (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    derivation_closure_ideal k J ≤ K ↔ J ≤ K ∧ ∀ D : Derivation k S S, ∀ x ∈ J, D x ∈ K := by
  rw [derivation_closure_ideal_unfold, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D x hx => h2 ⟨D, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, y, hy, rfl⟩
    exact h2 D y hy

theorem differential_ideal_monotone (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    Monotone (derivation_closure_ideal k : Ideal S → Ideal S) := by
  intro I J h
  rw [differential_ideal_le_iff]
  exact ⟨h.trans (differential_ideal_contains_original k J), fun D x hx => derivation_maps_into_differential_ideal k J D (h hx)⟩

theorem differential_ideal_mono (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I J : Ideal S} (h : I ≤ J) : derivation_closure_ideal k I ≤ derivation_closure_ideal k J :=
  differential_ideal_monotone k h

theorem differential_ideal_top (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    derivation_closure_ideal k (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (differential_ideal_contains_original k ⊤)

theorem differential_ideal_bot (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    derivation_closure_ideal k (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [differential_ideal_le_iff]
  refine ⟨le_rfl, fun D x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem differential_ideal_sup (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) : derivation_closure_ideal k (I ⊔ J) = derivation_closure_ideal k I ⊔ derivation_closure_ideal k J := by
  refine le_antisymm ?_ (sup_le (differential_ideal_monotone k le_sup_left) (differential_ideal_monotone k le_sup_right))
  rw [differential_ideal_le_iff]
  refine ⟨sup_le_sup (differential_ideal_contains_original k I) (differential_ideal_contains_original k J), ?_⟩
  intro D x hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  simp only [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (derivation_maps_into_differential_ideal k I D hy))
    (Submodule.mem_sup_right (derivation_maps_into_differential_ideal k J D hz))

theorem differential_ideal_iSup_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {ι : Sort*} (J : ι → Ideal S) :
    derivation_closure_ideal k (⨆ i, J i) ≤ ⨆ i, derivation_closure_ideal k (J i) := by
  have h_deformation : (⨆ i, J i) = Ideal.span (⋃ i, (J i : Set S)) := Submodule.iSup_eq_span J
  have hle : (⨆ i, J i) ≤ ⨆ i, derivation_closure_ideal k (J i) :=
    iSup_le fun i => (differential_ideal_contains_original k (J i)).trans (le_iSup (fun j => derivation_closure_ideal k (J j)) i)
  rw [differential_ideal_le_iff]
  refine ⟨hle, ?_⟩
  intro D x hx
  rw [h_deformation] at hx
  refine derivation_span_membership_ideal_sheaf_smooth_resolution D ?_ ?_ hx
  · rw [← h_deformation]
    exact hle
  · intro g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hi' : g ∈ J i := hi
    exact le_iSup (fun j => derivation_closure_ideal k (J j)) i
      (derivation_maps_into_differential_ideal k (J i) D hi')

theorem differential_ideal_span (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (G : Set S) :
    derivation_closure_ideal k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ g ∈ G, D g = x} := by
  refine le_antisymm ?_ ?_
  · rw [differential_ideal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine derivation_span_membership_ideal_sheaf_smooth_resolution D le_sup_left ?_ hx
    intro g hg
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, g, hg, rfl⟩)
  · refine sup_le (differential_ideal_contains_original k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, g, hg, rfl⟩
    exact derivation_maps_into_differential_ideal k _ D (Ideal.subset_span hg)

private theorem derivation_in_span_maps_into_ideal {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_derivations : Set (Derivation k S S)) (J K : Ideal S)
    (h : ∀ D ∈ h_derivations, ∀ x ∈ J, D x ∈ K) {D : Derivation k S S}
    (h_eval_in_a_2 : D ∈ Submodule.span S h_derivations) : ∀ x ∈ J, D x ∈ K := by
  induction h_eval_in_a_2 using Submodule.span_induction with
  | mem D' hD' => exact h D' hD'
  | zero =>
      intro x _
      simp
  | add D1 D2 _ _ ih1 ih2 =>
      intro x hx
      simpa using Submodule.add_mem K (ih1 x hx) (ih2 x hx)
  | smul a D1 _ ih =>
      intro x hx
      have h2 : (a • D1) x = a * D1 x := by simp
      rw [h2]
      exact Ideal.mul_mem_left K a (ih x hx)

theorem differential_ideal_full_span_formula (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_derivations : Set (Derivation k S S))
    (hD : Submodule.span S h_derivations = ⊤) (J : Ideal S) :
    derivation_closure_ideal k J = J ⊔ Ideal.span {x : S | ∃ D ∈ h_derivations, ∃ y ∈ J, D y = x} := by
  refine le_antisymm ?_ ?_
  · rw [differential_ideal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine derivation_in_span_maps_into_ideal h_derivations J _ ?_ ?_ x hx
    · intro D' hD' y hy
      exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', y, hy, rfl⟩)
    · rw [hD]
      exact Submodule.mem_top
  · refine sup_le (differential_ideal_contains_original k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, y, hy, rfl⟩
    exact derivation_maps_into_differential_ideal k J D hy

theorem differential_ideal_span_full_derivations (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (h_derivations : Set (Derivation k S S))
    (hD : Submodule.span S h_derivations = ⊤) (G : Set S) :
    derivation_closure_ideal k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_derivations, ∃ g ∈ G, D g = x} := by
  have key : ∀ D : Derivation k S S, D ∈ Submodule.span S h_derivations →
      ∀ y ∈ Ideal.span G,
        D y ∈ (Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ h_derivations, ∃ g ∈ G, D g = x} : Ideal S) := by
    intro D h_eval_in_a_2
    induction h_eval_in_a_2 using Submodule.span_induction with
    | mem D' hD' =>
        intro y hy
        refine derivation_span_membership_ideal_sheaf_smooth_resolution D' le_sup_left ?_ hy
        intro g hg
        exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', g, hg, rfl⟩)
    | zero =>
        intro y _
        exact Submodule.zero_mem _
    | add D1 D2 _ _ ih1 ih2 =>
        intro y hy
        exact Submodule.add_mem _ (ih1 y hy) (ih2 y hy)
    | smul a D1 _ ih1 =>
        intro y hy
        exact Ideal.mul_mem_left _ a (ih1 y hy)
  refine le_antisymm ?_ ?_
  · rw [differential_ideal_le_iff]
    refine ⟨le_sup_left, fun D y hy => ?_⟩
    refine key D ?_ y hy
    rw [hD]
    exact Submodule.mem_top
  · refine sup_le (differential_ideal_contains_original k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, g, hg, rfl⟩
    exact derivation_maps_into_differential_ideal k _ D (Ideal.subset_span hg)

theorem differential_ideal_mul_bound (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) :
    derivation_closure_ideal k (I * J) ≤ I * derivation_closure_ideal k J ⊔ J * derivation_closure_ideal k I := by
  rw [differential_ideal_le_iff]
  constructor
  · rw [Ideal.mul_le]
    intro r hr s hs
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul hr (differential_ideal_contains_original k J hs))
  · intro D x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      simp only [Derivation.leibniz, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left
          (Ideal.mul_mem_mul hm (derivation_maps_into_differential_ideal k J D hn))
      · exact Submodule.mem_sup_right
          (Ideal.mul_mem_mul hn (derivation_maps_into_differential_ideal k I D hm))
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

private theorem derivation_power_ideal_private (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n * derivation_closure_ideal k J := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx' : x ∈ J := by simpa using hx
      have h := derivation_maps_into_differential_ideal k J D hx'
      simpa using h
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have hL : D (a * b) = a * D b + b * D a := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        rw [hL]
        refine Submodule.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul ha (derivation_maps_into_differential_ideal k J D hb)
        · have h2 : b * D a ∈ J * (J ^ n * derivation_closure_ideal k J) :=
            Ideal.mul_mem_mul hb (ih a ha)
          have h3 : J * (J ^ n * derivation_closure_ideal k J) = J ^ (n + 1) * derivation_closure_ideal k J := by
            rw [← mul_assoc, pow_succ, mul_comm J (J ^ n)]
          rwa [h3] at h2
      · intro y z hy hz
        simpa using Submodule.add_mem _ hy hz

theorem differential_ideal_power_bound (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : derivation_closure_ideal k (J ^ (n + 1)) ≤ J ^ n * derivation_closure_ideal k J := by
  rw [differential_ideal_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pow_succ]
    exact Ideal.mul_le.mpr fun a ha b hb => Ideal.mul_mem_mul ha (differential_ideal_contains_original k J hb)
  · intro D x hx
    exact derivation_power_ideal_private k J D n x hx

private theorem derivation_decreases_ideal_power {k : Type*} [CommRing k] {S : Type*}
    [CommRing S] [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n := by
  intro n
  induction n with
  | zero =>
      intro x _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        simp only [Derivation.leibniz, smul_eq_mul]
        refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        have hb' : D a * b ∈ J ^ n * J := Ideal.mul_mem_mul (ih a ha) hb
        rw [← pow_succ] at hb'
        rw [mul_comm b (D a)]
        exact hb'
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb

theorem jacobic_submodule_power_bound (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : derivation_closure_ideal k (J ^ (n + 1)) ≤ J ^ n := by
  rw [differential_ideal_le_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm y _
      exact Ideal.mul_mem_right _ _ hm
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb
  · intro D x hx
    exact derivation_decreases_ideal_power J D n x hx

private theorem ideal_power_decreasing {S : Type*} [CommRing S] (J : Ideal S) (m : ℕ) :
    J ^ (m + 1) ≤ J ^ m := by
  rw [pow_succ]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

theorem jacobic_submodule_power_decreases (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : derivation_closure_ideal k (J ^ n) ≤ J ^ (n - 1) := by
  obtain _ | m := n
  · have h : (J ^ (0 - 1 : ℕ) : Ideal S) = ⊤ := by simp
    exact le_top.trans h.ge
  · have key : derivation_closure_ideal k (J ^ (m + 1)) ≤ J ^ m := by
      rw [differential_ideal_le_iff]
      exact ⟨ideal_power_decreasing J m,
        fun D x hx => derivation_decreases_ideal_power J D m x hx⟩
    exact key

theorem jacobic_submodule_of_le_power (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I P : Ideal S} {n : ℕ} (h : I ≤ P ^ n) : derivation_closure_ideal k I ≤ P ^ (n - 1) := by
  cases n with
  | zero =>
      have hP : P ^ (0 - 1) = (⊤ : Ideal S) := by
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
      exact le_of_le_of_eq le_top hP.symm
  | succ m =>
      have h2 : derivation_closure_ideal k I ≤ P ^ m :=
        (differential_ideal_monotone k h).trans (jacobic_submodule_power_bound k P m)
      have hm : m + 1 - 1 = m := by omega
      exact le_of_le_of_eq h2 (congrArg (fun i => P ^ i) hm.symm)

theorem derivation_image_in_jacobic_submodule (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (f : KaehlerDifferential k S →ₗ[S] S) {x : S} (hx : x ∈ J) :
    f (KaehlerDifferential.D k S x) ∈ derivation_closure_ideal k J := by
  have h := derivation_maps_into_differential_ideal k J (f.compDer (KaehlerDifferential.D k S)) hx
  exact h

theorem jacobic_submodule_eq_join (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    derivation_closure_ideal k J =
      J ⊔ Ideal.span {x : S | ∃ f : KaehlerDifferential k S →ₗ[S] S, ∃ y ∈ J,
        f (KaehlerDifferential.D k S y) = x} := by
  refine le_antisymm ?_ ?_
  · rw [differential_ideal_le_iff]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine Submodule.mem_sup_right (Ideal.subset_span ?_)
    exact ⟨D.liftKaehlerDifferential, x, hx, D.liftKaehlerDifferential_comp_D x⟩
  · refine sup_le (differential_ideal_contains_original k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨f, y, hy, rfl⟩
    exact derivation_maps_into_differential_ideal k J (f.compDer (KaehlerDifferential.D k S)) hy

theorem jacobic_submodule_le_iff (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    derivation_closure_ideal k J ≤ K ↔
      J ≤ K ∧ ∀ f : KaehlerDifferential k S →ₗ[S] S, ∀ x ∈ J,
        f (KaehlerDifferential.D k S x) ∈ K := by
  rw [differential_ideal_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f x hx => ?_⟩
    have h := h2 (f.compDer (KaehlerDifferential.D k S)) x hx
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun D x hx => ?_⟩
    have h := h2 D.liftKaehlerDifferential x hx
    rwa [Derivation.liftKaehlerDifferential_comp_D] at h

def jacobic_iterate (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => derivation_closure_ideal k (jacobic_iterate k r J)

theorem jacobic_iterate_zero (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : jacobic_iterate k 0 J = J := rfl

theorem jacobic_iterate_succ (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) :
    jacobic_iterate k (r + 1) J = derivation_closure_ideal k (jacobic_iterate k r J) := rfl

theorem jacobic_iterate_one (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : jacobic_iterate k 1 J = derivation_closure_ideal k J := rfl

theorem jacobic_iterate_add (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r s : ℕ) (J : Ideal S) :
    jacobic_iterate k (r + s) J = jacobic_iterate k r (jacobic_iterate k s J) := by
  induction r with
  | zero => rw [Nat.zero_add, jacobic_iterate_zero]
  | succ r ih => rw [Nat.succ_add, jacobic_iterate_succ, jacobic_iterate_succ, ih]

theorem jacobic_iterate_extends (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : J ≤ jacobic_iterate k r J := by
  induction r with
  | zero => exact (jacobic_iterate_zero k J).ge
  | succ r ih =>
      rw [jacobic_iterate_succ]
      exact ih.trans (differential_ideal_contains_original k _)

theorem jacobic_iterate_monotone (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) : Monotone (jacobic_iterate k r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [jacobic_iterate_zero, jacobic_iterate_zero]
      exact h
  | succ r ih =>
      intro I J h
      rw [jacobic_iterate_succ, jacobic_iterate_succ]
      exact differential_ideal_monotone k (ih h)

theorem jacobic_iterate_increasing (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : jacobic_iterate k r J ≤ jacobic_iterate k (r + 1) J := by
  rw [jacobic_iterate_succ]
  exact differential_ideal_contains_original k _

theorem symbolic_power_monotone_in_degree (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    jacobic_iterate k r J ≤ jacobic_iterate k r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, jacobic_iterate_add]
  exact jacobic_iterate_extends k d _

theorem symbolic_power_of_ideal_power_bound (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r n : ℕ) (J : Ideal S) : jacobic_iterate k r (J ^ n) ≤ J ^ (n - r) := by
  induction r with
  | zero =>
      refine le_of_eq ?_
      rw [Nat.sub_zero, jacobic_iterate_zero]
  | succ r ih =>
      rw [jacobic_iterate_succ]
      have h1 : derivation_closure_ideal k (jacobic_iterate k r (J ^ n)) ≤ derivation_closure_ideal k (J ^ (n - r)) :=
        differential_ideal_monotone k ih
      have h2 : derivation_closure_ideal k (J ^ (n - r)) ≤ J ^ (n - r - 1) := jacobic_submodule_power_decreases k J (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [← h3]
      exact h1.trans h2

theorem symbolic_power_ideal_containment (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {I P : Ideal S} {n : ℕ} (r : ℕ) (h : I ≤ P ^ n) :
    jacobic_iterate k r I ≤ P ^ (n - r) := by
  induction r with
  | zero =>
      rw [jacobic_iterate_zero, Nat.sub_zero]
      exact h
  | succ r ih =>
      rw [jacobic_iterate_succ]
      have h1 : derivation_closure_ideal k (jacobic_iterate k r I) ≤ derivation_closure_ideal k (P ^ (n - r)) :=
        differential_ideal_monotone k ih
      have h2 : derivation_closure_ideal k (P ^ (n - r)) ≤ P ^ (n - r - 1) := jacobic_submodule_power_decreases k P (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [h3] at h2
      exact h1.trans h2

private theorem ideal_family_le_sup {S : Type*} [CommRing S] (g : ℕ → Ideal S)
    (n i : ℕ) (hi : i ≤ n) : g i ≤ ⨆ j ≤ n, g j :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem symbolic_power_mul_le_convolution (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (I J : Ideal S) :
    jacobic_iterate k r (I * J) ≤
      ⨆ i ≤ r, jacobic_iterate k i I * jacobic_iterate k (r - i) J := by
  induction r with
  | zero =>
      have h0 : jacobic_iterate k 0 (I * J)
          = jacobic_iterate k 0 I * jacobic_iterate k (0 - 0) J := rfl
      rw [h0]
      exact ideal_family_le_sup
        (fun j => jacobic_iterate k j I * jacobic_iterate k (0 - j) J) 0 0 le_rfl
  | succ r ih =>
      have reduce_polynomial_identity_to_S : ∀ i : ℕ, i ≤ r →
          derivation_closure_ideal k (jacobic_iterate k i I * jacobic_iterate k (r - i) J) ≤
            ⨆ j ≤ r + 1, jacobic_iterate k j I * jacobic_iterate k (r + 1 - j) J := by
        intro i hi
        refine le_trans (differential_ideal_mul_bound k _ _) (sup_le ?_ ?_)
        · have h1 : r + 1 - i = r - i + 1 := by omega
          have h2 : jacobic_iterate k i I * derivation_closure_ideal      k (jacobic_iterate k (r - i) J)
              = jacobic_iterate k i I * jacobic_iterate          k (r + 1 - i) J := by
            rw [h1, jacobic_iterate_succ]
          rw [h2]
          exact ideal_family_le_sup
            (fun j => jacobic_iterate k j I * jacobic_iterate    k (r + 1 - j) J) (r + 1) i (by omega)
        · have h3 : r + 1 - (i + 1) = r - i := by omega
          have h4 : jacobic_iterate k (r - i) J * derivation_closure_ideal  k (jacobic_iterate k i I)
              = jacobic_iterate k (i + 1) I * jacobic_iterate      k (r + 1 - (i + 1)) J := by
            rw [h3, jacobic_iterate_succ, mul_comm]
          rw [h4]
          exact ideal_family_le_sup
            (fun j => jacobic_iterate k j I * jacobic_iterate      k (r + 1 - j) J) (r + 1) (i + 1)
            (by omega)
      have log_bound_2 : derivation_closure_ideal k (jacobic_iterate k r (I * J)) ≤
          ⨆ j ≤ r + 1, jacobic_iterate k j I * jacobic_iterate k (r + 1 - j) J := by
        refine le_trans (differential_ideal_monotone k ih) ?_
        refine le_trans (differential_ideal_iSup_le k _) ?_
        refine iSup_le fun i => ?_
        refine le_trans (differential_ideal_iSup_le k _) ?_
        exact iSup_le fun hi => reduce_polynomial_identity_to_S i hi
      rw [jacobic_iterate_succ]
      exact log_bound_2

end ideal_sheaf_smooth_resolution
