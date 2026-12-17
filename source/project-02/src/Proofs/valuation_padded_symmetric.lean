import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open MvPolynomial

namespace bounded_height_framework.height_bound_conjectures_2.Cone

private def pad_vector_to_length {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (len : ℕ) (l : Fin len) : R :=
  if h : (l : ℕ) < n then f ⟨l, h⟩ else 0

private def System.system_four_vector (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) : Fin 4 → Fin len → R :=
  ![pad_vector_to_length (symm (Q.color_count z) n₁) len, pad_vector_to_length (symm (Q.den z) n₁) len,
    pad_vector_to_length (symm (Q.bad_locus S z) n₂) len, pad_vector_to_length (symm (Q.support_constraint S z) n₂) len]

private lemma valuation_subring_comap_exists_cone_fundamental_theory {L M : Type} [Field L] [Field M] (f : L →+* M)
    (O : ValuationSubring L) : ∃ O' : ValuationSubring M, O'.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, ValuationSubring.ext _ _ fun x => ⟨fun hfx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  rw [ValuationSubring.mem_comap] at hfx
  by_contra hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hunit : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext (by
      simp [inv_mul_cancel₀ ((map_ne_zero f).mpr hx0)])⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map _ _ hunit)
  have : (u : L) = x := by
    have h := congrArg Subtype.val hu
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h
    field_simp at h
    exact h
  exact hx (this ▸ u.2)

private lemma comap_valuation_order_iff_cone_fundamental_theory_3 {L M : Type} [Field L] [Field M] (f : L →+* M) (O : ValuationSubring M)
    (a b : L) : (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (a b : F), b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ a / b ∈ A) := by
    intro F _ A a b hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [key _ _ _ hb, key _ _ _ ((map_ne_zero f).mpr hb), ValuationSubring.mem_comap, map_div₀]

private lemma bounded_by_finite_family {ι κ Γ : Type} [Finite κ] [Nonempty κ] [LinearOrder Γ] (f : ι → Γ) (g : κ → Γ) :
    (∃ j, ∀ i, f i ≤ g j) ↔ ∀ i, ∃ j, f i ≤ g j := by
  refine ⟨fun ⟨j, hj⟩ i => ⟨j, hj i⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max g
  exact ⟨j, fun i => (h i).elim fun j' h' => h'.trans (hj j')⟩

private lemma valuation_padded_bound_iff (hS : cone_symm_property) {M ι κ : Type} [Field M] [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (O : ValuationSubring M) (a : ι → M) (b : κ → M) (c : M) {n len : ℕ}
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (hn : n ≤ len) :
    (∀ l, ∃ l', O.valuation (c ^ n.factorial * pad_vector_to_length (symm a n) len l) ≤
      O.valuation (pad_vector_to_length (symm b n) len l')) ↔ ∀ i, ∃ j, O.valuation (c * a i) ≤ O.valuation (b j) := by
  set v := O.valuation
  have hn₀ : 0 < n := Fintype.card_pos.trans_le hι
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨hA₁, hA₂⟩ := (hS M ι a n hι).1 O
  obtain ⟨hB₁, hB₂⟩ := (hS M κ b n hκ).1 O
  have h_r_a_bound : ∀ {e : Fin n → M} {k : Fin n}, pad_vector_to_length e len ⟨k, k.2.trans_le hn⟩ = e k := by
    intro e k
    simp [pad_vector_to_length]
  have house_pow_le_pow_house : ∀ s t : ValuationSubring.ValueGroup O, s ^ n.factorial ≤ t ^ n.factorial ↔ s ≤ t :=
    fun s t => pow_le_pow_iff_left₀ zero_le zero_le hfac
  calc (∀ l, ∃ l', v (c ^ n.factorial * pad_vector_to_length (symm a n) len l) ≤ v (pad_vector_to_length (symm b n) len l'))
      ↔ ∀ k, ∃ k', v (c ^ n.factorial * symm a n k) ≤ v (symm b n k') := by
        constructor
        · intro H k
          obtain ⟨l', hl'⟩ := H ⟨k, k.2.trans_le hn⟩
          rw [h_r_a_bound] at hl'
          by_cases hl : (l' : ℕ) < n
          · exact ⟨⟨l', hl⟩, by simpa [pad_vector_to_length, hl] using hl'⟩
          · refine ⟨⟨0, hn₀⟩, hl'.trans ?_⟩
            simp [pad_vector_to_length, hl]
        · intro H l
          by_cases hl : (l : ℕ) < n
          · obtain ⟨k', hk'⟩ := H ⟨l, hl⟩
            exact ⟨⟨k', k'.2.trans_le hn⟩, by simpa [pad_vector_to_length, hl] using hk'⟩
          · exact ⟨⟨0, hn₀.trans_le hn⟩, by simp [pad_vector_to_length, hl]⟩
    _ ↔ ∀ i, ∃ j, v (c * a i) ≤ v (b j) := by
        constructor
        · intro H i
          obtain ⟨k, hk⟩ := hA₁ i
          obtain ⟨k', hk'⟩ := H k
          obtain ⟨j, hj⟩ := hB₂ k'
          refine ⟨j, (house_pow_le_pow_house _ _).mp ?_⟩
          calc v (c * a i) ^ n.factorial = v c ^ n.factorial * v (a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v c ^ n.factorial * v (symm a n k) := by gcongr
            _ = v (c ^ n.factorial * symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v (symm b n k') := hk'
            _ ≤ v (b j) ^ n.factorial := hj
        · intro H k
          obtain ⟨i, hi⟩ := hA₂ k
          obtain ⟨j, hj⟩ := H i
          obtain ⟨k', hk'⟩ := hB₁ j
          refine ⟨k', ?_⟩
          calc v (c ^ n.factorial * symm a n k) = v c ^ n.factorial * v (symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v c ^ n.factorial * v (a i) ^ n.factorial := by gcongr
            _ = v (c * a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v (b j) ^ n.factorial := (house_pow_le_pow_house _ _).mpr hj
            _ ≤ v (symm b n k') := hk'

private lemma padded_vector_nonzero_entry (hS : cone_symm_property) {M ι : Type} [Field M] [Fintype ι] [Nonempty ι]
    (a : ι → M) {n len : ℕ} (hι : Fintype.card ι ≤ n) (hn : n ≤ len) (ha : ∃ i, a i ≠ 0) :
    ∃ l, pad_vector_to_length (symm a n) len l ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := ((hS M ι a n hι).1 ⊤).1 i
  refine ⟨⟨k, k.2.trans_le hn⟩, fun h0 => hi ?_⟩
  simp only [pad_vector_to_length, k.2, dite_true, Fin.eta] at h0
  rw [h0, map_zero, le_zero_iff, pow_eq_zero_iff (Nat.factorial_ne_zero n)] at hk
  exact (Valuation.zero_iff _).mp hk

private lemma ring_hom_commutes_symm {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R') (a : ι → R) (n : ℕ)
    (k : Fin n) : f (symm a n k) = symm (f ∘ a) n k := by
  simp only [symm, map_pow, Finset.esymm_map_val, map_sum, map_prod, Function.comp_apply]

private lemma ring_hom_commutes_with_aeval_adic_valuation_main_theorems {R R' σ : Type} [CommRing R] [CommRing R'] (f : R →+* R') (z : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval z P) = aeval (f ∘ z) P :=
  comp_aeval_apply (f := z) f.toIntAlgHom P

private lemma System.numerator_commutes_with_ring_hom (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (z : ι → Fin Q.N → R) (t : ι → Fin Q.N) : f (Q.color_count z t) = Q.color_count (fun i => f ∘ z i) t := by
  simp only [System.color_count, System.cone_system_weighted_z, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.den_commutes_with_ring_hom (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (z : ι → Fin Q.N → R) (t : ι × (ι → Fin Q.N)) :
    f (Q.den z t) = Q.den (fun i => f ∘ z i) t := by
  simp only [System.den, System.cone_system_weighted_z, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.system_single_step_commutes_with_ring_hom (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.sup_det_log_bound S z i p) = Q.sup_det_log_bound S (fun i => f ∘ z i) i p := by
  obtain ⟨p₁, p₂⟩ := p
  cases p₁ <;> cases p₂ <;> simp only [System.sup_det_log_bound, Option.elim, map_mul, map_one, ring_hom_commutes_with_aeval_adic_valuation_main_theorems] <;> rfl

private lemma System.system_multi_step_commutes_with_ring_hom (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.bad_locus S z t) = Q.bad_locus S (fun i => f ∘ z i) t := by
  simp only [System.bad_locus, map_prod, Q.system_single_step_commutes_with_ring_hom]

private lemma System.system_full_step_commutes_with_ring_hom (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    f (Q.support_constraint S z t) = Q.support_constraint S (fun i => f ∘ z i) t := by
  simp only [System.support_constraint, map_mul, map_prod, Q.system_single_step_commutes_with_ring_hom, ring_hom_commutes_with_aeval_adic_valuation_main_theorems]

private lemma cone_element_commutes_with_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : Fin n → R)
    (len : ℕ) (l : Fin len) : f (pad_vector_to_length g len l) = pad_vector_to_length (f ∘ g) len l := by
  unfold pad_vector_to_length
  split_ifs <;> simp

private lemma System.system_commutes_with_ring_hom (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι]
    [DecidableEq ι] (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) (k : Fin 4) (l : Fin len) :
    f (Q.system_four_vector S z n₁ n₂ len k l) = Q.system_four_vector S (fun i => f ∘ z i) n₁ n₂ len k l := by
  have hnum : f ∘ Q.color_count z = Q.color_count (fun i => f ∘ z i) := funext (Q.numerator_commutes_with_ring_hom f z)
  have hden : f ∘ Q.den z = Q.den (fun i => f ∘ z i) := funext (Q.den_commutes_with_ring_hom f z)
  have ht_result : f ∘ Q.bad_locus S z = Q.bad_locus S (fun i => f ∘ z i) := funext (Q.system_multi_step_commutes_with_ring_hom f S z)
  have cone_satisfaction : f ∘ Q.support_constraint S z = Q.support_constraint S (fun i => f ∘ z i) := funext (Q.system_full_step_commutes_with_ring_hom f S z)
  fin_cases k <;>
    simp only [System.system_four_vector, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, cone_element_commutes_with_ring_hom] <;>
    congr 1 <;> funext m <;> simp only [Function.comp_apply, ring_hom_commutes_symm, hnum, hden, ht_result, cone_satisfaction]

private lemma System.galois_equiv_preserves_cone_structure (hL : cone_ring_hom_compatibility_cone_fundamental_theory_2) (Q : System) {K L : Type} [Field K] [Field L]
    [Algebra K L] (x : Fin Q.N → K) (σ : L ≃ₐ[K] L) :
    ∃ e : Q.triple_from_pair (algebraMap K L ∘ x) ≃ Q.triple_from_pair (algebraMap K L ∘ x), ∀ i, (e i).1 = (i.1.1, σ ∘ i.1.2) := by
  have hmem : ∀ τ : L ≃ₐ[K] L, ∀ i : Q.triple_from_pair (algebraMap K L ∘ x),
      (i.1.1, τ ∘ i.1.2) ∈ Q.triple_from_pair (algebraMap K L ∘ x) := by
    intro τ i
    have h := (hL Q L L (τ : L →+* L) (algebraMap K L ∘ x)).2.1 i.1 i.2
    have hx : (τ : L →+* L) ∘ (algebraMap K L ∘ x) = algebraMap K L ∘ x := funext fun p => τ.commutes (x p)
    rw [hx] at h
    exact h
  refine ⟨⟨fun i => ⟨_, hmem σ i⟩, fun i => ⟨_, hmem σ.symm i⟩, fun i => ?_, fun i => ?_⟩, fun i => rfl⟩ <;>
    exact Subtype.ext (Prod.ext rfl (funext fun p => by simp))

private lemma System.system_num_equiv_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (z : ι → Fin Q.N → R)
    (e : ι ≃ ι) (t : ι → Fin Q.N) : Q.color_count (z ∘ e) t = Q.color_count z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [System.cone_system_weighted_z]

private lemma System.system_den_equiv_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (t : ι × (ι → Fin Q.N)) :
    Q.den (z ∘ e) t = Q.den z (e t.1, t.2 ∘ e.symm) :=
  Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by simp [System.cone_system_weighted_z]

private lemma System.system_single_step_equiv_reindex (Q : System) {R ι : Type} [CommRing R] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (i : ι)
    (p : Option (Fin Q.N) × Option (Fin Q.q)) : Q.sup_det_log_bound S (z ∘ e) i p = Q.sup_det_log_bound S z (e i) p := by
  simp [System.sup_det_log_bound, hS]

private lemma System.system_multi_step_equiv_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.bad_locus S (z ∘ e) t = Q.bad_locus S z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [Q.system_single_step_equiv_reindex S z e hS]

private lemma System.system_full_step_equiv_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    Q.support_constraint S (z ∘ e) t = Q.support_constraint S z ((e t.1.1, t.1.2), t.2 ∘ e.symm) := by
  unfold System.support_constraint
  congr 1
  · simp [hS]
  · exact Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by
      simp [Q.system_single_step_equiv_reindex S z e hS]

private lemma System.system_in_base_field (hS : cone_symm_property) (hL : cone_ring_hom_compatibility_cone_fundamental_theory_2) (Q : System) {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGalois K L] (x : Fin Q.N → K) [Fintype (Q.triple_from_pair (algebraMap K L ∘ x))]
    [DecidableEq (Q.triple_from_pair (algebraMap K L ∘ x))] [Nonempty (Q.triple_from_pair (algebraMap K L ∘ x))] [Nonempty (Fin Q.N)]
    [Nonempty (Fin Q.q)] {n₁ n₂ len : ℕ}
    (h₁ : Fintype.card (Q.triple_from_pair (algebraMap K L ∘ x) × (Q.triple_from_pair (algebraMap K L ∘ x) → Fin Q.N)) ≤ n₁)
    (h₁' : Fintype.card (Q.triple_from_pair (algebraMap K L ∘ x) → Fin Q.N) ≤ n₁)
    (h₂ : Fintype.card ((Q.triple_from_pair (algebraMap K L ∘ x) × Fin Q.q) ×
      (Q.triple_from_pair (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂)
    (h₂' : Fintype.card (Q.triple_from_pair (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂)
    (k : Fin 4) (l : Fin len) :
    Q.system_four_vector (fun i : Q.triple_from_pair (algebraMap K L ∘ x) => i.1.1) (fun i => i.1.2) n₁ n₂ len k l ∈
      (algebraMap K L).range := by
  set S : Q.triple_from_pair (algebraMap K L ∘ x) → Fin Q.r := fun i => i.1.1
  set z : Q.triple_from_pair (algebraMap K L ∘ x) → Fin Q.N → L := fun i => i.1.2
  have key : ∀ σ : L ≃ₐ[K] L, ∃ e : Q.triple_from_pair (algebraMap K L ∘ x) ≃ Q.triple_from_pair (algebraMap K L ∘ x),
      (∀ i, S (e i) = S i) ∧ (fun i => (σ : L →+* L) ∘ z i) = z ∘ e := by
    intro σ
    obtain ⟨e, he⟩ := Q.galois_equiv_preserves_cone_structure hL x σ
    exact ⟨e, fun i => by simp [S, he], funext fun i => by simp [z, he]⟩
  have group_morphism_eq_of_hom_eq : ∀ {n : ℕ} (a : Fin n → L), (∀ m, a m ∈ (algebraMap K L).range) →
      pad_vector_to_length a len l ∈ (algebraMap K L).range := by
    intro n a ha
    unfold pad_vector_to_length
    split_ifs
    · exact ha _
    · exact zero_mem _
  fin_cases k <;> simp only [System.system_four_vector, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine group_morphism_eq_of_hom_eq _ fun m => ?_
  · refine (hS L _ (Q.color_count z) n₁ h₁').2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.numerator_commutes_with_ring_hom (σ : L →+* L) z t
    rw [he, Q.system_num_equiv_reindex] at h
    exact h
  · refine (hS L _ (Q.den z) n₁ h₁).2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.den_commutes_with_ring_hom (σ : L →+* L) z t
    rw [he, Q.system_den_equiv_reindex] at h
    exact h
  · refine (hS L _ (Q.bad_locus S z) n₂ h₂').2 K (fun σ => ?_) m
    obtain ⟨e, h_house_bound_10, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.system_multi_step_commutes_with_ring_hom (σ : L →+* L) S z t
    rw [he, Q.system_multi_step_equiv_reindex S z e h_house_bound_10] at h
    exact h
  · refine (hS L _ (Q.support_constraint S z) n₂ h₂).2 K (fun σ => ?_) m
    obtain ⟨e, h_house_bound_10, he⟩ := key σ
    refine ⟨(e.prodCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.system_full_step_commutes_with_ring_hom (σ : L →+* L) S z t
    rw [he, Q.system_full_step_equiv_reindex S z e h_house_bound_10] at h
    exact h

private lemma System.cone_encard_algebraic_closure_le_galois (hL : cone_ring_hom_compatibility_cone_fundamental_theory_2) (Q : System) {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin Q.N → K) (hx : Q.bounded_orbit_point (algebraMap K L ∘ x)) :
    (Q.triple_from_pair (algebraMap K (AlgebraicClosure K) ∘ x)).encard ≤ (Q.triple_from_pair (algebraMap K L ∘ x)).encard := by
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  have hφ : φ ∘ (algebraMap K (AlgebraicClosure K) ∘ x) = algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x) :=
    funext fun p => by
      change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (algebraMap K _ (x p)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  calc _ ≤ (Q.triple_from_pair (algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x))).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun z => (z.1, φ ∘ z.2)) (fun z hz => ?_) ?_
        · have h := (hL Q _ _ φ (algebraMap K (AlgebraicClosure K) ∘ x)).2.1 z hz
          rw [hφ] at h
          exact h
        · intro z _ z' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (funext fun p => φ.injective (congrFun h.2 p))
    _ = _ := ((hL Q L (AlgebraicClosure L) (algebraMap L _) _).2.2 hx).2.1

theorem cone_membership_holds : cone_membership_from_axiom_chain := by
  intro h_intro_var_18 h_param_13 h_morphism_data h_intro_38 h_intro_var Q K L _ _ _ _ c x hQ hx hxL hc
  classical
  let weighted_assignment_eval : Fin Q.N → AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ∘ x
  have hxb : Q.is_cone_point weighted_assignment_eval := (h_intro_var Q K (AlgebraicClosure K) (algebraMap K _) x).1.2 hx
  obtain ⟨hfin, T, hT⟩ := h_morphism_data Q (AlgebraicClosure K) weighted_assignment_eval hQ hxb
  have : Fintype (Q.triple_from_pair weighted_assignment_eval) := hfin.fintype
  have hcard : Fintype.card (Q.triple_from_pair weighted_assignment_eval) ≤ c := by
    have h := (Q.cone_encard_algebraic_closure_le_galois h_intro_var x hxL).trans hc
    rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  have hbase := (hQ.point _ weighted_assignment_eval hxb).1
  have : Nonempty (Q.triple_from_pair weighted_assignment_eval) := ⟨⟨_, hbase⟩⟩
  have : Nonempty (Fin Q.N) := ⟨((hQ.point _ weighted_assignment_eval hxb).2.2.1 _ hbase).choose⟩
  have : Nonempty (Fin Q.q) := ⟨hx.2.choose⟩
  let S : Q.triple_from_pair weighted_assignment_eval → Fin Q.r := fun i => i.1.1
  let n₁ := (Q.N + 1) ^ (c + 1) * (c + 1)
  let n₂ := Fintype.card (Q.triple_from_pair weighted_assignment_eval → Option (Fin Q.N) × Option (Fin Q.q)) +
    Fintype.card ((Q.triple_from_pair weighted_assignment_eval × Fin Q.q) × (Q.triple_from_pair weighted_assignment_eval → Option (Fin Q.N) × Option (Fin Q.q)))
  let len := n₁ + n₂ + Q.N
  have house_pow_le_pow_house : Q.N ^ Fintype.card (Q.triple_from_pair weighted_assignment_eval) ≤ (Q.N + 1) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h₁' : Fintype.card (Q.triple_from_pair weighted_assignment_eval → Fin Q.N) ≤ n₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact house_pow_le_pow_house.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : Fintype.card (Q.triple_from_pair weighted_assignment_eval × (Q.triple_from_pair weighted_assignment_eval → Fin Q.N)) ≤ n₁ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul house_pow_le_pow_house (by omega)
  have h₂' : Fintype.card (Q.triple_from_pair weighted_assignment_eval → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂ := Nat.le_add_right _ _
  have h₂ : Fintype.card ((Q.triple_from_pair weighted_assignment_eval × Fin Q.q) × (Q.triple_from_pair weighted_assignment_eval → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂ :=
    Nat.le_add_left _ _
  have hn₁ : n₁ ≤ len := by omega
  have hn₂ : n₂ ≤ len := by omega
  have hlen : 0 < len := lt_of_lt_of_le (by positivity) hn₁
  have : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  let A : Fin 4 → Fin len → AlgebraicClosure K := Q.system_four_vector S (fun i => i.1.2) n₁ n₂ len
  have hA : ∀ k l, A k l ∈ (algebraMap K (AlgebraicClosure K)).range :=
    Q.system_in_base_field h_intro_var_18 h_intro_var x h₁ h₁' h₂ h₂'
  let y : AlgebraicClosure K → K := Function.invFun (algebraMap K (AlgebraicClosure K))
  have hy : ∀ k l, algebraMap K _ (y (A k l)) = A k l := fun k l => Function.invFun_eq (hA k l)
  obtain ⟨R₀, R, j, hR₀, hT₀, hTR, hj, hρ⟩ := h_intro_38 K (AlgebraicClosure K)
    (Finset.univ.image x ∪ Finset.univ.image fun kl : Fin 4 × Fin len => y (A kl.1 kl.2)) T
  obtain ⟨xR, evaluation_triple, hxR, h_coord_2, hspec⟩ := hT R hTR
  have hx₀ : ∀ p, x p ∈ R₀ := fun p => hT₀ (by simp)
  have hw₀ : ∀ k l, y (A k l) ∈ R₀ := fun k l =>
    hT₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))))
  let x' : Fin Q.N → R₀ := fun p => ⟨x p, hx₀ p⟩
  let u : Fin Q.N → R₀ := fun p => if 0 < Q.wt p then x' p ^ (Q.W / (Q.wt p).toNat) else 0
  have hu : ∀ p, (u p : K) = Q.pow x p := fun p => by
    simp only [u, System.pow]; split_ifs <;> simp [x']
  have h_ring_hom_eval : ∀ {F : Type} [Field F] (f : R₀ →+* F) p, f (u p) = Q.pow (f ∘ x') p := fun f p => by
    simp only [u, System.pow]; split_ifs <;> simp
  let h_spec_map_eq : Fin 4 → Fin len → R₀ := fun k l => ⟨y (A k l), hw₀ k l⟩
  let w : Fin 5 → Fin len → R₀ := ![h_spec_map_eq 0, h_spec_map_eq 1, h_spec_map_eq 2, h_spec_map_eq 3, pad_vector_to_length u len]
  have hw0 : w 0 = h_spec_map_eq 0 := rfl
  have hw1 : w 1 = h_spec_map_eq 1 := rfl
  have exists_lift_with_decomposition : w 2 = h_spec_map_eq 2 := rfl
  have h_decomp_7 : w 3 = h_spec_map_eq 3 := rfl
  have group_morphism_eq_of_hom_eq : ∀ {R' : Type} [Zero R'] {n : ℕ} (g : Fin n → R') (h : n ≤ len) (p : Fin n),
      pad_vector_to_length g len ⟨p, lt_of_lt_of_le p.2 h⟩ = g p := fun g h p => by simp [pad_vector_to_length]
  refine ⟨R₀, x', len, w, hR₀, fun p => rfl, ?_, ?_⟩
  swap
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · show ((pad_vector_to_length u len l : R₀) : K) = 0 ∨ ∃ p, Q.pow x p = ((pad_vector_to_length u len l : R₀) : K)
        unfold pad_vector_to_length
        split_ifs with h
        · exact Or.inr ⟨_, (hu _).symm⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨p, by omega⟩, ?_⟩
        show ((pad_vector_to_length u len ⟨p, _⟩ : R₀) : K) = _
        rw [group_morphism_eq_of_hom_eq u (by omega) p, hu]
  intro L' _ _ ρ₀
  obtain ⟨ρ, h_min_le_left⟩ := hρ (AlgebraicClosure L') ((algebraMap L' (AlgebraicClosure L')).comp ρ₀)
  have key : ∀ (r : R₀) (a : R), algebraMap K (AlgebraicClosure K) r = (a : AlgebraicClosure K) →
      algebraMap L' (AlgebraicClosure L') (ρ₀ r) = ρ a := by
    intro r a h
    have : j r = a := Subtype.ext ((hj r).trans h)
    rw [← this, ← RingHom.comp_apply ρ, h_min_le_left]
    rfl
  let shifted_embedding_minus : Q.triple_from_pair weighted_assignment_eval → Fin Q.N → AlgebraicClosure L' := fun i => ρ ∘ evaluation_triple i
  obtain ⟨h_spec_result_2, h_spec_result⟩ := hspec (AlgebraicClosure L') ρ
  have h_extra_71 : ⇑(algebraMap L' (AlgebraicClosure L')) ∘ (⇑ρ₀ ∘ x') = ⇑ρ ∘ xR :=
    funext fun p => key _ _ (hxR p).symm
  have hzb : (fun i : Q.triple_from_pair weighted_assignment_eval => i.1.2) = fun i => R.val ∘ evaluation_triple i :=
    funext fun i => funext fun p => (h_coord_2 i p).symm
  have h_bound_result_3 : ∀ k l, algebraMap L' (AlgebraicClosure L') (ρ₀ (h_spec_map_eq k l)) = Q.system_four_vector S shifted_embedding_minus n₁ n₂ len k l := by
    intro k l
    have h : algebraMap K _ ((h_spec_map_eq k l : R₀) : K) = ((Q.system_four_vector S evaluation_triple n₁ n₂ len k l : R) : AlgebraicClosure K) := by
      show algebraMap K _ (y (A k l)) = _
      rw [hy]
      exact (congrArg (fun z => Q.system_four_vector S z n₁ n₂ len k l) hzb).trans
        (Q.system_commutes_with_ring_hom R.val.toRingHom S evaluation_triple n₁ n₂ len k l).symm
    exact (key _ _ h).trans (Q.system_commutes_with_ring_hom _ _ _ _ _ _ _ _)
  have existence_special_eigenvector : Q.is_cone_point (ρ₀ ∘ x') := (h_intro_var Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).1.1 (h_extra_71 ▸ h_spec_result_2)
  obtain ⟨hnum, hden, cone_satisfaction, complex_sign_to_zmod2⟩ := h_param_13 Q (AlgebraicClosure L') (Q.triple_from_pair weighted_assignment_eval) S shifted_embedding_minus (ρ ∘ xR) hQ h_spec_result_2 h_spec_result
  have kernel_nonzero : ∀ k, (∃ l, Q.system_four_vector S shifted_embedding_minus n₁ n₂ len k l ≠ 0) → ∃ l, ρ₀ (h_spec_map_eq k l) ≠ 0 := by
    rintro k ⟨l, hl⟩
    exact ⟨l, fun h => hl (by rw [← h_bound_result_3, h, map_zero])⟩
  have ht_result : ∃ t, Q.bad_locus S shifted_embedding_minus t ≠ 0 := by
    obtain ⟨t, ht⟩ := cone_satisfaction
    obtain ⟨t', h⟩ := (complex_sign_to_zmod2 ⊤).1 t
    refine ⟨t', fun h0 => ht ?_⟩
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine ⟨existence_special_eigenvector, ?_, fun O => ?_⟩
  · intro i
    fin_cases i
    · exact kernel_nonzero 0 (padded_vector_nonzero_entry h_intro_var_18 _ h₁' hn₁ hnum)
    · exact kernel_nonzero 1 (padded_vector_nonzero_entry h_intro_var_18 _ h₁ hn₁ hden)
    · exact kernel_nonzero 2 (padded_vector_nonzero_entry h_intro_var_18 _ h₂' hn₂ ht_result)
    · exact kernel_nonzero 3 (padded_vector_nonzero_entry h_intro_var_18 _ h₂ hn₂ cone_satisfaction)
    · obtain ⟨p, hp, hp0⟩ := (hQ.point L' _ existence_special_eigenvector).2.2.1 _ (hQ.point L' _ existence_special_eigenvector).1
      refine ⟨⟨p, by omega⟩, ?_⟩
      show ρ₀ (pad_vector_to_length u len ⟨p, _⟩) ≠ 0
      rw [group_morphism_eq_of_hom_eq u (by omega) p, h_ring_hom_eval, System.pow, ite_eq_left (hQ.weights.2.2 p hp)]
      exact pow_ne_zero _ hp0
  obtain ⟨O', rfl⟩ := valuation_subring_comap_exists_cone_fundamental_theory (algebraMap L' (AlgebraicClosure L')) O
  obtain ⟨hgb, hbelow, sign_to_zmod2⟩ := complex_sign_to_zmod2 O'
  have frame_derivative_formula := comap_valuation_order_iff_cone_fundamental_theory_3 (algebraMap L' (AlgebraicClosure L')) O'
  refine ⟨fun l => ?_, fun homogeneous_submodule_as_span => ⟨fun a => ?_, ?_⟩⟩
  · have h := (valuation_padded_bound_iff h_intro_var_18 O' (Q.support_constraint S shifted_embedding_minus) (Q.bad_locus S shifted_embedding_minus) 1 h₂ h₂' hn₂).2
      (fun t => by simpa using hgb t)
    obtain ⟨l', hl'⟩ := h l
    refine ⟨l', (frame_derivative_formula _ _).2 ?_⟩
    rw [h_decomp_7, exists_lift_with_decomposition, h_bound_result_3 3, h_bound_result_3 2]
    simp only [one_pow, one_mul] at hl'
    exact hl'
  all_goals
    have hs := ((h_intro_var Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).2.2 homogeneous_submodule_as_span).2.2 O'
  · rw [← hs.1 a, h_extra_71, hbelow, System.step_three, pow_mul]
    simp_rw [frame_derivative_formula, hw0, hw1, h_bound_result_3]
    have h := valuation_padded_bound_iff h_intro_var_18 O' (Q.den shifted_embedding_minus) (Q.color_count shifted_embedding_minus)
      (algebraMap L' (AlgebraicClosure L') a ^ Q.W) h₁ h₁' hn₁
    simp only [map_mul, map_pow, h_bound_result_3] at h ⊢
    exact h.symm
  · rw [← hs.2, h_extra_71, sign_to_zmod2, bounded_by_finite_family, bounded_by_finite_family]
    simp_rw [frame_derivative_formula, exists_lift_with_decomposition, h_decomp_7, h_bound_result_3]
    have h := valuation_padded_bound_iff h_intro_var_18 O' (Q.bad_locus S shifted_embedding_minus) (Q.support_constraint S shifted_embedding_minus) 1 h₂' h₂ hn₂
    simp only [one_pow, one_mul] at h
    exact h.symm

end bounded_height_framework.height_bound_conjectures_2.Cone
