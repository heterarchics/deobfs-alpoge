import Mathlib
import Proofs.nonarchimedean_matrix_bounds
import Proofs.subgroup_index_ratio
import Proofs.padic_matrix_approximation
import Proofs.valuation_ball_properties
import Proofs.valuation_proximity_bound
import Proofs.weight_decomposition_exponential

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open L (parabolic_automorphism_structure)

section h_section_32
variable {Γ : Type} [Group Γ]

theorem relative_index_bounded_by_cover (H H₀ L : Subgroup Γ) (s : Finset Γ)
    (hcov : ∀ g ∈ L, ∃ a ∈ s, a⁻¹ * g ∈ H₀) (hH : ∀ g ∈ L, ∀ g' ∈ L, g⁻¹ * g' ∈ H₀ → g⁻¹ * g' ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ s.card := by
  classical
  let f : L ⧸ H.subgroupOf L → s := fun q =>
    ⟨(hcov _ (Quotient.out q).2).choose, (hcov _ (Quotient.out q).2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have e : (hcov _ (Quotient.out q₁).2).choose = (hcov _ (Quotient.out q₂).2).choose := congrArg Subtype.val h
    have h1 := (hcov _ (Quotient.out q₁).2).choose_spec.2
    have h2 := (hcov _ (Quotient.out q₂).2).choose_spec.2
    rw [e] at h1
    have h3 : ((Quotient.out q₁ : L) : Γ)⁻¹ * (Quotient.out q₂ : L) ∈ H₀ := by
      have := H₀.mul_mem (H₀.inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 := hH _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 h3
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h4)
  haveI : Finite (L ⧸ H.subgroupOf L) := Finite.of_injective f hf
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.relIndex, Subgroup.index] using this

theorem finite_set_covered_by_finset_is_finite {X ι : Type} (A : Set X) (s : Finset ι) (F : ι → X) (h : ∀ y ∈ A, ∃ a ∈ s, F a = y) :
    A.Finite ∧ A.ncard ≤ s.card := by
  classical
  have sub : A ⊆ F '' (s : Set ι) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := h y hy
    exact ⟨a, ha, rfl⟩
  have fin : (F '' (s : Set ι)).Finite := s.finite_toSet.image F
  refine ⟨fin.subset sub, ?_⟩
  calc A.ncard ≤ (F '' (s : Set ι)).ncard := Set.ncard_le_ncard sub fin
    _ ≤ (s : Set ι).ncard := Set.ncard_image_le s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

def orbit_set_weight_decomposition_proximity {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) : Set X := {y | ∃ q ∈ Q, q • x = y}

theorem orbit_cardinality_equals_relative_index {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) :
    (orbit_set_weight_decomposition_proximity Q x).ncard = (MulAction.stabilizer Γ x).relIndex Q := by
  have e1 : MulAction.stabilizer Q x = (MulAction.stabilizer Γ x).subgroupOf Q := by
    ext q
    simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have e2 : MulAction.orbit Q x = orbit_set_weight_decomposition_proximity Q x := by
    ext y
    simp only [MulAction.mem_orbit_iff, orbit_set_weight_decomposition_proximity, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← e2, ← MulAction.index_stabilizer, e1]
  rfl

theorem bounded_separation_finset_bound {X α : Type} (P : Set α) (Y : Finset X) (φ : α → X) (hφ : ∀ k ∈ P, φ k ∈ Y)
    (R : α → α → Prop) (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, φ k = φ k' → R k k') (N : ℕ)
    (hN : ∀ k' ∈ P, ∃ T : Finset X, T.card ≤ N ∧ ∀ k ∈ P, R k k' → φ k ∈ T)
    (hY : ∀ y ∈ Y, ∃ k ∈ P, φ k = y) :
    ∃ S : Finset α, (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k') ∧ Y.card ≤ N * S.card := by
  classical
  let Ind : Finset α → Prop := fun S => (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k')
  have bound : ∀ S, Ind S → S.card ≤ Y.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn φ (fun k hk => hφ k (hS.1 k hk)) ?_
    intro k hk k' hk' h
    exact hS.2 k hk k' hk' (hsep k (hS.1 k hk) k' (hS.1 k' hk') h)
  let p : ℕ → Prop := fun m => ∃ S, Ind S ∧ S.card = m
  have p0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hc⟩ : ∃ S, Ind S ∧ S.card = Nat.findGreatest p Y.card :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) p0
  refine ⟨S, hS.1, hS.2, ?_⟩
  have cover : ∀ k ∈ P, ∃ k' ∈ S, R k k' := by
    intro k hk
    by_contra hno
    push_neg at hno
    have h_local_property : k ∉ S := fun h => hno k h (hrefl k hk)
    have hI : Ind (insert k S) := by
      refine ⟨?_, ?_⟩
      · intro k₁ h₁
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact hk
        · exact hS.1 k₁ h₁
      · intro k₁ h₁ k₂ h₂ hr
        rcases Finset.mem_insert.1 h₁ with e₁ | m₁ <;> rcases Finset.mem_insert.1 h₂ with e₂ | m₂
        · rw [e₁, e₂]
        · subst e₁; exact absurd hr (hno k₂ m₂)
        · subst e₂; exact absurd (hsymm k₁ (hS.1 k₁ m₁) k₂ hk hr) (hno k₁ m₁)
        · exact hS.2 k₁ m₁ k₂ m₂ hr
    have h1 : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem h_local_property
    have h2 : S.card + 1 ≤ Nat.findGreatest p Y.card := by
      apply Nat.le_findGreatest
      · rw [← h1]; exact bound _ hI
      · exact ⟨_, hI, h1⟩
    rw [← hc] at h2
    omega
  let T : α → Finset X := fun k' => if h : k' ∈ P then (hN k' h).choose else ∅
  have hT : ∀ k' ∈ S, (T k').card ≤ N := by
    intro k' hk'
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.1
  have sub : Y ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hY y hy
    obtain ⟨k', hk', hr⟩ := cover k hk
    refine Finset.mem_biUnion.2 ⟨k', hk', ?_⟩
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.2 k hk hr
  calc Y.card ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ k' ∈ S, (T k').card := Finset.card_biUnion_le
    _ ≤ ∑ card_sum_eq ∈ S, N := Finset.sum_le_sum hT
    _ = N * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem partition_cardinality_sum {X : Type} [DecidableEq X] (W : Finset X) (O : X → Finset X) (hO : ∀ y ∈ W, y ∈ O y ∧ O y ⊆ W)
    (hdis : ∀ y ∈ W, ∀ y' ∈ W, O y = O y' ∨ Disjoint (O y) (O y')) :
    ∑ o ∈ W.image O, o.card = W.card := by
  have e : (W.image O).biUnion id = W := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨o, ⟨y', hy', rfl⟩, hy⟩
      exact (hO y' hy').2 hy
    · intro hy
      exact ⟨O y, ⟨y, hy, rfl⟩, (hO y hy).1⟩
  rw [← Finset.card_biUnion]
  · exact congrArg Finset.card e
  · intro o₁ h₁ o₂ h₂ kernel_nonzero
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hdis y₁ hy₁ y₂ hy₂ with h | h
    · exact absurd h kernel_nonzero
    · exact h

end h_section_32

section section_start_29
open Matrix

theorem inv_l_pow_le_norm_three_in_l_adic {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ l_ne_one)).trans h2

theorem l_eq_three_implies_beta_positive {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] {c β : ℕ} (h : base_change_data L (p_adic_val l) c ((l : ℝ) ^ β)) :
    l = 3 → 0 < β := by
  intro hl
  subst hl
  rcases Nat.eq_zero_or_pos β with h0 | h0
  · exfalso
    subst h0
    obtain ⟨hc, h1⟩ := h
    have h_det_eq_3 : (transpose_relation L ℚ_[3]).det =
        Int.castRingHom ℚ_[3] ((Matrix.of fun i j => (L.c i * L.c j).trace : Matrix (Fin n) (Fin n) ℤ).det) := by
      rw [RingHom.map_det]
      congr 1
    have hd : ‖(transpose_relation L ℚ_[3]).det‖ ≤ 1 := by
      rw [h_det_eq_3]
      exact Padic.norm_int_le_one _
    have h_forall_k_j : ((3 : ℕ) : ℤ) ^ 1 ∣ (((2 * c).factorial : ℕ) : ℤ) := by
      rw [pow_one]
      exact_mod_cast Nat.dvd_factorial (by norm_num) (by omega : 3 ≤ 2 * c)
    have hf := (Padic.norm_int_le_pow_iff_dvd (p := 3) (((2 * c).factorial : ℕ) : ℤ) 1).2 h_forall_k_j
    have hf' : ‖(((2 * c).factorial : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa using hf
    have boolean_component_weight : (p_adic_val 3).ν (((2 * c).factorial : ℚ_[3]) * (transpose_relation L ℚ_[3]).det) ≤ (3 : ℝ)⁻¹ := by
      show ‖(((2 * c).factorial : ℚ_[3]) * (transpose_relation L ℚ_[3]).det)‖ ≤ (3 : ℝ)⁻¹
      rw [norm_mul]
      calc _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul hf' hd (norm_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have : (1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
      have h_coeff_eq_15 : (1 : ℝ) ≤ (p_adic_val 3).ν (((2 * c).factorial : ℚ_[3]) * (transpose_relation L ℚ_[3]).det) := by
        simpa using h1
      exact h_coeff_eq_15.trans boolean_component_weight
    norm_num at this
  · exact h0

theorem matrix_val_bound_monotone {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : lifting_condition_integrality_embedding_bounded v r A) (hr : r ≤ r') : lifting_condition_integrality_embedding_bounded v r' A := fun i j => (h i j).trans hr

theorem vector_val_bound_monotone {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {x : vec_2 n K}
    (h : OpSubgroupStructure v r x) (hr : r ≤ r') : OpSubgroupStructure v r' x := fun i => (h i).trans hr

theorem vector_val_bound_neg {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x : vec_2 n K}
    (h : OpSubgroupStructure v r x) : OpSubgroupStructure v r (-x) := fun i => by rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i

theorem vector_val_bound_sub {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x y : vec_2 n K}
    (h : OpSubgroupStructure v r x) (h' : OpSubgroupStructure v r y) : OpSubgroupStructure v r (x - y) := by
  rw [sub_eq_add_neg]; exact h.add (vector_val_bound_neg h')

theorem matrix_val_bound_sub {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {A B : Matrix (Fin n) (Fin n) K}
    (h : lifting_condition_integrality_embedding_bounded v r A) (h' : lifting_condition_integrality_embedding_bounded v r B) : lifting_condition_integrality_embedding_bounded v r (A - B) := fun i => vector_val_bound_sub (h i) (h' i)

theorem zero_vector_val_bound {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} (hr : 0 ≤ r) : OpSubgroupStructure v r (0 : vec_2 n K) :=
  fun i => by rw [Pi.zero_apply, map_zero]; exact hr

theorem l_function_monotone_in_abs {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    bounded_kernel_set L (p_adic_val l) r ≤ bounded_kernel_set L (p_adic_val l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨bound_iterated, k_leq_R_bound⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, matrix_val_bound_monotone a2 h⟩, ⟨bound_iterated, matrix_val_bound_monotone k_leq_R_bound h⟩⟩⟩

theorem l_function_monotone_in_abs_with_vector {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] (h' : vec_2 n ℚ_[l]) {r r' : ℝ} (h : |r| ≤ |r'|) :
    peirce_condition L (p_adic_val l) h' r ≤ peirce_condition L (p_adic_val l) h' r' := by
  intro g hg
  obtain ⟨⟨a1, a2⟩, ⟨bound_iterated, k_leq_R_bound⟩⟩ := (Submonoid.mem_units_iff _ _).1 hg
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x m s p q => ?_⟩, ⟨bound_iterated, fun i x m s p q => ?_⟩⟩
  · obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := a2 i x m s p q
    exact ⟨y, one_le_y_x, y2, vector_val_bound_monotone h_zero_set_cover (mul_le_mul_of_nonneg_right h p)⟩
  · obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := k_leq_R_bound i x m s p q
    exact ⟨y, one_le_y_x, y2, vector_val_bound_monotone h_zero_set_cover (mul_le_mul_of_nonneg_right h p)⟩

theorem commuting_g_preserves_lattice_coset {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] {g : sq_matrix n K} {h : vec_2 n K}
    (hc : g * ad L K h = ad L K h * g) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hw : ∀ j, ∀ y ∈ wt L h j, g *ᵥ y ∈ wt L h j := by
    intro j y hy
    rw [wt, Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  intro x hx
  have : lo L h i ≤ (lo L h i).comap g.mulVecLin := by
    refine iSup₂_le fun j hj => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) (hw j y hy)
  exact this hx

theorem fixing_g_preserves_lattice_coset {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] {g : sq_matrix n K} (hg : parabolic_automorphism_structure L g) {h : vec_2 n K}
    (hh : g *ᵥ h = h) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hc : g * ad L K h = ad L K h * g := by
    have := hg h
    rwa [hh] at this
  exact commuting_g_preserves_lattice_coset L hc i

theorem unitary_g_in_lattice_set {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] (h : vec_2 n ℚ_[l]) (r : ℝ)
    (g : degree_bound_transfer n l) (hG : g ∈ G L ℚ_[l]) (hf : g ∈ of_lb_and h) (i_two_ge_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 g.1) (inv_gamma_mul_eq_one : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (g⁻¹).1) :
    g ∈ peirce_condition L (p_adic_val l) h r := by
  obtain ⟨hH, _⟩ := Subgroup.mem_inf.1 hG
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hH
  obtain ⟨f1, f2⟩ := (Submonoid.mem_units_iff _ _).1 hf
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨i_two_ge_one, fun i x m s p q => ?_⟩, ⟨inv_gamma_mul_eq_one, fun i x m s p q => ?_⟩⟩
  · refine ⟨g.1 *ᵥ x, fixing_g_preserves_lattice_coset L h1 f1 i x m, ?_, ?_⟩
    · simpa using i_two_ge_one.fin_enum_to_poly_ring q zero_le_one p
    · rw [sub_self]; exact zero_vector_val_bound (by positivity)
  · refine ⟨(g⁻¹).1 *ᵥ x, fixing_g_preserves_lattice_coset L h2 f2 i x m, ?_, ?_⟩
    · simpa using inv_gamma_mul_eq_one.fin_enum_to_poly_ring q zero_le_one p
    · rw [sub_self]; exact zero_vector_val_bound (by positivity)

theorem centralizer_subset_antitone {n : ℕ} {K : Type} [Field K] {S T : Set (sq_matrix n K)} (hST : T ⊆ S) {g : GL (Fin n) K}
    (hg : g ∈ monotone_sub S) : g ∈ monotone_sub T := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hg
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST a, Submonoid.centralizer_le hST b⟩

theorem centralizer_union_of_singletons {n : ℕ} {K : Type} [Field K] {p q : sq_matrix n K} {g : GL (Fin n) K}
    (hp : g ∈ monotone_sub {p}) (hq : g ∈ monotone_sub {q}) : g ∈ monotone_sub {p, q} := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hp
  obtain ⟨c, d⟩ := (Submonoid.mem_units_iff _ _).1 hq
  rw [Submonoid.mem_centralizer_iff] at a b c d
  refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩ <;> rw [Submonoid.mem_centralizer_iff] <;> intro z hz <;>
    rcases hz with rfl | rfl
  · exact a _ rfl
  · exact c _ rfl
  · exact b _ rfl
  · exact d _ rfl

theorem member_properties_weight_decomposition_proximity {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] {g : degree_bound_transfer n l} (hg : g ∈ base_case_prop L l) :
    g ∈ G L ℚ_[l] ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 g.1 ∧ lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (g⁻¹).1 := by
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, _⟩, ⟨bound_iterated, _⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact ⟨hG, a1, bound_iterated⟩

theorem g_in_G_over_l_adic {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] {r : ℝ} {g : degree_bound_transfer n l} (hg : g ∈ bounded_kernel_set L (p_adic_val l) r) :
    g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hg).1

variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}

theorem P_C_le_K_prime (d : bounded_valuation_data L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) : d.P C ≤ d.K' := by
  have hβ := l_eq_three_implies_beta_positive L d.ok.1
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  intro g hg
  obtain ⟨h1, h_mem_inf_2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
  obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
  obtain ⟨hKr, _⟩ := Subgroup.mem_inf.1 h3
  refine Subgroup.mem_inf.2 ⟨l_function_monotone_in_abs L ?_ hKr, l_function_monotone_in_abs_with_vector L _ ?_ h_mem_inf_2⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_l_pow_le_norm_three_in_l_adic _ fun h => Nat.mul_pos (by omega) (hβ h)
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ l_ne_one (by omega))

theorem l_pow_m_inv_le_K_prime (d : bounded_valuation_data L l c a β B δ w t) (m : ℕ) (hm : a ≤ m) :
    bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ m)⁻¹ ≤ d.K' := by
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have ha := d.ok.2
  have submonoid_element_is_nonsingular : |((l : ℝ) ^ m)⁻¹| ≤ |((l : ℝ) ^ a)⁻¹| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ l_ne_one hm)
  intro g hg
  refine Subgroup.mem_inf.2 ⟨l_function_monotone_in_abs L ?_ hg, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_l_pow_le_norm_three_in_l_adic _ fun _ => by omega
  · obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨⟨a1, a2⟩, ⟨bound_iterated, k_leq_R_bound⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
    refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x max_bound_bounded_arithmetic_instances_3_2 s p q => ⟨x, max_bound_bounded_arithmetic_instances_3_2, q, ?_⟩⟩, ⟨bound_iterated, fun i x max_bound_bounded_arithmetic_instances_3_2 s p q => ⟨x, max_bound_bounded_arithmetic_instances_3_2, q, ?_⟩⟩⟩
    · have := a2.fin_enum_to_poly_ring q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact vector_val_bound_monotone this (mul_le_mul_of_nonneg_right submonoid_element_is_nonsingular p)
    · have := k_leq_R_bound.fin_enum_to_poly_ring q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact vector_val_bound_monotone this (mul_le_mul_of_nonneg_right submonoid_element_is_nonsingular p)

theorem k_in_P_C (d : bounded_valuation_data L l c a β B δ w t) (hB : B) (C : ℕ) (k : degree_bound_transfer n l) (k_at_least_three : k ∈ base_case_prop L l)
    (orthogonality_condition : k ∈ monotone_sub {δ.1, w.1}) (h_ker_finrank_eq : k ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹) : k ∈ d.P C := by
  obtain ⟨h_alg_map_mem, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L k_at_least_three
  have hd : k ∈ monotone_sub {δ.1} := centralizer_subset_antitone (by simp) orthogonality_condition
  have hw : k ∈ monotone_sub {w.1} := centralizer_subset_antitone (by simp) orthogonality_condition
  obtain ⟨_, exists_lift_with_decomposition, h_decomp_5⟩ := d.ww.2.2 k h_alg_map_mem
  obtain ⟨paired_weight_bracket_h_e_op_o, lift_decomposition_mem⟩ := Subgroup.mem_inf.1 (exists_lift_with_decomposition hd)
  have he : k ∈ monotone_sub {d.e} := h_decomp_5 hB (Subgroup.mem_inf.2 ⟨hw, paired_weight_bracket_h_e_op_o⟩)
  have hx : d.x - d.e *ᵥ d.x = 0 := by rw [(d.ty.1.two hB).1, sub_self]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2
    ⟨h_ker_finrank_eq, centralizer_union_of_singletons he hw⟩, ?_⟩, unitary_g_in_lattice_set L _ _ k h_alg_map_mem paired_weight_bracket_h_e_op_o i_two_ge_one inv_gamma_mul_eq_one⟩, unitary_g_in_lattice_set L _ _ k h_alg_map_mem lift_decomposition_mem i_two_ge_one inv_gamma_mul_eq_one⟩
  rw [hx]
  exact (Submonoid.mem_units_iff _ _).2 ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩

end section_start_29

section h_section_77
open Matrix

theorem matrix_eq_of_vec_mul_eq_weight_decomposition_proximity {n : ℕ} {K : Type} [Field K] {A B : sq_matrix n K} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using h u)

theorem ad_sub {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] (x y : vec_2 n K) :
    ad L K (x - y) = ad L K x - ad L K y := by
  simp only [ad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem ad_zero_weight_decomposition_proximity {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] : ad L K (0 : vec_2 n K) = 0 := by
  simp [ad]

theorem ad_smul_weight_decomposition_proximity {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] {z : sq_matrix n K} (hz : z ∈ exists_commute L K) (y : vec_2 n K) :
    ad L K (z *ᵥ y) = z * ad L K y := by
  apply matrix_eq_of_vec_mul_eq_weight_decomposition_proximity
  intro u
  calc ad L K (z *ᵥ y) *ᵥ u = -(ad L K u *ᵥ (z *ᵥ y)) := almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie (L := L) _ _
    _ = -((ad L K u * z) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = -((z * ad L K u) *ᵥ y) := by rw [hz u]
    _ = -(z *ᵥ (ad L K u *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
    _ = -(z *ᵥ (-(ad L K y *ᵥ u))) := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie (L := L) u y]
    _ = (z * ad L K y) *ᵥ u := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem wt_lo_disjoint {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] (h : vec_2 n ℚ_[l]) {i : ℤ} (hi : i < 0) :
    Disjoint (wt L h 0) (lo L h i) := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L ℚ_[l] h).mulVecLin
  have d0 := ind.disjoint_biSup (x := (0 : ℚ_[l])) (y := {μ | μ ≠ 0}) (by simp)
  have e0 : wt L h 0 = Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin (0 : ℚ_[l]) := by
    simp [wt]
  rw [e0]
  refine d0.mono_right (iSup₂_le fun j hj => ?_)
  have hj0 : ((j : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℚ_[l] | μ ≠ 0}) => Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin μ) _ hj0

theorem g_z_commutes {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K)
    {z : sq_matrix n K} (hz : z ∈ exists_commute L K) : g.1 * z = z * g.1 ∧ (g⁻¹).1 * z = z * (g⁻¹).1 := by
  obtain ⟨_, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hc
  rw [Submonoid.mem_centralizer_iff] at a b
  exact ⟨(a z hz).symm, (b z hz).symm⟩

variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : degree_bound_transfer n l}

theorem ad_idempotent_relations (d : bounded_valuation_data L l c a β B δ w t) :
    ad L ℚ_[l] d.x * (1 - d.e₁) = 0 ∧ ad L ℚ_[l] d.h' * d.e₁ = 0 ∧ d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := by
  obtain ⟨ce, exp_decay_factor, _, ex, paired_weight_bracket_h_e_o⟩ := d.cut
  have c1 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
    conv_lhs => rw [← ex]
    exact ad_smul_weight_decomposition_proximity L ce _
  have c2 : d.e₁ * ad L ℚ_[l] d.h' = 0 := by
    rw [← ad_smul_weight_decomposition_proximity L ce, paired_weight_bracket_h_e_o, ad_zero_weight_decomposition_proximity]
  refine ⟨?_, ?_, ce _⟩
  · rw [c1, ce, mul_assoc, mul_sub, mul_one, exp_decay_factor, sub_self, mul_zero]
  · rw [← ce, c2]

theorem t_fixes_1_minus_e1 (d : bounded_valuation_data L l c a β B δ w t) (hB : B) :
    t.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (t⁻¹).1 * (1 - d.e₁) = 1 - d.e₁ := by
  have h1 : t.1 * (1 - d.e₁) = 1 - d.e₁ := by
    apply matrix_eq_of_vec_mul_eq_weight_decomposition_proximity
    intro u
    rw [← Matrix.mulVec_mulVec, show (t : sq_matrix n ℚ_[l]) = d.t₀.1 from congrArg Units.val (d.tt.2.1 hB)]
    have hw : (1 - d.e₁) *ᵥ u ∈ wt L d.x 0 := by
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, (ad_idempotent_relations d).1, Matrix.zero_mulVec]
    rw [d.tt.2.2 0 _ hw]
    simp
  refine ⟨h1, ?_⟩
  calc (t⁻¹).1 * (1 - d.e₁) = (t⁻¹).1 * (t.1 * (1 - d.e₁)) := by rw [h1]
    _ = 1 - d.e₁ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem approximation_transfer_weight_decomposition_proximity (d : bounded_valuation_data L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) (q p : sq_matrix n ℚ_[l])
    (hpe : p * d.e₁ = d.e₁ * p) (hpq : p * (1 - d.e₁) = q * (1 - d.e₁)) (hp1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 p)
    (hq : ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → OpSubgroupStructure (p_adic_val l) s x →
      ∃ y ∈ lo L d.h' i, OpSubgroupStructure (p_adic_val l) s y ∧ OpSubgroupStructure (p_adic_val l) (|((l : ℝ) ^ (a + C * β))⁻¹| * s) (q *ᵥ x - y)) :
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → OpSubgroupStructure (p_adic_val l) s x →
      ∃ y ∈ lo L d.h' i, OpSubgroupStructure (p_adic_val l) s y ∧ OpSubgroupStructure (p_adic_val l) (|((l : ℝ) ^ a)⁻¹| * s) (p *ᵥ x - y) := by
  intro i x hx s hs hxs
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  obtain ⟨_, idempotent_relation, ce⟩ := ad_idempotent_relations d
  have A_succ2_E1 : lifting_condition_integrality_embedding_bounded (p_adic_val l) ((l : ℝ) ^ β) (1 - d.e₁) := matrix_val_bound_sub (matrix_val_bound_monotone identity_matrix_degree_zero (one_le_pow₀ l_ne_one)) d.extract_witness_from_existential_bounded_field_degree_framework.2.2.1
  have c1 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hx₁ : (1 - d.e₁) *ᵥ x ∈ lo L d.h' i := commuting_g_preserves_lattice_coset L c1 i x hx
  have h_growth_params_5 : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β * s) ((1 - d.e₁) *ᵥ x) := A_succ2_E1.fin_enum_to_poly_ring hxs (by positivity) hs
  obtain ⟨y₁, hy₁, _, h_y_bound⟩ := hq i _ hx₁ _ (by positivity) h_growth_params_5
  have key : |((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s) ≤ ((l : ℝ) ^ a)⁻¹ * s := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [pow_add, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ l_ne_one (by nlinarith)
  have hq₁ : q *ᵥ ((1 - d.e₁) *ᵥ x) = p *ᵥ x - d.e₁ *ᵥ (p *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hpq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpe]
  refine ⟨p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁), ?_, ?_, ?_⟩
  · have e : p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁) = d.e₁ *ᵥ (p *ᵥ x) + y₁ := by
      rw [hq₁]; abel
    rw [e]
    refine add_mem ?_ hy₁
    have w_is_grade_zero : ∀ z, d.e₁ *ᵥ z ∈ wt L d.h' 0 := by
      intro z
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, idempotent_relation, Matrix.zero_mulVec]
    by_cases hi : 0 ≤ i
    · exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L d.h' j) 0 hi) (w_is_grade_zero _)
    · have m1 : d.e₁ *ᵥ x ∈ lo L d.h' i := commuting_g_preserves_lattice_coset L ce i x hx
      have h0 : d.e₁ *ᵥ x = 0 :=
        (Submodule.disjoint_def.1 (wt_lo_disjoint L d.h' (by omega : i < 0))) _ (w_is_grade_zero x) m1
      have : d.e₁ *ᵥ (p *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hpe, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [this]
      exact zero_mem _
  · refine vector_val_bound_sub (by simpa using hp1.fin_enum_to_poly_ring hxs zero_le_one hs) (vector_val_bound_monotone h_y_bound (key.trans ?_))
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ l_ne_one))
  · rw [sub_sub_cancel]
    refine vector_val_bound_monotone h_y_bound (key.trans ?_)
    rw [abs_of_nonneg (by positivity)]

theorem conjugate_q_in_K_prime (d : bounded_valuation_data L l c a β B δ w t) (hB : B) (C : ℕ) (hC : 1 ≤ C) (q : degree_bound_transfer n l) (hq : q ∈ d.P C)
    (h3 : t⁻¹ * q * t ∈ base_case_prop L l) : t⁻¹ * q * t ∈ d.K' := by
  obtain ⟨h_left_inverse, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L h3
  have g_le_t : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 d.tt.1).1
  obtain ⟨h1, h_eta_3⟩ := Subgroup.mem_inf.1 hq
  have group_decomp_witness : q ∈ G L ℚ_[l] := by
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h_g3_fixed, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨h4, _⟩ := Subgroup.mem_inf.1 h_g3_fixed
    exact g_in_G_over_l_adic L h4
  obtain ⟨⟨_, pm_identity⟩, ⟨_, ev_negation_identity⟩⟩ := (Submonoid.mem_units_iff _ _).1 h_eta_3
  obtain ⟨h_fixes_2, fixes_result⟩ := t_fixes_1_minus_e1 d hB
  obtain ⟨g_commutes, g_commutes_2⟩ := g_z_commutes L group_decomp_witness d.cut.1
  obtain ⟨valuation_bound_5, valuation_bound_for_adjoin_extension⟩ := g_z_commutes L h_left_inverse d.cut.1
  have mapped_G_satisfies_condition : ∀ M : sq_matrix n ℚ_[l], M * d.e₁ = d.e₁ * M → M * (1 - d.e₁) = (1 - d.e₁) * M := by
    intro M hM
    rw [mul_sub, sub_mul, mul_one, one_mul, hM]
  refine Subgroup.mem_inf.2 ⟨h3, (Submonoid.mem_units_iff _ _).2 ⟨⟨i_two_ge_one, ?_⟩, ⟨inv_gamma_mul_eq_one, ?_⟩⟩⟩
  · refine approximation_transfer_weight_decomposition_proximity d C hC q.1 _ valuation_bound_5 ?_ i_two_ge_one pm_identity
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_fixes_2, mul_assoc, mapped_G_satisfies_condition _ g_commutes, ← mul_assoc, fixes_result]
  · have e : (t⁻¹ * q * t)⁻¹ = t⁻¹ * q⁻¹ * t := by group
    rw [e] at inv_gamma_mul_eq_one valuation_bound_for_adjoin_extension ⊢
    refine approximation_transfer_weight_decomposition_proximity d C hC (q⁻¹).1 _ valuation_bound_for_adjoin_extension ?_ inv_gamma_mul_eq_one ev_negation_identity
    rw [Units.val_mul, Units.val_mul, mul_assoc, h_fixes_2, mul_assoc, mapped_G_satisfies_condition _ g_commutes_2, ← mul_assoc, fixes_result]

end h_section_77

section section_name_20
open Matrix

theorem bounded_matrix_product {n : ℕ} (L : structure_alt_jac n) {l : ℕ} [Fact l.Prime] (x : vec_2 n ℚ_[l]) (hx : bounded_representation_data L 2 x)
    (M : sq_matrix n ℚ_[l]) (lam : ℤ → ℚ_[l]) (hM : ∀ i, ∀ y ∈ wt L x i, M *ᵥ y = lam i • y)
    (π : ℤ → sq_matrix n ℚ_[l])
    (hπ : ∀ i j, ∀ y ∈ wt L x j, (j ∈ ({i} : Set ℤ) → π i *ᵥ y = y) ∧ (j ∉ ({i} : Set ℤ) → π i *ᵥ y = 0))
    (R B₀ : ℝ) (hR : ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ‖lam i‖ ≤ R) (hB : ∀ i, lifting_condition_integrality_embedding_bounded (p_adic_val l) B₀ (π i))
    (r_nonneg : 0 ≤ R) (hB0 : 0 ≤ B₀) : lifting_condition_integrality_embedding_bounded (p_adic_val l) (R * B₀) M := by
  have hx' : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x i) = ⊤ := hx
  let T : sq_matrix n ℚ_[l] := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i
  have hT : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∀ y ∈ wt L x j, T *ᵥ y = lam j • y := by
    intro j hj y hy
    simp only [T, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_eq_single j]
    · rw [(hπ j j y hy).1 rfl]
    · intro i _ hij
      rw [(hπ i j y hy).2 (by simpa using fun h => hij h.symm), smul_zero]
    · intro hj'
      exfalso
      apply hj'
      simp only [Set.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      push_cast at hj
      omega
  have key : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x j ≤ LinearMap.ker (M.mulVecLin - T.mulVecLin) := by
    intro j hj y hy
    simp [LinearMap.mem_ker, hM j y hy, hT j hj y hy]
  have hle := iSup₂_le key
  rw [hx'] at hle
  have cubic_diophantine_bound_for_helper_fn : M = T := matrix_eq_of_vec_mul_eq_weight_decomposition_proximity fun y => by
    have := hle (Submodule.mem_top (x := y))
    simpa [LinearMap.mem_ker, sub_eq_zero] using this
  rw [cubic_diophantine_bound_for_helper_fn]
  intro p q
  show (p_adic_val l).ν ((∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i) p q) ≤ R * B₀
  rw [Matrix.sum_apply]
  refine sum_bounded_by _ (mul_nonneg r_nonneg hB0) fun i hi => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact mul_le_mul (hR i h1 h2) (hB i p q) (AbsoluteValue.nonneg _ _) r_nonneg

theorem inverse_eigenvalue {n : ℕ} {K : Type} [Field K] {M : GL (Fin n) K} {y : vec_2 n K} {lam : K} (is_homogeneous_2 : lam ≠ 0)
    (h : M.1 *ᵥ y = lam • y) : (M⁻¹).1 *ᵥ y = lam⁻¹ • y := by
  have e : (M⁻¹).1 *ᵥ (M.1 *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc (M⁻¹).1 *ᵥ y = lam⁻¹ • (lam • ((M⁻¹).1 *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ is_homogeneous_2, one_smul]
    _ = lam⁻¹ • y := by rw [e]

theorem exists_uniform_conjugation_bound (h_axiom_set : axiom_set_for_main_theorem) (c : ℕ) : ∃ shifted_distance_log_sum_bound : ℕ, ∀ (n : ℕ) (L : structure_alt_jac n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : degree_bound_transfer n l) (d : bounded_valuation_data L l c a β B δ w t), B → shift_le_out (p_adic_val l) ((l : ℝ) ^ (2 * a + shifted_distance_log_sum_bound * β)) t := by
  obtain ⟨shifted_distance_log_sum_bound, hG⟩ := h_axiom_set c
  refine ⟨shifted_distance_log_sum_bound, fun n L l _ a β B δ w t d hB => ?_⟩
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have norm_inv_two_complex_le_one : 2 ≤ c := by have := d.ok.1.1; omega
  have holo_deriv_eq := hG n L ℚ_[l] (p_adic_val l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : bounded_representation_data L 2 d.x := d.ty.1.level_c_preservation.2.1
  have hxc : bounded_representation_data L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : OpSubgroupStructure (p_adic_val l) ((l : ℝ) ^ β) d.x := d.extract_witness_from_existential_bounded_field_degree_framework.1 d.x (by simp)
  choose π _ h_lift_injective hπ using fun i : ℤ => holo_deriv_eq d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound := by positivity
  have r_nonneg : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + shifted_distance_log_sum_bound * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ shifted_distance_log_sum_bound := by
    rw [← pow_mul, ← pow_add, mul_comm β shifted_distance_log_sum_bound]
  rw [d.tt.2.1 hB, e2]
  refine ⟨bounded_matrix_product L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ h_lift_injective r_nonneg hB0,
    bounded_matrix_product L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ h_lift_injective r_nonneg hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ l_ne_one (by push_cast; nlinarith)
  · intro i y hy
    exact inverse_eigenvalue (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ l_ne_one (by push_cast; nlinarith)

end section_name_20

section section_name_19
open Matrix

theorem hu_implies_membership_in_special_group {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K) {c : ℕ}
    {V : Submodule K (vec_2 n K)} {h : vec_2 n K} {r : ℝ} {u : GL (Fin n) K} (hu : submodule_extension_structure L v c V h r u) : u ∈ unipotent_radical_subgroup L K := by
  obtain ⟨s, _, rfl, hs⟩ := hu
  refine (unipotent_radical_subgroup L K).list_prod_mem fun g hg => Subgroup.subset_closure ?_
  obtain ⟨y, _, _, hy⟩ := hs g hg
  exact ⟨y, hy⟩

theorem conjugation_preserves_special_group {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K]
    (hE : ∀ y g (k : GL (Fin n) K), root_system_parameters L y g → parabolic_automorphism_structure L k.1 → root_system_parameters L (k.1 *ᵥ y) (k * g * k⁻¹))
    (m : GL (Fin n) K) (hm : parabolic_automorphism_structure L m.1) : ∀ g ∈ unipotent_radical_subgroup L K, m * g * m⁻¹ ∈ unipotent_radical_subgroup L K := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hx
    exact Subgroup.subset_closure ⟨_, hE y x m hy hm⟩
  | one => simp only [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem G_element_satisfies {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) : parabolic_automorphism_structure L g.1 :=
  ((Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hg).1).1

end section_name_19

section section_scope_14
variable {Γ : Type} [Group Γ]

theorem relIndex_meet_eq_right (A cartan_matrix_condition L : Subgroup Γ) (hL : L ≤ A) : (A ⊓ cartan_matrix_condition).relIndex L = cartan_matrix_condition.relIndex L := by
  rw [← Subgroup.relIndex_inf_mul_relIndex A cartan_matrix_condition L, Subgroup.relIndex_eq_one.2 (inf_le_right.trans hL), one_mul]

theorem orbit_equivalence_transitive {X : Type} [MulAction Γ X] (Q : Subgroup Γ) {y z : X} (h : z ∈ orbit_set_weight_decomposition_proximity Q y) :
    ∀ w, w ∈ orbit_set_weight_decomposition_proximity Q z ↔ w ∈ orbit_set_weight_decomposition_proximity Q y := by
  obtain ⟨q, hq, rfl⟩ := h
  intro w
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q, Q.mul_mem hq' hq, by rw [mul_smul]⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by rw [mul_smul, inv_smul_smul]⟩

theorem element_in_own_orbit {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (y : X) : y ∈ orbit_set_weight_decomposition_proximity Q y :=
  ⟨1, Q.one_mem, one_smul _ _⟩

theorem main_counting_bound_weight_decomposition_proximity (H base_case_prop definable_by_bounded_degree_polynomials h_subgroup P h_subgroup_2 : Subgroup Γ) (t : Γ) (good_function_structure_probabilistic_independence_bounds : Γ → Prop) (R : Γ → Γ → Prop)
    (A efficient_domain_existence m_def_7 bilinear_trace_bound height_bound_implications : ℕ) (hA : 0 < A)
    (hHK : H ≤ base_case_prop) (h_height_bound_23 : P ≤ H) (t_le_z : t ∈ definable_by_bounded_degree_polynomials) (main_result_component : h_subgroup ≤ base_case_prop) (h_le_definable : h_subgroup ≤ definable_by_bounded_degree_polynomials)
    (h_val_bound : ∀ g ∈ base_case_prop, g ∈ definable_by_bounded_degree_polynomials → g ∈ h_subgroup)
    (h_frobenius_defect_eq : ∀ k ∈ P, ∃ m ∈ h_subgroup, ∃ u, good_function_structure_probabilistic_independence_bounds u ∧ (m * u * t)⁻¹ * (k * t) ∈ H)
    (hgu : ∀ u, good_function_structure_probabilistic_independence_bounds u → u ∈ h_subgroup_2) (hconj : ∀ m ∈ h_subgroup, ∀ g ∈ h_subgroup_2, m * g * m⁻¹ ∈ h_subgroup_2)
    (h_decreasing_seq_3 : ∀ u, good_function_structure_probabilistic_independence_bounds u →
      A ≤ efficient_domain_existence * base_case_prop.relIndex (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ∧
      (h_subgroup.map (MulAut.conj t).toMonoidHom).relIndex (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ≤ m_def_7)
    (h_submodule_2 : ∀ S : Subgroup Γ, S ≤ definable_by_bounded_degree_polynomials → h_subgroup.relIndex S ≠ 0 → S.relIndex h_subgroup ≠ 0 →
      S.relIndex (h_subgroup.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_subgroup.map (MulAut.conj t).toMonoidHom) * h_subgroup.relIndex S =
        S.relIndex h_subgroup * (h_subgroup.map (MulAut.conj t).toMonoidHom).relIndex S)
    (Y : Finset (Γ ⧸ H)) (hY : ∀ y, y ∈ Y ↔ ∃ k ∈ P, ((k * t : Γ) : Γ ⧸ H) = y)
    (existence_bound_nat_param : Finset Γ) (h_card_le_bound_2 : existence_bound_nat_param.card ≤ bilinear_trace_bound) (h_matroid_closure : ∀ a ∈ existence_bound_nat_param, a ∈ h_subgroup) (h_coverage_by_main_chain : ∀ m ∈ h_subgroup, ∃ a ∈ existence_bound_nat_param, a⁻¹ * m ∈ P)
    (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, ((k * t : Γ) : Γ ⧸ H) = ((k' * t : Γ) : Γ ⧸ H) → R k k')
    (hN1 : ∀ k' ∈ P, ∃ T : Finset (Γ ⧸ H), T.card ≤ height_bound_implications ∧ ∀ k ∈ P, R k k' → ((k * t : Γ) : Γ ⧸ H) ∈ T)
    (exists_integer_valued_element_sharing_kernel : ∀ k ∈ P, ∃ g ∈ h_subgroup_2, t⁻¹ * g * k * t ∈ H) :
    ∃ V : Finset (Γ ⧸ H), ∃ S : Finset Γ, (∀ k ∈ h_subgroup, ∀ o ∈ V, k • o ∈ V) ∧
      (∀ k ∈ P, ∃ z ∈ definable_by_bounded_degree_polynomials, ((z⁻¹ * k * t : Γ) : Γ ⧸ H) ∈ V ∧ ∃ g ∈ h_subgroup_2, z⁻¹ * g * k * t ∈ base_case_prop) ∧
      (∀ k ∈ S, k ∈ P ∧ (∃ g ∈ h_subgroup_2, t⁻¹ * g * k * t ∈ H) ∧ ∀ k' ∈ S, R k k' → k = k') ∧
      V.card * A ≤ efficient_domain_existence * m_def_7 * bilinear_trace_bound * height_bound_implications * S.card := by
  classical
  obtain ⟨S, hSP, max_indep_prop, norm_imag_bound⟩ := bounded_separation_finset_bound (P : Set Γ) Y (fun k => ((k * t : Γ) : Γ ⧸ H))
    (fun k hk => (hY _).2 ⟨k, hk, rfl⟩) R hrefl hsymm hsep height_bound_implications hN1 (fun y hy => (hY y).1 hy)
  let W : Finset (Γ ⧸ H) := (existence_bound_nat_param ×ˢ Y).image (fun p => p.1 • p.2)
  have w_continuous_on : W.card ≤ bilinear_trace_bound * Y.card := by
    calc W.card ≤ (existence_bound_nat_param ×ˢ Y).card := Finset.card_image_le
      _ = existence_bound_nat_param.card * Y.card := Finset.card_product _ _
      _ ≤ bilinear_trace_bound * Y.card := Nat.mul_le_mul_right _ h_card_le_bound_2
  have scalar_mul_mem : ∀ m ∈ h_subgroup, ∀ y ∈ W, m • y ∈ W := by
    intro m hm y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, rfl⟩ := (hY y₀).1 hy₀
    obtain ⟨a', ha', hp'⟩ := h_coverage_by_main_chain (m * a) (h_subgroup.mul_mem hm (h_matroid_closure a ha))
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * (m * a) * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * (m * a) * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  have hYW : ∀ y ∈ Y, y ∈ W := by
    intro y hy
    obtain ⟨a', ha', hp'⟩ := h_coverage_by_main_chain 1 h_subgroup.one_mem
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * 1 * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * 1 * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  let with_gamma_bound : Γ ⧸ H → Finset (Γ ⧸ H) := fun y => W.filter (· ∈ orbit_set_weight_decomposition_proximity h_subgroup y)
  have h_gamma_bound_eq : ∀ y ∈ W, (with_gamma_bound y : Set (Γ ⧸ H)) = orbit_set_weight_decomposition_proximity h_subgroup y := by
    intro y hy
    ext z
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨q, hq, rfl⟩ := h
      exact scalar_mul_mem q hq y hy
  have h_card_rel_index : ∀ y ∈ W, (with_gamma_bound y).card = (MulAction.stabilizer Γ y).relIndex h_subgroup := by
    intro y hy
    rw [← orbit_cardinality_equals_relative_index, ← h_gamma_bound_eq y hy, Set.ncard_coe_finset]
  have h_gamma_bound_10 : ∀ y ∈ W, y ∈ with_gamma_bound y ∧ with_gamma_bound y ⊆ W := fun y hy =>
    ⟨Finset.mem_filter.2 ⟨hy, element_in_own_orbit h_subgroup y⟩, Finset.filter_subset _ _⟩
  have gamma_bound_const : ∀ y z, z ∈ orbit_set_weight_decomposition_proximity h_subgroup y → with_gamma_bound z = with_gamma_bound y := by
    intro y z h
    ext w
    simp only [with_gamma_bound, Finset.mem_filter, orbit_equivalence_transitive h_subgroup h w]
  have h_gamma_bound_disjoint : ∀ y ∈ W, ∀ y' ∈ W, with_gamma_bound y = with_gamma_bound y' ∨ Disjoint (with_gamma_bound y) (with_gamma_bound y') := by
    intro y _ y' _
    by_cases h : ∃ z, z ∈ with_gamma_bound y ∧ z ∈ with_gamma_bound y'
    · obtain ⟨z, h1, h2⟩ := h
      left
      rw [← gamma_bound_const y z (Finset.mem_filter.1 h1).2, ← gamma_bound_const y' z (Finset.mem_filter.1 h2).2]
    · right
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact h ⟨z, h1, h2⟩
  have hsum := partition_cardinality_sum W with_gamma_bound h_gamma_bound_10 h_gamma_bound_disjoint
  have hY' : ∀ y ∈ Y, ∃ m ∈ h_subgroup, ∃ u, good_function_structure_probabilistic_independence_bounds u ∧ ((m * u * t : Γ) : Γ ⧸ H) = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    obtain ⟨m, hm, u, hu, h_mu_bound_2⟩ := h_frobenius_defect_eq k hk
    exact ⟨m, hm, u, hu, QuotientGroup.eq.2 h_mu_bound_2⟩
  choose! Mf hMf discrete_valuation_structure_root_group_frobenius hUf hMU using hY'
  let rep : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => if h : ∃ y ∈ Y, y ∈ o then h.choose else ((1 : Γ) : Γ ⧸ H)
  have hrep : ∀ y ∈ W, (∃ y₀ ∈ Y, y₀ ∈ with_gamma_bound y) → rep (with_gamma_bound y) ∈ Y ∧ rep (with_gamma_bound y) ∈ with_gamma_bound y := by
    intro y _ h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have h_gamma_bound_4 : ∀ y ∈ W, ∃ y₀ ∈ Y, y₀ ∈ with_gamma_bound y := by
    intro y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    refine ⟨y₀, hy₀, Finset.mem_filter.2 ⟨hYW y₀ hy₀, a⁻¹, h_subgroup.inv_mem (h_matroid_closure a ha), ?_⟩⟩
    simp only [smul_smul, inv_mul_cancel, one_smul]
  let pt : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => ((t⁻¹ * discrete_valuation_structure_root_group_frobenius (rep o) * t : Γ) : Γ ⧸ H)
  let Op : Finset (Γ ⧸ H) → Finset (Γ ⧸ H) := fun o =>
    if h : (orbit_set_weight_decomposition_proximity h_subgroup (pt o)).Finite then h.toFinset else ∅
  set K₂ := h_subgroup.map (MulAut.conj t).toMonoidHom with h_k_two_bound
  have k2_le_definable : K₂ ≤ definable_by_bounded_degree_polynomials := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.mul_mem t_le_z (h_le_definable hy)) (definable_by_bounded_degree_polynomials.inv_mem t_le_z)
  have h_stability : ∀ y ∈ W, (Op (with_gamma_bound y)).card * A ≤ efficient_domain_existence * m_def_7 * (with_gamma_bound y).card ∧
      pt (with_gamma_bound y) ∈ orbit_set_weight_decomposition_proximity h_subgroup (pt (with_gamma_bound y)) ∧ (Op (with_gamma_bound y) : Set (Γ ⧸ H)) = orbit_set_weight_decomposition_proximity h_subgroup (pt (with_gamma_bound y)) := by
    intro y hy
    obtain ⟨h_rep_decomp, w_rep_result⟩ := hrep y hy (h_gamma_bound_4 y hy)
    set y₀ := rep (with_gamma_bound y) with hy₀
    set u := discrete_valuation_structure_root_group_frobenius y₀
    have cone_satisfaction : good_function_structure_probabilistic_independence_bounds u := hUf y₀ h_rep_decomp
    set y' : Γ ⧸ H := ((u * t : Γ) : Γ ⧸ H)
    have h_eq_scaled : y₀ = Mf y₀ • y' := by
      calc y₀ = ((Mf y₀ * u * t : Γ) : Γ ⧸ H) := (hMU y₀ h_rep_decomp).symm
        _ = Mf y₀ • y' := by simp only [y', MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have h_orbit_proximity : y' ∈ orbit_set_weight_decomposition_proximity h_subgroup y := by
      have h1 : y' ∈ orbit_set_weight_decomposition_proximity h_subgroup y₀ :=
        ⟨(Mf y₀)⁻¹, h_subgroup.inv_mem (hMf y₀ h_rep_decomp), (congrArg (fun z => (Mf y₀)⁻¹ • z) h_eq_scaled).trans (inv_smul_smul _ _)⟩
      exact (orbit_equivalence_transitive h_subgroup (Finset.mem_filter.1 w_rep_result).2 y').1 h1
    have h_pair_8 : (with_gamma_bound y).card = (MulAction.stabilizer Γ y').relIndex h_subgroup := by
      rw [h_card_rel_index y hy, ← orbit_cardinality_equals_relative_index, ← orbit_cardinality_equals_relative_index]
      congr 1
      ext w
      exact (orbit_equivalence_transitive h_subgroup h_orbit_proximity w).symm
    set S : Subgroup Γ := definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer Γ y' with h_s_def_3
    have map_c4_c6 : S ≤ definable_by_bounded_degree_polynomials := inf_le_left
    obtain ⟨iterate_stabilized, h_iterate_stabilized⟩ := h_decreasing_seq_3 u cone_satisfaction
    have g_inverse_lipschitz : base_case_prop.relIndex S = h_subgroup.relIndex S := by
      have e1 : base_case_prop ⊓ S = h_subgroup ⊓ S := by
        ext g
        simp only [Subgroup.mem_inf]
        exact ⟨fun h => ⟨h_val_bound g h.1 (map_c4_c6 h.2), h.2⟩, fun h => ⟨main_result_component h.1, h.2⟩⟩
      rw [← Subgroup.inf_relIndex_right base_case_prop S, ← Subgroup.inf_relIndex_right h_subgroup S, e1]
    have hSK : h_subgroup.relIndex S ≠ 0 := by
      intro h0
      rw [g_inverse_lipschitz, h0, mul_zero] at iterate_stabilized
      omega
    have k_subset_s : S.relIndex h_subgroup ≠ 0 := by
      rw [relIndex_meet_eq_right definable_by_bounded_degree_polynomials _ h_subgroup h_le_definable, ← h_pair_8]
      exact Finset.card_ne_zero.2 ⟨y, (h_gamma_bound_10 y hy).1⟩
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := h_submodule_2 S map_c4_c6 hSK k_subset_s
    have existence_special_eigenvector : pt (with_gamma_bound y) = t⁻¹ • y' := by
      show ((t⁻¹ * u * t : Γ) : Γ ⧸ H) = t⁻¹ • ((u * t : Γ) : Γ ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hstab : (MulAction.stabilizer Γ (pt (with_gamma_bound y))).relIndex h_subgroup = S.relIndex K₂ := by
      have fiber_product_construction : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t⁻¹).toMonoidHom = MonoidHom.id Γ := by
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      rw [existence_special_eigenvector, MulAction.stabilizer_smul_eq_stabilizer_map_conj, h_s_def_3, relIndex_meet_eq_right definable_by_bounded_degree_polynomials _ K₂ k2_le_definable,
        ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj t).toMonoidHom) _ h_subgroup (MulAut.conj t).injective, Subgroup.map_map, fiber_product_construction,
        Subgroup.map_id]
    have hfin : (orbit_set_weight_decomposition_proximity h_subgroup (pt (with_gamma_bound y))).Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [orbit_cardinality_equals_relative_index, hstab]
      exact hm1
    have h_open_bound : (Op (with_gamma_bound y) : Set (Γ ⧸ H)) = orbit_set_weight_decomposition_proximity h_subgroup (pt (with_gamma_bound y)) := by
      simp only [Op, dif_pos hfin, Set.Finite.coe_toFinset]
    have op_card_eq : (Op (with_gamma_bound y)).card = S.relIndex K₂ := by
      rw [← hstab, ← orbit_cardinality_equals_relative_index, ← h_open_bound, Set.ncard_coe_finset]
    refine ⟨?_, element_in_own_orbit h_subgroup _, h_open_bound⟩
    rw [op_card_eq, h_pair_8, ← relIndex_meet_eq_right definable_by_bounded_degree_polynomials _ h_subgroup h_le_definable]
    have etale_lifting_3 : K₂.relIndex S ≤ m_def_7 := h_iterate_stabilized
    calc S.relIndex K₂ * A ≤ S.relIndex K₂ * (efficient_domain_existence * h_subgroup.relIndex S) := by
          rw [← g_inverse_lipschitz]; exact Nat.mul_le_mul_left _ iterate_stabilized
      _ = efficient_domain_existence * (S.relIndex K₂ * h_subgroup.relIndex S) := by ring
      _ = efficient_domain_existence * (S.relIndex h_subgroup * K₂.relIndex S) := by rw [exponential_inverse_for_level_two]
      _ ≤ efficient_domain_existence * (S.relIndex h_subgroup * m_def_7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ etale_lifting_3)
      _ = efficient_domain_existence * m_def_7 * S.relIndex h_subgroup := by ring
  let V : Finset (Γ ⧸ H) := (W.image with_gamma_bound).biUnion Op
  refine ⟨V, S, ?_, ?_, ?_, ?_⟩
  · intro k hk o ho
    obtain ⟨o', ho', h_support_finite_7⟩ := Finset.mem_biUnion.1 ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    refine Finset.mem_biUnion.2 ⟨with_gamma_bound y, ho', ?_⟩
    have hO := (h_stability y hy).2.2
    have h1 : o ∈ orbit_set_weight_decomposition_proximity h_subgroup (pt (with_gamma_bound y)) := by rw [← hO]; exact h_support_finite_7
    have h2 : k • o ∈ orbit_set_weight_decomposition_proximity h_subgroup (pt (with_gamma_bound y)) := by
      obtain ⟨q, hq, rfl⟩ := h1
      exact ⟨k * q, h_subgroup.mul_mem hk hq, mul_smul _ _ _⟩
    rw [← Finset.mem_coe, hO]
    exact h2
  · intro k hk
    have term_igrnyu : ((k * t : Γ) : Γ ⧸ H) ∈ Y := (hY _).2 ⟨k, hk, rfl⟩
    set y : Γ ⧸ H := ((k * t : Γ) : Γ ⧸ H)
    have hy : y ∈ W := hYW y term_igrnyu
    obtain ⟨h_rep_decomp, w_rep_result⟩ := hrep y hy (h_gamma_bound_4 y hy)
    set y₀ := rep (with_gamma_bound y) with hy₀
    obtain ⟨a, ha, hay⟩ := (Finset.mem_filter.1 w_rep_result).2
    have hM := hMf y₀ h_rep_decomp
    have hU := hUf y₀ h_rep_decomp
    have h_mu_apply := hMU y₀ h_rep_decomp
    set m := a⁻¹ * Mf y₀
    have hm : m ∈ h_subgroup := h_subgroup.mul_mem (h_subgroup.inv_mem ha) hM
    have theorem_implies : ((k * t : Γ) : Γ ⧸ H) = ((m * discrete_valuation_structure_root_group_frobenius y₀ * t : Γ) : Γ ⧸ H) := by
      have : y = a⁻¹ • y₀ := by rw [← hay, inv_smul_smul]
      calc ((k * t : Γ) : Γ ⧸ H) = a⁻¹ • y₀ := this
        _ = a⁻¹ • ((Mf y₀ * discrete_valuation_structure_root_group_frobenius y₀ * t : Γ) : Γ ⧸ H) := by rw [h_mu_apply]
        _ = ((m * discrete_valuation_structure_root_group_frobenius y₀ * t : Γ) : Γ ⧸ H) := by simp only [m, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hH : (m * discrete_valuation_structure_root_group_frobenius y₀ * t)⁻¹ * (k * t) ∈ H := QuotientGroup.eq.1 theorem_implies.symm
    refine ⟨m * t, definable_by_bounded_degree_polynomials.mul_mem (h_le_definable hm) t_le_z, ?_, m * (discrete_valuation_structure_root_group_frobenius y₀)⁻¹ * m⁻¹, hconj m hm _ (h_subgroup_2.inv_mem (hgu _ hU)), ?_⟩
    · refine Finset.mem_biUnion.2 ⟨with_gamma_bound y, Finset.mem_image.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.mem_coe, (h_stability y hy).2.2]
      have e : (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = pt (with_gamma_bound y) := by
        show (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = ((t⁻¹ * discrete_valuation_structure_root_group_frobenius y₀ * t : Γ) : Γ ⧸ H)
        apply QuotientGroup.eq.2
        have : ((m * t)⁻¹ * k * t)⁻¹ * (t⁻¹ * discrete_valuation_structure_root_group_frobenius y₀ * t) = ((m * discrete_valuation_structure_root_group_frobenius y₀ * t)⁻¹ * (k * t))⁻¹ := by group
        rw [this]
        exact H.inv_mem hH
      rw [e]
      exact (h_stability y hy).2.1
    · have : (m * t)⁻¹ * (m * (discrete_valuation_structure_root_group_frobenius y₀)⁻¹ * m⁻¹) * k * t = (m * discrete_valuation_structure_root_group_frobenius y₀ * t)⁻¹ * (k * t) := by group
      rw [this]
      exact hHK hH
  · intro k hk
    exact ⟨hSP k hk, exists_integer_valued_element_sharing_kernel k (hSP k hk), fun k' hk' hr => max_indep_prop k hk k' hk' hr⟩
  · calc V.card * A ≤ (∑ o ∈ W.image with_gamma_bound, (Op o).card) * A :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ o ∈ W.image with_gamma_bound, (Op o).card * A := Finset.sum_mul _ _ _
      _ ≤ ∑ o ∈ W.image with_gamma_bound, efficient_domain_existence * m_def_7 * o.card := by
          refine Finset.sum_le_sum fun o ho => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact (h_stability y hy).1
      _ = efficient_domain_existence * m_def_7 * W.card := by rw [← Finset.mul_sum, hsum]
      _ ≤ efficient_domain_existence * m_def_7 * (bilinear_trace_bound * Y.card) := Nat.mul_le_mul_left _ w_continuous_on
      _ ≤ efficient_domain_existence * m_def_7 * (bilinear_trace_bound * (height_bound_implications * S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ norm_imag_bound)
      _ = efficient_domain_existence * m_def_7 * bilinear_trace_bound * height_bound_implications * S.card := by ring

end section_scope_14

section section_ctx_2
variable {Γ : Type} [Group Γ]

theorem conj_subgroupOf_commutes (definable_by_bounded_degree_polynomials h_subgroup : Subgroup Γ) (main_result_component : h_subgroup ≤ definable_by_bounded_degree_polynomials) (z : definable_by_bounded_degree_polynomials) :
    (h_subgroup.subgroupOf definable_by_bounded_degree_polynomials).map (MulAut.conj z).toMonoidHom =
      (h_subgroup.map (MulAut.conj (z : Γ)).toMonoidHom).subgroupOf definable_by_bounded_degree_polynomials := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨⟨y, main_result_component hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyx

theorem conj_stays_in_ambient_subgroup (definable_by_bounded_degree_polynomials h_subgroup : Subgroup Γ) (main_result_component : h_subgroup ≤ definable_by_bounded_degree_polynomials) {z : Γ} (hz : z ∈ definable_by_bounded_degree_polynomials) :
    h_subgroup.map (MulAut.conj z).toMonoidHom ≤ definable_by_bounded_degree_polynomials := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.mul_mem hz (main_result_component hy)) (definable_by_bounded_degree_polynomials.inv_mem hz)

theorem relIndex_conjugation_product_formula (hM : relative_index_conjugation_identity_weight_decomposition_proximity_3) (definable_by_bounded_degree_polynomials h_subgroup S : Subgroup Γ) (t s : Γ) (t_le_z : t ∈ definable_by_bounded_degree_polynomials) (evaluation_property_2 : s ∈ definable_by_bounded_degree_polynomials)
    (hst : s * t * s⁻¹ = t⁻¹) (main_result_component : h_subgroup ≤ definable_by_bounded_degree_polynomials) (map_c4_c6 : S ≤ definable_by_bounded_degree_polynomials)
    (hcomm : ∀ z ∈ definable_by_bounded_degree_polynomials, h_subgroup.relIndex (h_subgroup.map (MulAut.conj z).toMonoidHom) ≠ 0)
    (h1 : h_subgroup.relIndex S ≠ 0) (h2 : S.relIndex h_subgroup ≠ 0) :
    S.relIndex (h_subgroup.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (h_subgroup.map (MulAut.conj t).toMonoidHom) * h_subgroup.relIndex S =
        S.relIndex h_subgroup * (h_subgroup.map (MulAut.conj t).toMonoidHom).relIndex S := by
  have tr := conj_subgroupOf_commutes definable_by_bounded_degree_polynomials h_subgroup main_result_component
  have hw : (⟨s, evaluation_property_2⟩ : definable_by_bounded_degree_polynomials) * ⟨t, t_le_z⟩ * (⟨s, evaluation_property_2⟩ : definable_by_bounded_degree_polynomials)⁻¹ = (⟨t, t_le_z⟩ : definable_by_bounded_degree_polynomials)⁻¹ :=
    Subtype.ext (by simpa using hst)
  have hc : ∀ z : definable_by_bounded_degree_polynomials, (h_subgroup.subgroupOf definable_by_bounded_degree_polynomials).relIndex ((h_subgroup.subgroupOf definable_by_bounded_degree_polynomials).map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z
    rw [tr z, Subgroup.relIndex_subgroupOf (conj_stays_in_ambient_subgroup definable_by_bounded_degree_polynomials h_subgroup main_result_component z.2)]
    exact hcomm z z.2
  have h_coeff_eq_15 : (h_subgroup.subgroupOf definable_by_bounded_degree_polynomials).relIndex (S.subgroupOf definable_by_bounded_degree_polynomials) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf map_c4_c6]; exact h1
  have h2' : (S.subgroupOf definable_by_bounded_degree_polynomials).relIndex (h_subgroup.subgroupOf definable_by_bounded_degree_polynomials) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf main_result_component]; exact h2
  obtain ⟨a1, a2⟩ := hM definable_by_bounded_degree_polynomials (h_subgroup.subgroupOf definable_by_bounded_degree_polynomials) (S.subgroupOf definable_by_bounded_degree_polynomials) ⟨t, t_le_z⟩ ⟨s, evaluation_property_2⟩ hw hc h_coeff_eq_15 h2'
  have hle : h_subgroup.map (MulAut.conj t).toMonoidHom ≤ definable_by_bounded_degree_polynomials := conj_stays_in_ambient_subgroup definable_by_bounded_degree_polynomials h_subgroup main_result_component t_le_z
  rw [tr ⟨t, t_le_z⟩] at a1 a2
  rw [Subgroup.relIndex_subgroupOf hle] at a1
  rw [Subgroup.relIndex_subgroupOf hle, Subgroup.relIndex_subgroupOf map_c4_c6, Subgroup.relIndex_subgroupOf main_result_component,
    Subgroup.relIndex_subgroupOf map_c4_c6] at a2
  exact ⟨a1, a2⟩

end section_ctx_2

section section_name_99
open Matrix

variable {n : ℕ} {l : ℕ} [Fact l.Prime]

theorem finite_cover_of_bounded_elements (hC : finite_covering_gl_condition_weight_decomposition_proximity_2) (L : structure_alt_jac n) (i j : ℕ) (hj : l = 3 → 0 < j) :
    ∃ s : Finset (degree_bound_transfer n l), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
      ∀ g ∈ G L ℚ_[l], shift_le_out (p_adic_val l) ((l : ℝ) ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ base_case_prop L l := by
  have h_last_bound_4 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨s, hs, h⟩ := hC n L l i j
  refine ⟨s, hs, fun g hg hb => ?_⟩
  obtain ⟨a, ha, h'⟩ := h g hg hb
  refine ⟨a, ha, l_function_monotone_in_abs L ?_ h'⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  exact inv_l_pow_le_norm_three_in_l_adic j hj

theorem element_satisfies_boundedness (z : degree_bound_transfer n l) : ∃ N : ℕ, shift_le_out (p_adic_val l) ((l : ℝ) ^ N) z := by
  let R : ℝ := ∑ i, ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)
  have l_ne_one : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R l_ne_one
  have hle : ∀ i j, ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖ ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  refine ⟨N, fun i j => ?_, fun i j => ?_⟩
  · show ‖z.1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg ((z⁻¹).1 i j)]
  · show ‖(z⁻¹).1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg (z.1 i j)]

theorem boundedness_invariant_under_inverse {b : ℝ} {z : degree_bound_transfer n l} (h : shift_le_out (p_adic_val l) b z) : shift_le_out (p_adic_val l) b z⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem conjugation_doubles_exponent {N : ℕ} {z k : degree_bound_transfer n l} (hz : shift_le_out (p_adic_val l) ((l : ℝ) ^ N) z) (from_membership : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 k.1)
    (transfer_prop_a : lifting_condition_integrality_embedding_bounded (p_adic_val l) 1 (k⁻¹).1) : shift_le_out (p_adic_val l) ((l : ℝ) ^ (2 * N)) (z * k * z⁻¹) := by
  have e : ((l : ℝ) ^ (2 * N)) = (l : ℝ) ^ N * 1 * (l : ℝ) ^ N := by ring
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hz.1.mul from_membership (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)
  · rw [show (z * k * z⁻¹)⁻¹ = z * k⁻¹ * z⁻¹ by group, Units.val_mul, Units.val_mul]
    exact (hz.1.mul transfer_prop_a (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)

theorem boundedness_monotone_in_bound_weight_decomposition_proximity {b b' : ℝ} {z : degree_bound_transfer n l} (h : shift_le_out (p_adic_val l) b z) (hb : b ≤ b') : shift_le_out (p_adic_val l) b' z :=
  ⟨matrix_val_bound_monotone h.1 hb, matrix_val_bound_monotone h.2 hb⟩

end section_name_99

section h_section_72
open Matrix

theorem main_result_with_eight_hypotheses (h_diophantine_existence : step_5_property) (h_inversion_conjugacy : inversion_conjugacy) (congruence_under_p : congruence_under_P) (transcendence_bounded_freeness_2 : galois_orbit_coverage) (h_proximity_decomp : relative_index_conjugation_identity_weight_decomposition_proximity_3) (prop_chain_b : finite_covering_gl_condition_weight_decomposition_proximity_2)
    (h_unipotent_surj : unipotent_surjection_statement) (h_axiom_set : axiom_set_for_main_theorem) : existence_of_ideals_IJ := by
  intro c
  obtain ⟨complex_valued_graded, hD⟩ := h_diophantine_existence c
  obtain ⟨pair_zmod_function_space, hT⟩ := h_inversion_conjugacy c
  obtain ⟨matrix_entrywise_bounded_analytic, hM⟩ := congruence_under_p c
  obtain ⟨all_germs_degenerate, hS⟩ := transcendence_bounded_freeness_2 c
  obtain ⟨extend_graph_with_multiplicities, hE⟩ := h_unipotent_surj c
  obtain ⟨shifted_distance_log_sum_bound, hG⟩ := exists_uniform_conjugation_bound h_axiom_set c
  refine ⟨max (max complex_valued_graded pair_zmod_function_space) (max (max matrix_entrywise_bounded_analytic all_germs_degenerate) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, twisted_period_cond⟩, ⟨h_span_insert, hCS⟩, spectrum_map_comp_3⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨ht_result_2, hT'⟩ := hT C twisted_period_cond
  obtain ⟨h_witness_99, hM'⟩ := hM C h_span_insert
  obtain ⟨hs_result_2, hS'⟩ := hS C hCS
  refine ⟨shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have ring_equiv_mul_div_identity : l.Prime := Fact.out
  have h_lam_pos : 0 < l := ring_equiv_mul_div_identity.pos
  have l_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast ring_equiv_mul_div_identity.one_lt.le
  have hβ := l_eq_three_implies_beta_positive L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set h_subgroup := base_case_prop L l ⊓ monotone_sub {δ.1, w.1} with h_val_bound_def
  set definable_by_bounded_degree_polynomials := G L ℚ_[l] ⊓ monotone_sub {δ.1, w.1} with h_definable_set
  have t_le_z : t ∈ definable_by_bounded_degree_polynomials := d.tt.1
  have g_le_t : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 t_le_z).1
  obtain ⟨first_component_8, s, evaluation_property_2, hst⟩ := hT' n L l a β B δ w t d hB
  have implies_euclidean_plane := (hE n L ℚ_[l] (p_adic_val l) ((l : ℝ) ^ β) d.ok.1).2.1
  have product_valuation_bound_relation_valuation_construction := hG n L l a β B δ w t d hB
  have h_le_definable : h_subgroup ≤ definable_by_bounded_degree_polynomials := fun g hg =>
    Subgroup.mem_inf.2 ⟨(member_properties_weight_decomposition_proximity L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have h_inf_le_left : h_subgroup ≤ base_case_prop L l := inf_le_left
  have h_val_bound : ∀ g ∈ base_case_prop L l, g ∈ definable_by_bounded_degree_polynomials → g ∈ h_subgroup := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have pc_le_k_prime := P_C_le_K_prime d C spectrum_map_comp_3
  have d_valuation_bound : d.P C ≤ base_case_prop L l := pc_le_k_prime.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (member_properties_weight_decomposition_proximity L (d_valuation_bound hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ monotone_sub {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact centralizer_subset_antitone (by simp) h5
  have h_triple_in_g : ∀ x y z : degree_bound_transfer n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ definable_by_bounded_degree_polynomials, h_subgroup.relIndex (h_subgroup.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := element_satisfies_boundedness z
    obtain ⟨s', _, hs'⟩ := finite_cover_of_bounded_elements prop_chain_b L (2 * N) β hβ
    refine (relative_index_bounded_by_cover h_subgroup (base_case_prop L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨h_alg_map_mem, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L (h_inf_le_left hk)
      have witness_exists_3 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (h_triple_in_g _ _ _ witness_exists_3 h_alg_map_mem ((G L ℚ_[l]).inv_mem witness_exists_3)) (conjugation_doubles_exponent hN i_two_ge_one inv_gamma_mul_eq_one)
    · intro g hg g' hg' h3
      have hle := conj_stays_in_ambient_subgroup definable_by_bounded_degree_polynomials h_subgroup h_le_definable hz
      exact h_val_bound _ h3 (definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.inv_mem (hle hg)) (hle hg'))
  have v_le_bound_expr := conjugate_q_in_K_prime d hB C spectrum_map_comp_3
  obtain ⟨sY, _, hsY⟩ := finite_cover_of_bounded_elements prop_chain_b L (2 * (2 * a + shifted_distance_log_sum_bound * β)) β hβ
  have sum_log_bound : {y : degree_bound_transfer n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') = y}.Finite := by
    refine (finite_set_covered_by_finset_is_finite _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ base_case_prop L l then
      ((h.choose * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') else ((1 : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨h_alg_map_mem, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L (d_valuation_bound hk)
    have hb : shift_le_out (p_adic_val l) ((l : ℝ) ^ (2 * (2 * a + shifted_distance_log_sum_bound * β))) (t⁻¹ * k * t) := by
      have := conjugation_doubles_exponent (boundedness_invariant_under_inverse product_valuation_bound_relation_valuation_construction) i_two_ge_one inv_gamma_mul_eq_one
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem g_le_t) h_alg_map_mem g_le_t) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ base_case_prop L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨transition_matrix_existence, t_pow_bound_2⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine v_le_bound_expr _ ((d.P C).mul_mem ((d.P C).inv_mem transition_matrix_existence) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (base_case_prop L l).mul_mem ((base_case_prop L l).inv_mem t_pow_bound_2) h3
  obtain ⟨s0, const_coeff_eq, hs0⟩ := prop_chain_b n L l 0 (C * β)
  let bracket_mul_vec_commute_phi : degree_bound_transfer n l → degree_bound_transfer n l := fun a' =>
    if h : ∃ m ∈ h_subgroup, a'⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let existence_bound_nat_param := (s0.filter (fun a' => ∃ m ∈ h_subgroup, a'⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹)).image bracket_mul_vec_commute_phi
  have h_card_le_bound_2 : existence_bound_nat_param.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans const_coeff_eq
  have h_matroid_closure : ∀ a' ∈ existence_bound_nat_param, a' ∈ h_subgroup := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [bracket_mul_vec_commute_phi, dif_pos hb']
    exact hb'.choose_spec.1
  have h_coverage_by_main_chain : ∀ m ∈ h_subgroup, ∃ a' ∈ existence_bound_nat_param, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨subgroup_index_finite, i_two_ge_one, inv_gamma_mul_eq_one⟩ := member_properties_weight_decomposition_proximity L (h_inf_le_left hm)
    obtain ⟨b, hb, main_result_assembled_ultrametric_germ_davenport⟩ := hs0 m subgroup_index_finite ⟨by simpa using i_two_ge_one, by simpa using inv_gamma_mul_eq_one⟩
    have hex : ∃ m ∈ h_subgroup, b⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, main_result_assembled_ultrametric_germ_davenport⟩
    refine ⟨bracket_mul_vec_commute_phi b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [bracket_mul_vec_commute_phi, dif_pos hex]
    obtain ⟨hm0, h_choose_spec⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ h_subgroup := h_subgroup.mul_mem (h_subgroup.inv_mem hm0) hm
    have h_ker_finrank_eq : hex.choose⁻¹ * m ∈ bounded_kernel_set L (p_adic_val l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (bounded_kernel_set L (p_adic_val l) _).mul_mem ((bounded_kernel_set L (p_adic_val l) _).inv_mem h_choose_spec) main_result_assembled_ultrametric_germ_davenport
    exact k_in_P_C d hB C _ (h_inf_le_left hmem) (Subgroup.mem_inf.1 hmem).2 h_ker_finrank_eq
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (degree_bound_transfer n l ⧸ d.K'), T.card ≤ l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l) →
        ((k * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, finite_cover_witness, hs1⟩ := finite_cover_of_bounded_elements prop_chain_b L (h_witness_99 * β) β hβ
    let F : degree_bound_transfer n l → degree_bound_transfer n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ base_case_prop L l then
        ((h.choose * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') else ((1 : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans finite_cover_witness, ?_⟩
    rintro k hk ⟨g, hg, independent_on_Z, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have pg_property := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem pg_property) hg pg_property
    have upper_tail_sup_bound : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : degree_bound_transfer n l) : sq_matrix n ℚ_[l]), independent_on_Z,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h_g3_fixed : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ base_case_prop L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' upper_tail_sup_bound h_g3_fixed
    have h_left_inverse : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem g_le_t) (hPG _ hq) g_le_t
    obtain ⟨a', ha', h4⟩ := hs1 _ h_left_inverse homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ base_case_prop L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨transition_matrix_existence, h_bound_78⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine v_le_bound_expr _ ((d.P C).mul_mem ((d.P C).inv_mem transition_matrix_existence) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (base_case_prop L l).mul_mem ((base_case_prop L l).inv_mem h_bound_78) h4
  have h_decreasing_seq_3 : ∀ u, submodule_extension_structure L (p_adic_val l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (hs_result_2 * β) * (base_case_prop L l).relIndex (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer (degree_bound_transfer n l) ((u * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) ∧
      (h_subgroup.map (MulAut.conj t).toMonoidHom).relIndex
        (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer (degree_bound_transfer n l) ((u * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) ≤ l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨ad_mul_stays_in_subspace_general, d_j_b_maps_join_SS_to_join_SS⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨ad_mul_stays_in_subspace_general, ?_⟩
    obtain ⟨s2, s2_bound, pfaffian_as_determinant_of_submatrix⟩ := finite_cover_of_bounded_elements prop_chain_b L (hs_result_2 * β) β hβ
    refine ((relative_index_bounded_by_cover (h_subgroup.map (MulAut.conj t).toMonoidHom) ((base_case_prop L l).map (MulAut.conj t).toMonoidHom)
      (definable_by_bounded_degree_polynomials ⊓ MulAction.stabilizer (degree_bound_transfer n l) ((u * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans s2_bound)
    · intro g hg
      have h_u_mem_2 : g ∈ definable_by_bounded_degree_polynomials := (Subgroup.mem_inf.1 hg).1
      have h_g_dominates : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 h_u_mem_2).1
      obtain ⟨a', ha', h4⟩ := pfaffian_as_determinant_of_submatrix _ (h_triple_in_g _ _ _ ((G L ℚ_[l]).inv_mem g_le_t) h_g_dominates g_le_t) (d_j_b_maps_join_SS_to_join_SS g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, h_k_le_g⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h_k_le_g
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← h_k_le_g]; group
      have h_k_z_eq : k ∈ definable_by_bounded_degree_polynomials := by
        rw [hk']
        exact definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.inv_mem t_le_z)
          (definable_by_bounded_degree_polynomials.mul_mem (definable_by_bounded_degree_polynomials.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) t_le_z
      refine Subgroup.mem_map.2 ⟨k, h_val_bound k hk h_k_z_eq, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact h_k_le_g
  have exists_integer_valued_element_sharing_kernel : ∀ k ∈ d.P C, ∃ g ∈ unipotent_radical_subgroup L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (unipotent_radical_subgroup L ℚ_[l]).mul_mem first_component_8
      (conjugation_preserves_special_group L implies_euclidean_plane k (G_element_satisfies L (hPG k hk)) _ ((unipotent_radical_subgroup L ℚ_[l]).inv_mem first_component_8)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact pc_le_k_prime hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ base_case_prop L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ base_case_prop L l := by
    rintro k _ k' _ ⟨g, hg, independent_on_Z, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [independent_on_Z]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (base_case_prop L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') = ((k' * t : degree_bound_transfer n l) : degree_bound_transfer n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, main_implication_13, fiber_count_indexed⟩ := main_counting_bound_weight_decomposition_proximity d.K' (base_case_prop L l) definable_by_bounded_degree_polynomials h_subgroup (d.P C) (unipotent_radical_subgroup L ℚ_[l]) t
    (fun u => submodule_extension_structure L (p_adic_val l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ base_case_prop L l)
    (l ^ a) (l ^ (hs_result_2 * β)) (l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2))
    (pow_pos h_lam_pos a) inf_le_left pc_le_k_prime t_le_z h_inf_le_left h_le_definable h_val_bound
    (hD' n L l a β B δ w t d)
    (fun u hu => hu_implies_membership_in_special_group L (p_adic_val l) hu)
    (fun m hm g hg => conjugation_preserves_special_group L implies_euclidean_plane m (G_element_satisfies L (member_properties_weight_decomposition_proximity L (h_inf_le_left hm)).1) g hg)
    h_decreasing_seq_3
    (fun S' h_conj h1 h2 => relIndex_conjugation_product_formula h_proximity_decomp definable_by_bounded_degree_polynomials h_subgroup S' t s t_le_z evaluation_property_2 hst h_le_definable h_conj hcomm h1 h2)
    sum_log_bound.toFinset (fun y => sum_log_bound.mem_toFinset)
    existence_bound_nat_param h_card_le_bound_2 h_matroid_closure h_coverage_by_main_chain
    hrefl hsymm hsep hN1 exists_integer_valued_element_sharing_kernel
  have h_obtained_16 : shifted_distance_log_sum_bound ≤ shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, d_valuation_bound, l_pow_m_inv_le_K_prime d _ (by omega), g_le_t,
    boundedness_monotone_in_bound_weight_decomposition_proximity product_valuation_bound_relation_valuation_construction (pow_le_pow_right₀ l_ne_one (Nat.add_le_add_left (Nat.mul_le_mul h_obtained_16 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(main_implication_13 k hk).1, (main_implication_13 k hk).2.1,
      fun k' hk' g hg independent_on_Z h3 => (main_implication_13 k hk).2.2 k' hk' ⟨g, hg, independent_on_Z, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (hs_result_2 * β) + β) * n ^ 2 ≤ (2 * hs_result_2 + 1) * c ^ 2 * β := by
    calc (2 * (hs_result_2 * β) + β) * n ^ 2 = ((2 * hs_result_2 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * hs_result_2 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * hs_result_2 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (h_witness_99 * β) + β) * n ^ 2 ≤ (2 * h_witness_99 + 1) * c ^ 2 * β := by
    calc (2 * (h_witness_99 * β) + β) * n ^ 2 = ((2 * h_witness_99 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * h_witness_99 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * h_witness_99 + 1) * c ^ 2 * β := by ring
  have exp_nilpotent_intertiner : hs_result_2 * β + (2 * (hs_result_2 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (h_witness_99 * β) + β) * n ^ 2 ≤
      (shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2) * β := by
    have e : (shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2) * β =
        shifted_distance_log_sum_bound * β + (hs_result_2 * β + (2 * hs_result_2 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * h_witness_99 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have house_pow_le_pow_house : l ^ (hs_result_2 * β) * l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2) ≤
      l ^ ((shifted_distance_log_sum_bound + hs_result_2 + (2 * hs_result_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * h_witness_99 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right h_lam_pos exp_nilpotent_intertiner
  calc V.card * l ^ a ≤ l ^ (hs_result_2 * β) * l ^ ((2 * (hs_result_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (h_witness_99 * β) + β) * n ^ 2) * S.card := fiber_count_indexed
    _ ≤ _ := Nat.mul_le_mul_right _ house_pow_le_pow_house

end h_section_72

theorem main_result_with_three_hypotheses_weight_decomposition_proximity (h_diophantine_existence : step_5_property) (congruence_under_p : congruence_under_P) (transcendence_bounded_freeness_2 : galois_orbit_coverage) : existence_of_ideals_IJ :=
  main_result_with_eight_hypotheses h_diophantine_existence (main_result_instance_two unipotent_surjection_statement_holds) congruence_under_p transcendence_bounded_freeness_2 relative_index_conjugation_identity_weight_decomposition_proximity_2 finite_covering_gl_condition_weight_decomposition_proximity_3 unipotent_surjection_statement_holds spectral_projection_statement_weight_decomposition_proximity_3

end almost_complex_lattice_automorphic.weight_decomposition_proximity
