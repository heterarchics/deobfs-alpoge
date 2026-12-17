module

public import Mathlib
import Proofs.maximal_submonoid_extension

@[expose] public section

namespace entropy_decomposition_determinant.maximal_submonoid_extension

variable {A B : Type*}

noncomputable def truncation_defect (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def defect_term (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem sum_superadditive (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    truncation_defect c (n + n') = truncation_defect c n + truncation_defect c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem single_eq_G (c : A → B →₀ ℤ) (a : A) (k : ℕ) :
    truncation_defect c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem add_finsupp_maximal_submonoid_extension_3 (γ : A → ℝ) (n n' : A →₀ ℕ) : defect_term γ (n + n') = defect_term γ n + defect_term γ n' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

private theorem single_maximal_submonoid_extension_3 (γ : A → ℝ) (a : A) (k : ℕ) :
    defect_term γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def add_monoid_hom_maximal_submonoid_extension_2 (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) := .mk' _ (sum_superadditive c)

private noncomputable def add_monoid_hom_maximal_submonoid_extension_3 (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ := .mk' _ (add_finsupp_maximal_submonoid_extension_3 γ)

private theorem comb_zero_is_zero (c : A → B →₀ ℤ) : truncation_defect c 0 = 0 := Finsupp.sum_zero_index

private theorem surjective_maximal_submonoid_extension {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, truncation_defect c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, truncation_defect c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, truncation_defect c n = v := by
  change v ∈ AddMonoidHom.mrange (add_monoid_hom_maximal_submonoid_extension_2 c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w boolean_component_weight hw => exact add_mem boolean_component_weight hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (add_monoid_hom_maximal_submonoid_extension_2 c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (add_monoid_hom_maximal_submonoid_extension_2 c) from neg b) m

private theorem add_monoid_hom_finsupp_expand (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w boolean_component_weight hw => simp [Finsupp.sum_add_index', add_mul, boolean_component_weight, hw]
  | single b k =>
    rw [Finsupp.sum_single_index (by simp), ← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) :
    (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single_maximal_submonoid_extension_3 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X)
    (r : R) : move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

variable [MulAction G B]

private noncomputable def relation_subgroup (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem mono_maximal_submonoid_extension {s t : Set G} (hst : s ⊆ t) : relation_subgroup B s ≤ relation_subgroup B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, b, boolean_component_weight⟩ => ⟨g, hst hg, b, boolean_component_weight⟩

variable [MulAction G A]

private theorem move_c_eq_c_smul {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (a : A) : move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem move_commute_maximal_submonoid_extension {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (n : A →₀ ℕ) : truncation_defect c (move g n) = move g (truncation_defect c n) := by
  induction n using Finsupp.induction_linear <;>
    simp_all [comb_zero_is_zero, sum_superadditive, single_eq_G, move_single_maximal_submonoid_extension_3, move_c_eq_c_smul hc]

omit [MulAction G B] in
private theorem move_invariant_maximal_submonoid_extension {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G)
    (n : A →₀ ℕ) : defect_term γ (move g n) = defect_term γ n := by
  induction n using Finsupp.induction_linear <;> simp_all [add_finsupp_maximal_submonoid_extension_3, single_maximal_submonoid_extension_3, move_single_maximal_submonoid_extension_3]

private theorem main_inequality_maximal_submonoid_extension {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (periodic_point_mod_nilpotent : ∀ n : A →₀ ℕ, truncation_defect c n = 0 → defect_term γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ}
    (hn : truncation_defect c n ∈ relation_subgroup B s) : defect_term γ n ≤ 0 := by
  have hk : relation_subgroup B s ≤ (∑ h : H, move (h : G) : (B →₀ ℤ) →+ (B →₀ ℤ)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      AddMonoidHom.finsetSum_apply, move_single_maximal_submonoid_extension_3]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hs hg⟩) _ _ fun h => by simp [mul_smul]
  have h := periodic_point_mod_nilpotent (∑ h : H, move (h : G) n) <| by
    change add_monoid_hom_maximal_submonoid_extension_2 c _ = 0
    simpa [map_sum, add_monoid_hom_maximal_submonoid_extension_2, move_commute_maximal_submonoid_extension hc] using hk hn
  change add_monoid_hom_maximal_submonoid_extension_3 γ _ ≤ 0 at h
  simp [map_sum, add_monoid_hom_maximal_submonoid_extension_3, move_invariant_maximal_submonoid_extension hγ] at h
  exact nonpos_of_mul_nonpos_right h (Nat.cast_pos.2 Fintype.card_pos)

omit [MulAction G A] in
private noncomputable def group_action_add_submonoid (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ)
    (γ : A → ℝ) : AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), truncation_defect c n - x.1 ∈ relation_subgroup B (s : Set G) ∧
    defect_term γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [comb_zero_is_zero], Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro ⟨v, t⟩ ⟨w, u⟩ ⟨s, n, hn, hg⟩ ⟨s', m, hm, hg'⟩
    refine ⟨s ∪ s', n + m, ?_, by rw [add_finsupp_maximal_submonoid_extension_3, hg, hg']; rfl⟩
    rw [sum_superadditive, Prod.fst_add, add_sub_add_comm]
    exact add_mem (mono_maximal_submonoid_extension (Finset.coe_subset.2 Finset.subset_union_left) hn)
      (mono_maximal_submonoid_extension (Finset.coe_subset.2 Finset.subset_union_right) hm)

omit [MulAction G A] in
private theorem pair_in_aux_submonoid (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (truncation_defect c n, defect_term γ n) ∈ group_action_add_submonoid G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem single_diff_in_submonoid (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ group_action_add_submonoid G c γ :=
  ⟨{g}, 0, by
    simp only [comb_zero_is_zero, zero_sub, neg_sub]
    exact AddSubgroup.subset_closure ⟨g, by simp, b, rfl⟩, Finsupp.sum_zero_index⟩

end Symmetry

theorem exists_invariant_function {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (periodic_point_mod_nilpotent : ∀ n : A →₀ ℕ, truncation_defect c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, truncation_defect c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, truncation_defect c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧
      ∀ (g : G) b, f (g • b) = f b := by
  classical
  have no_pos_vertical_aux : no_positive_vertical (group_action_add_submonoid G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := @Fintype.ofFinite _ (hG s)
    exact main_inequality_maximal_submonoid_extension hc hγ periodic_point_mod_nilpotent Subgroup.subset_closure (by simpa using hn)
  obtain ⟨F, hF⟩ := no_pos_vertical_aux.exists_diagonal_extension fun v => by
    obtain ⟨n, rfl⟩ := surjective_maximal_submonoid_extension pos neg v
    exact ⟨_, pair_in_aux_submonoid c γ n⟩
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => ?_⟩
  · have h := hF _ _ (pair_in_aux_submonoid c γ (Finsupp.single a 1))
    rwa [single_eq_G, single_maximal_submonoid_extension_3, one_smul, Nat.cast_one, one_mul, add_monoid_hom_finsupp_expand F] at h
  · have h1 := hF _ _ (single_diff_in_submonoid c γ g b)
    have h2 := hF _ _ (single_diff_in_submonoid c γ g⁻¹ (g • b))
    rw [inv_smul_smul] at h2
    rw [map_sub] at h1 h2
    linarith

end entropy_decomposition_determinant.maximal_submonoid_extension
