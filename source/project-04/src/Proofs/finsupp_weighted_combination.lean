module

public import Mathlib
import Proofs.maximal_submonoid_topology

@[expose] public section

namespace entropy_decomposition_determinant.maximal_submonoid_extension

variable {A B : Type*}

noncomputable def weighted_sum_of_generators (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def modified_energy_functional (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem construction_additive (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : weighted_sum_of_generators c (n + n') = weighted_sum_of_generators c n + weighted_sum_of_generators c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem fst_divisor_height_single (c : A → B →₀ ℤ) (a : A) (k : ℕ) : weighted_sum_of_generators c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem kappa_truncated_additive_degree (γ : A → ℝ) (n n' : A →₀ ℕ) : modified_energy_functional γ (n + n') = modified_energy_functional γ n + modified_energy_functional γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem real_weighted_sum_single (γ : A → ℝ) (a : A) (k : ℕ) : modified_energy_functional γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def finsupp_linear_combination_hom (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := weighted_sum_of_generators c
  map_zero' := Finsupp.sum_zero_index
  map_add' := construction_additive c

private noncomputable def real_weighted_sum_hom (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := modified_energy_functional γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := kappa_truncated_additive_degree γ

private theorem finsupp_linear_combination_surjective {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, weighted_sum_of_generators c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, weighted_sum_of_generators c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, weighted_sum_of_generators c n = v := by
  change v ∈ AddMonoidHom.mrange (finsupp_linear_combination_hom c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w fatou_component hw => exact add_mem fatou_component hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (finsupp_linear_combination_hom c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (finsupp_linear_combination_hom c) from neg b) m

private theorem additive_hom_expand_single (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single_maximal_submonoid_extension_2 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem trace_apply_2 {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def relation_subgroup (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem relation_subgroup_monotone {s t : Set G} (hst : s ⊆ t) : relation_subgroup B s ≤ relation_subgroup B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem trace_vanishes_on_subgroup_span {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (fatou_component : v ∈ relation_subgroup B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ fatou_component
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [trace_apply_2, move_single_maximal_submonoid_extension_2]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem move_commutes_with_invariant_coevaluation {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem v2_equivariant_under_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : weighted_sum_of_generators c (move g n) = move g (weighted_sum_of_generators c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [weighted_sum_of_generators]
  | add n n' hn hn' => simp only [map_add, construction_additive, hn, hn']
  | single a k => rw [move_single_maximal_submonoid_extension_2, fst_divisor_height_single, fst_divisor_height_single, map_nsmul, move_commutes_with_invariant_coevaluation hc]

omit [MulAction G B] in
private theorem gamma_sum_invariant_under_move {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    modified_energy_functional γ (move g n) = modified_energy_functional γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, kappa_truncated_additive_degree, hn, hn']
  | single a k => rw [move_single_maximal_submonoid_extension_2, real_weighted_sum_single, real_weighted_sum_single, hγ]

private theorem gamma_bound_from_v2_membership {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (periodic_point_mod_nilpotent : ∀ n : A →₀ ℕ, weighted_sum_of_generators c n = 0 → modified_energy_functional γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : weighted_sum_of_generators c n ∈ relation_subgroup B s) :
    modified_energy_functional γ n ≤ 0 := by
  have derivation_comb_zero : weighted_sum_of_generators c (trace H n) = 0 := by
    rw [← trace_vanishes_on_subgroup_span hs hn, trace_apply_2, trace_apply_2]
    exact (map_sum (finsupp_linear_combination_hom c) _ _).trans (Finset.sum_congr rfl fun h _ => v2_equivariant_under_move hc h n)
  have cl_plus_aj_bound : modified_energy_functional γ (trace H n) = Fintype.card H * modified_energy_functional γ n := by
    rw [trace_apply_2, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (real_weighted_sum_hom γ) _ _).trans (Finset.sum_congr rfl fun h _ => gamma_sum_invariant_under_move hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (cl_plus_aj_bound ▸ periodic_point_mod_nilpotent _ derivation_comb_zero) hcard

omit [MulAction G A] in
private noncomputable def auxiliary_add_submonoid (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), weighted_sum_of_generators c n - x.1 ∈ relation_subgroup B (s : Set G) ∧ modified_energy_functional γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [weighted_sum_of_generators], by simp [modified_energy_functional]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [kappa_truncated_additive_degree, hn', hm', Prod.snd_add]⟩
    rw [construction_additive, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (relation_subgroup_monotone Set.subset_union_left hn) (relation_subgroup_monotone Set.subset_union_right hm)

omit [MulAction G A] in
private theorem pair_in_aux_submonoid (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (weighted_sum_of_generators c n, modified_energy_functional γ n) ∈ auxiliary_add_submonoid G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem single_diff_in_aux_submonoid (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ auxiliary_add_submonoid G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [weighted_sum_of_generators]⟩, by simp [modified_energy_functional]⟩

end Symmetry

theorem invariant_dual_exists {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (periodic_point_mod_nilpotent : ∀ n : A →₀ ℕ, weighted_sum_of_generators c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, weighted_sum_of_generators c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, weighted_sum_of_generators c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have cl_plus_aj_bound : no_positive_vertical (auxiliary_add_submonoid G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact gamma_bound_from_v2_membership hc hγ periodic_point_mod_nilpotent Subgroup.subset_closure (by simpa using hn)
  have cubic_diophantine_bound_for_helper_fn : ∀ v, ∃ t, (v, t) ∈ auxiliary_add_submonoid G c γ := fun v => by
    obtain ⟨n, rfl⟩ := finsupp_linear_combination_surjective pos neg v
    exact ⟨_, pair_in_aux_submonoid c γ n⟩
  obtain ⟨F, hF⟩ := cl_plus_aj_bound.diagonal_existence cubic_diophantine_bound_for_helper_fn
  have h_annulus_bound : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (single_diff_in_aux_submonoid c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (h_annulus_bound g b) ?_⟩
  · rw [← additive_hom_expand_single]
    simpa [fst_divisor_height_single, real_weighted_sum_single] using hF _ _ (pair_in_aux_submonoid c γ (Finsupp.single a 1))
  · simpa using h_annulus_bound g⁻¹ (g • b)

end entropy_decomposition_determinant.maximal_submonoid_extension
